// Kolvyr v0.5.0 Upgrade 3 — Zero-Dependency WebAssembly + TypeScript Edge Demo
// Compiles YC Demo 2 & Demo 3 directly to standalone .wasm binaries (zero clang/emcc/wasm-ld),
// validates and executes them live inside Node.js V8 WebAssembly, and checks boundary guards.

import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const repoRoot = path.resolve(__dirname, "..");

function findKolvyrBin() {
  if (process.env.KOLVYR_BIN && fs.existsSync(process.env.KOLVYR_BIN)) {
    return process.env.KOLVYR_BIN;
  }
  const exe = process.platform === "win32" ? "kolvyr.exe" : "kolvyr";
  for (const profile of ["release", "debug"]) {
    const p = path.join(repoRoot, "target", profile, exe);
    if (fs.existsSync(p)) return p;
  }
  throw new Error("Could not locate kolvyr binary. Build with `cargo build --release` or set KOLVYR_BIN.");
}

const kolvyrBin = findKolvyrBin();
const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "kolvyr_wasm_edge_"));

try {
  // 1. Build Demo 2 (NaN-proof Selective-SSM + Z3 Softmax + Sinkhorn)
  const d2Out = path.join(tmpDir, "demo2.wasm");
  console.log(
    execFileSync(
      kolvyrBin,
      [
        "build",
        path.join(repoRoot, "benchmarks", "yc_demo", "demo2_nan_proof_ssm_softmax.kvr"),
        "--wasm",
        "--verified",
        "--require-pure",
        "--emit-ts",
        "--emit-wat",
        "-o",
        d2Out,
      ],
      { encoding: "utf8" }
    ).trim()
  );

  // 2. Build Demo 3 (2M-particle verified SoA sweep + fused stages + reduce)
  const d3Out = path.join(tmpDir, "demo3.wasm");
  console.log(
    execFileSync(
      kolvyrBin,
      [
        "build",
        path.join(repoRoot, "benchmarks", "yc_demo", "demo3_verified_particles.kvr"),
        "--wasm",
        "--verified",
        "--require-pure",
        "--emit-ts",
        "--emit-wat",
        "-o",
        d3Out,
      ],
      { encoding: "utf8" }
    ).trim()
  );

  const d2 = await (await import(pathToFileURL(path.join(tmpDir, "demo2.mjs")).href)).loadKolvyrWasm();
  const d3 = await (await import(pathToFileURL(path.join(tmpDir, "demo3.mjs")).href)).loadKolvyrWasm();

  // Verify Demo 2 Softmax ∈ [0, 1] and exact value
  const p = d2.stable_softmax_prob(0.0, 2.0, 3.5, 1e-6);
  const expectedP = Math.exp(-2.0) / (3.5 + 1e-6);
  assert(Math.abs(p - expectedP) < 1e-12, `softmax mismatch: ${p} vs ${expectedP}`);
  assert(p >= 0.0 && p <= 1.0);

  // Verify boundary guards reject invalid inputs with RangeError
  assert.throws(() => d2.stable_softmax_prob(0.0, 2.0, 3.5, 0.0), RangeError);
  assert.throws(() => d2.stable_softmax_prob(NaN, 2.0, 3.5, 1e-6), RangeError);

  // Verify Demo 2 SSM sweep & Sinkhorn row norm
  const h = new Float64Array([1.0, 2.0]);
  const aGate = new Float64Array([0.5, 0.25]);
  const bInp = new Float64Array([2.0, 4.0]);
  const decay = new Float64Array([0.5, 1.0]);
  const logit = new Float64Array([-1.0, 0.0]);
  const prob = new Float64Array([0.0, 0.0]);
  d2.ssm_step_and_norm(h, aGate, bInp, decay, logit, prob, 1e-6, 4.0);
  assert(Math.abs(h[0] - (Math.exp(-0.5) + 1.0)) < 1e-12);
  assert(Math.abs(prob[1] - 1.0 / (4.0 + 1e-6)) < 1e-12);

  const row = new Float64Array([2.0, 4.0, 6.0]);
  d2.sinkhorn_row_norm(row, 10.0, 2.0);
  assert(Math.abs(row[0] - 2.0 / 12.0) < 1e-12);
  assert(Math.abs(row[2] - 0.5) < 1e-12);

  // Verify Demo 3 fused SoA particle step + SweepReduce total_energy
  const n = 4;
  const zeroF = () => new Float64Array(n);
  const zeroI = () => new BigInt64Array(n);
  const x = new Float64Array([0.0, 1.0, 2.0, 3.0]);
  const vx = new Float64Array([1.0, 2.0, 3.0, 4.0]);
  const mass = new Float64Array([2.0, 2.0, 4.0, 1.0]);
  const alive = new BigInt64Array([1n, 0n, 1n, 1n]);
  d3.step_particles(
    x, zeroF(), zeroF(), vx, zeroF(), zeroF(),
    mass, zeroF(), zeroI(), zeroI(), alive, zeroF(),
    zeroF(), zeroF(), zeroF(), zeroF(),
    0.5, 4.0
  );
  // Alive particle 0: vx = 1 + (4/2)*0.5 = 2.0, x = 0 + 2.0*0.5 = 1.0
  assert(Math.abs(vx[0] - 2.0) < 1e-12);
  assert(Math.abs(x[0] - 1.0) < 1e-12);
  // Dead particle 1 untouched
  assert(Math.abs(vx[1] - 2.0) < 1e-12);
  assert(Math.abs(x[1] - 1.0) < 1e-12);
  assert.throws(
    () =>
      d3.step_particles(
        x, zeroF(), zeroF(), vx, zeroF(), zeroF(),
        mass, zeroF(), zeroI(), zeroI(), alive, zeroF(),
        zeroF(), zeroF(), zeroF(), zeroF(),
        -1.0, 4.0
      ),
    RangeError
  );

  const energy = d3.total_energy(
    x, zeroF(), zeroF(), vx, zeroF(), zeroF(),
    mass, zeroF(), zeroI(), zeroI(), alive, zeroF(),
    zeroF(), zeroF(), zeroF(), zeroF()
  );
  // Expected: 0.5*2*(2^2) + 0.5*4*(3.5^2) + 0.5*1*(6^2) = 4 + 24.5 + 18 = 46.5
  assert(Math.abs(energy - 46.5) < 1e-12, `energy mismatch: ${energy}`);

  // Confirm TypeScript declaration wrapper & WAT were emitted
  assert(fs.existsSync(path.join(tmpDir, "demo2.ts")));
  assert(fs.existsSync(path.join(tmpDir, "demo2.wat")));
  assert(fs.existsSync(path.join(tmpDir, "demo3.ts")));
  assert(fs.existsSync(path.join(tmpDir, "demo3.wat")));

  console.log(`\n[OK] Node.js Wasm edge demo passed!`);
  console.log(`  demo2.wasm: ${fs.statSync(d2Out).size} bytes | softmax=${p.toFixed(6)} | verified=${d2.metadata.verified}`);
  console.log(`  demo3.wasm: ${fs.statSync(d3Out).size} bytes | p0.x=${x[0]} | energy=${energy} | verified=${d3.metadata.verified}`);
} finally {
  fs.rmSync(tmpDir, { recursive: true, force: true });
}
