use std::path::{Path, PathBuf};
use std::process::Command;

pub struct CompileOptions {
    pub release: bool,
    pub vec_report: bool,
}

pub fn find_gcc() -> Result<PathBuf, String> {
    let candidates = [
        r"C:\msys64\ucrt64\bin\gcc.exe",
        r"C:\msys64\mingw64\bin\gcc.exe",
    ];
    for c in candidates {
        let p = PathBuf::from(c);
        if p.exists() {
            return Ok(p);
        }
    }
    if let Ok(output) = Command::new("gcc").arg("--version").output() {
        if output.status.success() {
            return Ok(PathBuf::from("gcc"));
        }
    }
    Err("could not find `gcc` (checked C:\\msys64\\ucrt64\\bin\\gcc.exe and PATH)".to_string())
}

pub fn has_openblas() -> bool {
    let headers = [
        r"C:\msys64\ucrt64\include\cblas.h",
        r"C:\msys64\ucrt64\include\openblas\cblas.h",
        "/usr/include/cblas.h",
        "/usr/include/x86_64-linux-gnu/cblas.h",
    ];
    headers.iter().any(|p| Path::new(p).exists())
}

pub fn find_nvcc() -> Option<PathBuf> {
    if let Ok(output) = Command::new("nvcc").arg("--version").output() {
        if output.status.success() {
            return Some(PathBuf::from("nvcc"));
        }
    }
    None
}

pub fn compile_c(
    c_path: &Path,
    out_exe: &Path,
    opts: &CompileOptions,
) -> Result<String, String> {
    let gcc = find_gcc()?;
    let mut cmd = Command::new(&gcc);
    cmd.arg("-std=c11");
    if opts.release {
        cmd.args([
            "-O3",
            "-march=native",
            "-ftree-vectorize",
            "-fno-trapping-math",
            "-ffp-contract=fast",
        ]);
    } else {
        cmd.args(["-O2", "-march=native"]);
    }
    cmd.arg("-fopenmp");
    if opts.vec_report {
        cmd.arg("-fopt-info-vec-optimized");
    }
    let use_oblas = has_openblas();
    if use_oblas {
        cmd.arg("-DKOLVYR_USE_OPENBLAS");
    }
    cmd.arg(c_path).arg("-o").arg(out_exe);
    if use_oblas {
        cmd.arg("-lopenblas");
    }
    // Static link OpenMP & winpthread on Windows MSYS2 so built binaries run standalone anywhere
    if cfg!(windows) {
        cmd.args(["-Wl,-Bstatic", "-lgomp", "-lwinpthread", "-Wl,-Bdynamic"]);
    }
    cmd.arg("-lm");

    let output = cmd
        .output()
        .map_err(|e| format!("failed to execute {}: {}", gcc.display(), e))?;

    let stderr = String::from_utf8_lossy(&output.stderr).to_string();
    let stdout = String::from_utf8_lossy(&output.stdout).to_string();

    if !output.status.success() {
        return Err(format!(
            "native compilation failed (exit {:?}):\n{}{}",
            output.status.code(),
            stdout,
            stderr
        ));
    }
    Ok(stderr)
}

pub fn compile_shared(
    c_path: &Path,
    out_lib: &Path,
    opts: &CompileOptions,
) -> Result<String, String> {
    let gcc = find_gcc()?;
    let mut cmd = Command::new(&gcc);
    cmd.args(["-std=c11", "-shared"]);
    if !cfg!(windows) {
        cmd.arg("-fPIC");
    }
    if opts.release {
        cmd.args([
            "-O3",
            "-march=native",
            "-ftree-vectorize",
            "-fno-trapping-math",
            "-ffp-contract=fast",
        ]);
    } else {
        cmd.args(["-O2", "-march=native"]);
    }
    cmd.arg("-fopenmp");
    if opts.vec_report {
        cmd.arg("-fopt-info-vec-optimized");
    }
    let use_oblas = has_openblas();
    if use_oblas {
        cmd.arg("-DKOLVYR_USE_OPENBLAS");
    }
    cmd.arg(c_path).arg("-o").arg(out_lib);
    if use_oblas {
        cmd.arg("-lopenblas");
    }
    // Static link libgcc, libgomp, and winpthread so Python ctypes.CDLL loads standalone with zero DLL PATH setup
    if cfg!(windows) {
        cmd.args(["-static-libgcc", "-Wl,-Bstatic", "-lgomp", "-lwinpthread", "-Wl,-Bdynamic"]);
    }
    cmd.arg("-lm");

    let output = cmd
        .output()
        .map_err(|e| format!("failed to execute {}: {}", gcc.display(), e))?;

    let stderr = String::from_utf8_lossy(&output.stderr).to_string();
    let stdout = String::from_utf8_lossy(&output.stdout).to_string();

    if !output.status.success() {
        return Err(format!(
            "shared library compilation failed (exit {:?}):\n{}{}",
            output.status.code(),
            stdout,
            stderr
        ));
    }
    Ok(stderr)
}

pub fn compile_cuda(cu_path: &Path, out_exe: &Path) -> Result<String, String> {
    let nvcc = find_nvcc().ok_or_else(|| {
        format!(
            "`nvcc` (NVIDIA CUDA Toolkit) was not found on PATH.\nGenerated CUDA/cuBLAS source is saved at `{}`.\nOn a CUDA GPU host (e.g., Kaggle T4 / Linux GPU), compile with:\n  nvcc -O3 -lcublas {} -o {}",
            cu_path.display(),
            cu_path.display(),
            out_exe.display()
        )
    })?;
    let output = Command::new(&nvcc)
        .args(["-O3", "-lcublas"])
        .arg(cu_path)
        .arg("-o")
        .arg(out_exe)
        .output()
        .map_err(|e| format!("failed to execute nvcc: {}", e))?;
    let stderr = String::from_utf8_lossy(&output.stderr).to_string();
    if !output.status.success() {
        return Err(format!("CUDA compilation failed:\n{}", stderr));
    }
    Ok(stderr)
}
