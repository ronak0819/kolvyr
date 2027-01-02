"""Kolvyr v0.5 — Zero-syntax verified, sandboxed native & WebAssembly shield for Python and AI coding agents."""

from .shield import VerificationError, explain, find_kolvyr_bin, shield
from .transpiler import transpile_function

__version__ = "0.5.0"
__all__ = ["shield", "explain", "VerificationError", "find_kolvyr_bin", "transpile_function", "__version__"]
