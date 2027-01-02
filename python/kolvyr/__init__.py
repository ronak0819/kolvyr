"""Kolvyr v0.6 — Zero-syntax verified, sandboxed native, WebAssembly & Cloud shield for Python and AI agents."""

from .shield import VerificationError, explain, find_kolvyr_bin, shield
from .transpiler import transpile_function

__version__ = "0.6.0"
__all__ = ["shield", "explain", "VerificationError", "find_kolvyr_bin", "transpile_function", "__version__"]
