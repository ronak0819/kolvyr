"""Kolvyr v0.4 — Zero-syntax verified & sandboxed shield for Python and AI coding agents."""

from .shield import VerificationError, find_kolvyr_bin, shield
from .transpiler import transpile_function

__version__ = "0.4.0"
__all__ = ["shield", "VerificationError", "find_kolvyr_bin", "transpile_function", "__version__"]
