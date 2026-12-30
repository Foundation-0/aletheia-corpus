import sys
try:
    import sympy
    print(sys.executable, "sympy", sympy.__version__)
except Exception as exc:
    print(sys.executable, "NO_SYMPY", repr(exc))
