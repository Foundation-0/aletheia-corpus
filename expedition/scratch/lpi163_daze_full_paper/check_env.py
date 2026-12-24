import importlib
for name in ("numpy", "scipy", "mpmath", "sympy"):
    try:
        mod = importlib.import_module(name)
        print(name, getattr(mod, "__version__", "available"))
    except Exception as exc:
        print(name, "MISSING", repr(exc))