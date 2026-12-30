#!/usr/bin/env python3
"""Runtime float trace of the candidate verifier (audit instrumentation, child process only).
Every Python-level function return in verify_3d_magnets.py is inspected: the return value and
all frame locals (recursing one level into containers) must contain no float."""
import runpy, sys
from pathlib import Path
root = Path(sys.argv[1])
target = str(root / "verify_3d_magnets.py")
hits = []
returns = 0
def has_float(v, depth=0):
    if isinstance(v, float):
        return True
    if depth < 2 and isinstance(v, (list, tuple, set, frozenset)):
        return any(has_float(x, depth + 1) for x in list(v)[:64])
    if depth < 2 and isinstance(v, dict):
        return any(has_float(x, depth + 1) for x in list(v.values())[:64])
    return False
mon = sys.monitoring
TOOL = mon.DEBUGGER_ID
mon.use_tool_id(TOOL, "floattrace")
def on_return(code, offset, retval):
    global returns
    if code.co_filename != target:
        return mon.DISABLE
    returns += 1
    f = sys._getframe(1)
    if has_float(retval) or any(has_float(v) for v in f.f_locals.values()):
        hits.append((code.co_name, f.f_lineno))
mon.register_callback(TOOL, mon.events.PY_RETURN, on_return)
mon.set_events(TOOL, mon.events.PY_RETURN)
sys.argv = [target]
ns = runpy.run_path(target, run_name="not_main")
res = ns["main"]()
mon.set_events(TOOL, 0)
print({"status": res["status"], "certificates": res["certificates"], "proofs": res["proofs"],
       "function_returns_inspected": returns, "float_hits": hits[:20], "n_float_hits": len(hits)})
