"""Freeze the selected edits. Rebuilding submissions does not rerun discovery."""

from css_io import *

for p in [
    *Path(".work/refine").glob("*.json"),
    Path(".work/rebalanced.json"),
    next(Path(".work/short").glob("79-17-7-*.json")),
    next(Path(".work/short").glob("127-37-8-*-X-16.json")),
]:
    a = json.loads(p.read_bytes())
    s = "-".join(str(a[k]) for k in "nkd")
    data = {k: v for k, v in a.items() if k not in ("checks", "q")}
    Path("recipes", s + ".json").write_text(json.dumps(data, indent=2) + "\n")
