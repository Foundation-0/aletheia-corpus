#!/usr/bin/env python3
"""Resume run_required_tools.py for only the LPIs still missing valid outputs."""
from concurrent.futures import ThreadPoolExecutor, as_completed
import importlib.util
import json
from pathlib import Path

SWEEP = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_catchall_lpi480/sweep")
OUT = SWEEP.parent

spec = importlib.util.spec_from_file_location("rrt", SWEEP / "run_required_tools.py")
rrt = importlib.util.module_from_spec(spec)
spec.loader.exec_module(rrt)


def valid_json(p: Path) -> bool:
    if not p.exists() or p.stat().st_size == 0:
        return False
    try:
        json.loads(p.read_text())
        return True
    except Exception:
        return False


def main() -> int:
    manifest = json.loads((OUT / "BLIND_SPOT_MANIFEST.json").read_text(encoding="utf-8"))
    missing = list(manifest["missing_from_rag"])
    todo = []
    for lpi in missing:
        label = f"LPI-{lpi}"
        if not (valid_json(SWEEP / f"{label}.portal.json") and valid_json(SWEEP / f"{label}.caelis.json")):
            todo.append(lpi)
    print(f"TODO ({len(todo)}): {todo}", flush=True)
    if not todo:
        print("Nothing to do.", flush=True)
        return 0
    results = []
    with ThreadPoolExecutor(max_workers=4) as pool:
        futures = {pool.submit(rrt.run_one, lpi): lpi for lpi in todo}
        for future in as_completed(futures):
            result = future.result()
            results.append(result)
            print(json.dumps(result, sort_keys=True), flush=True)
    results.sort(key=lambda row: row["lpi"])
    ok = sum(1 for r in results if r.get("ok"))
    print(f"RESUME COMPLETED {ok}/{len(todo)}", flush=True)
    (SWEEP / "RESUME_STATUS.json").write_text(
        json.dumps({"todo": todo, "completed": ok, "results": results}, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
    )
    return 0 if ok == len(todo) else 1


if __name__ == "__main__":
    raise SystemExit(main())
