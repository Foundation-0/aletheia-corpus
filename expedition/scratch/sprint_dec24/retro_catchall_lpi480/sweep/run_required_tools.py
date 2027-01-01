#!/usr/bin/env python3
"""Run the required portal and Caelis CLIs for every manifest-missing LPI."""
from concurrent.futures import ThreadPoolExecutor, as_completed
import hashlib
import json
from pathlib import Path
import sqlite3
import subprocess
import sys

ROOT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition")
OUT = ROOT / "scratch/sprint_dec24/retro_catchall_lpi480"
SWEEP = OUT / "sweep"
DB = ROOT / "cartography/epistemic_rag.sqlite"
CAELIS_PYTHON = Path("[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python")


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run_one(lpi: int) -> dict:
    label = f"LPI-{lpi}"
    text_path = SWEEP / f"{label}.txt"
    portal_path = SWEEP / f"{label}.portal.json"
    caelis_path = SWEEP / f"{label}.caelis.json"
    portal_err = SWEEP / f"{label}.portal.stderr"
    caelis_err = SWEEP / f"{label}.caelis.stderr"
    con = sqlite3.connect(f"file:{DB}?mode=ro", uri=True)
    try:
        row = con.execute("SELECT title, summary FROM nodes WHERE id = ?", (f"lpi:{label}",)).fetchone()
    finally:
        con.close()
    if row is None:
        return {"lpi": lpi, "ok": False, "error": "missing rebuilt RAG node"}
    text = f"{row[0]}\n{row[1]}"
    text_path.write_text(text, encoding="utf-8")
    portal_cmd = [
        sys.executable, "-I", "-B", str(ROOT / "tools/portal_ingest_interpose.py"),
        "--title", label, "--file", str(text_path), "--top-k", "8", "--json",
    ]
    portal = subprocess.run(portal_cmd, capture_output=True, text=True, check=False, timeout=90)
    portal_path.write_text(portal.stdout, encoding="utf-8")
    portal_err.write_text(portal.stderr, encoding="utf-8")
    caelis_cmd = [
        str(CAELIS_PYTHON), "-I", "-B", str(ROOT / "tools/caelis_interpose.py"),
        "--db", str(DB), "--query-text", text, "--top-k", "8",
    ]
    caelis = subprocess.run(caelis_cmd, capture_output=True, text=True, check=False, timeout=240)
    caelis_path.write_text(caelis.stdout, encoding="utf-8")
    caelis_err.write_text(caelis.stderr, encoding="utf-8")
    result = {
        "lpi": lpi,
        "portal_rc": portal.returncode,
        "caelis_rc": caelis.returncode,
        "portal_sha256": sha256(portal_path),
        "caelis_sha256": sha256(caelis_path),
        "text_sha256": hashlib.sha256(text.encode("utf-8")).hexdigest(),
    }
    try:
        portal_payload = json.loads(portal.stdout)
        caelis_payload = json.loads(caelis.stdout)
        result["portal_hits"] = len(portal_payload.get("rag_hits", []))
        result["caelis_hits"] = len(caelis_payload.get("rag_matches", []))
        result["ok"] = portal.returncode == 0 and caelis.returncode == 0
    except json.JSONDecodeError as exc:
        result["ok"] = False
        result["error"] = str(exc)
    return result


def main() -> int:
    manifest = json.loads((OUT / "BLIND_SPOT_MANIFEST.json").read_text(encoding="utf-8"))
    missing = list(manifest["missing_from_rag"])
    SWEEP.mkdir(parents=True, exist_ok=True)
    results = []
    with ThreadPoolExecutor(max_workers=4) as pool:
        futures = {pool.submit(run_one, lpi): lpi for lpi in missing}
        for future in as_completed(futures):
            result = future.result()
            results.append(result)
            print(json.dumps(result, sort_keys=True), flush=True)
    results.sort(key=lambda row: row["lpi"])
    payload = {
        "schema": "aletheia.lpi480.required_tool_sweep.v1",
        "source_index_sha256": json.loads((ROOT / "cartography/EPISTEMIC_WEB_INDEX.json").read_text())["index_sha256"],
        "requested_lpis": missing,
        "completed": sum(1 for row in results if row.get("ok")),
        "total": len(missing),
        "caelis_python": str(CAELIS_PYTHON),
        "results": results,
    }
    (SWEEP / "TOOL_RUN_STATUS.json").write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"COMPLETED {payload['completed']}/{payload['total']}", flush=True)
    return 0 if payload["completed"] == payload["total"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
