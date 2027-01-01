#!/usr/bin/env python3
"""Check the exact statement of Corollary 24.3 on the original models."""
import argparse
import json
import os
from pathlib import Path
from types import SimpleNamespace

from replay_v3 import ROOT, tools, compare_graph

TARGET = "F5Check.corollary243"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ["toolchain", "nanoda", "guest", "out"]:
        parser.add_argument("--" + name, type=lambda x: Path(x).expanduser().resolve(), required=True)
    a = parser.parse_args()
    d = a.out
    for sub in ["", "share", "checker", "tmp", "home", "live"]:
        (d / sub).mkdir(exist_ok=False, parents=True)
    t = a.toolchain
    live = tools(d / "tools")
    live.verify(t, live.read(live.INP / "runtime.json")["toolchain"])
    env = dict(os.environ, TMPDIR=str(d / "tmp"), LEAN_NUM_THREADS="1",
               LEAN_PATH=str(d) + os.pathsep + os.environ["LEAN_PATH"], LEAN_SYSROOT=str(t))
    base = ROOT / "checks/v3"
    source = base / "Corollary243.lean"
    decl = live.run([t / "bin/lean", "-j1", "-DautoImplicit=false", "-DwarningAsError=true",
                     "--root=" + str(base), "-o", d / "Corollary243.olean", source], env)
    assert decl == (ROOT / "verification/Corollary243.txt").read_bytes()
    print(decl.decode(), flush=True)
    (d / "roots.txt").write_text(TARGET + "\n")
    proof, bad = d / "share/proof.ndjson", d / "share/negative.ndjson"
    with proof.open("xb") as s:
        live.run([t / "bin/leanexport", "Corollary243", "--", TARGET], env, output=s)
    live.mutate(proof, bad, TARGET)
    ids = {p.name: live.hashfile(p) for p in [proof, bad]}
    print("Checked source and exported", ids, flush=True)
    exe = live.compile_checker(SimpleNamespace(toolchain=t, out=d, ext=[]), d / "checker")
    report = live.run([exe, "Corollary243", proof, d], env).decode()
    assert report.strip().endswith("MATCH")
    (d / "report.txt").write_text(report)
    stats = {k: int(v) for k, v in (s.split() for s in report.strip().splitlines()[:-1])}
    assert (stats["axiom"], stats["axiom_mask"], stats["roots"]) == (3, 7, 1)
    names = {s.split("\t")[0] for s in (d / "masks.tsv").read_text().splitlines()}
    assert {TARGET, "V3Invariant.All.ramsey", "V3Main.strict_on_pair"} <= names
    assert not {"V3Transfer.invariant_from_becker", "V3Transfer.BeckerLowerBound",
                "V3Main.from_literature", "V3Main.NoMeasures"}.intersection(names)
    summary = compare_graph(live, t, env, d, "Corollary243", [TARGET])
    assert summary["audit_vs_package"] == summary["uncached_vs_audit"] == 0
    print("Live match and uncached walk", stats["records"], "records", flush=True)
    lines = []
    for p, code, v in [(proof, 0, "accepts"), (bad, 1, "rejects")]:
        msg = live.run([t / "bin/leanchecker", "--from-export", p], env, code).decode().strip()
        assert f"Lean default kernel {v} the solution" in msg
        if code:
            assert TARGET in msg and "declaration type mismatch" in msg
        lines.append(f"{p.name} {ids[p.name]} {code} {msg}")
    (d / "native.txt").write_text("\n".join(lines) + "\n")
    print("Lean accepted the proof and rejected the corruption", flush=True)
    live.nanoda(a.nanoda, d, ids, stats["records"], env)
    print("Nanoda accepted the proof and rejected the corruption", flush=True)
    live.guest(a, d, ids, env)
    live.verify(d / "share", ids)
    print("Doppio passed all six trials", flush=True)
    record = dict(target=TARGET, source=live.hashfile(source), hashes=ids, report=stats, summary=summary)
    (d / "acceptance.json").write_text(json.dumps(record, indent=1, sort_keys=True) + "\n")
    reference = ROOT / "evidence/corollary243/acceptance.json"
    if reference.is_file():
        assert record == live.read(reference)
    print("Corollary 24.3 passed all checks.", flush=True)


if __name__ == "__main__":
    main()
