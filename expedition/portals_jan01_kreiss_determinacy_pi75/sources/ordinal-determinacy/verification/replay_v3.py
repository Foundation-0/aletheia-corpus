#!/usr/bin/env python3
"""Rebuild v3 audit modules, export from Lean and run three independent kernels."""
import argparse
import json
import os
from pathlib import Path
import shutil
import sys
from types import SimpleNamespace

if not (__debug__ and sys.dont_write_bytecode and sys.version_info >= (3, 11)):
    raise SystemExit("Use python3 -B (3.11 or newer) without -O.")

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import verify as release

SUITES = ROOT / "evidence/v3"
STAGES = {"v3a": SUITES / "v3a", "v3b": SUITES / "v3b", "final": SUITES}


def tools(out):
    # Use the authenticated v2 comparator and original negative-control generators.
    core = release.archive("core.tar.gz", release.CORE)
    src = release.unpack(core["sources.tar.gz"], "SHA256SUMS")
    for table, keys in [(core, ["live.py", "controls.py", "identity.py", "third.py", "nanoda.json"]),
                        (src, ["build.py", "inputs/runtime.json", "checker/UAIntegrity.lean",
                               "checker/UAStored.lean.in"])]:
        for key in keys:
            p = out / key
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_bytes(table[key])
    sys.path.insert(0, str(out))
    import live
    assert live.HOME == out
    return live


def compare_graph(live, t, env, d, module, roots):
    observer = d / "UAStored.lean"
    template = (live.HOME / "checker/UAStored.lean.in").read_text()
    observer.write_text(template.replace("MODULE_NAME", module))
    assert not live.run([t / "bin/lean", "-j1", "--root=" + str(d), observer], dict(env, UA_WORK=str(d)))
    summary, masks = live.graph(d, d / "live", roots)
    assert summary["uncached_vs_audit"] == summary["audit_vs_package"] == 0
    assert set(masks) == set(roots)
    return summary


def drivers(d, src, t, env, live):
    d.mkdir()
    env = dict(env, LEAN_PATH=str(d) + os.pathsep + env["LEAN_PATH"])
    imports = [s.split()[1] for s in (src / "MasterAudit.lean").read_text().splitlines()
               if s.startswith("import ") and "." not in s]
    assert "AuditFull" in imports
    for mod in [*imports, "MasterAudit"]:
        base = ROOT / "checks/integration" if mod == "AuditFull" else src
        log = live.run([t / "bin/lean", "-j1", "-DautoImplicit=false", "-DwarningAsError=true",
                        "--root=" + str(base), "-o", d / (mod + ".olean"), base / (mod + ".lean")], env)
        (d / (mod + ".log")).write_bytes(log)
    if src == SUITES:
        check = ROOT / "checks/v3/Corollary243.lean"
        report = live.run([t / "bin/lean", "-j1", "-DautoImplicit=false", "-DwarningAsError=true",
                           "--root=" + str(check.parent), check], env)
        assert report == (ROOT / "verification/Corollary243.txt").read_bytes()
        (d / "Corollary243.txt").write_bytes(report)
    fresh = live.run([t / "bin/leanchecker", "--fresh", "--verbose", "MasterAudit"], env)
    assert b"replaying MasterAudit with --fresh" in fresh
    (d / "fresh.txt").write_bytes(fresh)
    print(src.name, "fresh Lean audit and signature checks passed", flush=True)
    return env


def substitutions(live, src, d, roots, env, exe, leanchecker):
    [root] = roots
    expected = live.read(src / "substitutions.json")
    arity = int((d / "roots.tsv").read_text().split("\t")[1])
    dest = d / "substitutions"
    dest.mkdir()
    (dest / "roots.txt").write_text(root + "\n")
    proof = d / "share/proof.ndjson"
    variant = dest / "variant.ndjson"
    checked = {}
    for key, _, data in live.variants(proof.read_bytes(), arity):
        variant.write_bytes(data)
        ok = live.run([leanchecker, "--from-export", variant], env).decode().strip()
        reject = live.run([exe, "MasterAudit", variant, dest], env, 1).decode().strip()
        checked[key] = [live.hashfile(variant), ok, reject]
        variant.unlink()
    (dest / "roots.txt").write_text((root + "\n") * 2)
    reject = live.run([exe, "MasterAudit", proof, dest], env, 1).decode().strip()
    assert {"target": root, "rejected": checked, "duplicate": reject} == expected
    print("Rejected six well-typed replacements and the duplicate root", flush=True)


def replay(args, live, exe, env, src, d):
    roots = (src / "roots.txt").read_text().splitlines()
    assert roots == live.read(src.parent / "cases.json")[src.name]
    expected = live.read(src / "acceptance.json")
    share = d / "share"
    share.mkdir(parents=True)
    shutil.copyfile(src / "roots.txt", d / "roots.txt")
    proof, bad = share / "proof.ndjson", share / "negative.ndjson"
    t = args.toolchain / "bin"
    env = dict(env, TMPDIR=str(d))
    with proof.open("xb") as stream:
        live.run([t / "leanexport", "MasterAudit", "--", *roots], env, output=stream)
    live.mutate(proof, bad, roots[0])
    hashes = {f.name: live.hashfile(f) for f in (proof, bad)}
    assert hashes == expected["hashes"], hashes
    print(d.name, "exact export", hashes["proof.ndjson"], flush=True)
    for path, code, verdict in [(proof, 0, "accepts"), (bad, 1, "rejects")]:
        log = live.run([t / "leanchecker", "--from-export", path], env, code)
        assert "Lean default kernel " + verdict + " the solution" in log.decode()
        if code:
            assert roots[0] in log.decode() and b"declaration type mismatch" in log
        (d / (path.name + ".lean.txt")).write_bytes(log)
    print("Lean accepted the proof and rejected the corruption", flush=True)
    report = live.run([exe, "MasterAudit", proof, d], env)
    (d / "report.txt").write_bytes(report)
    assert report.strip().endswith(b"MATCH")
    for key, count in expected["report"].items():
        if key != "modules":
            assert f"{key} {count}" in report.decode().splitlines(), key
    (d / "live").mkdir()
    summary = compare_graph(live, args.toolchain, env, d, "MasterAudit", roots)
    assert summary == expected["summary"], summary
    for name in ("roots.tsv", "differences.tsv"):
        assert (d / "live" / name).read_bytes() == (src / "live" / name).read_bytes()
    if src == SUITES / "paper":
        names = {line.split("\t")[0] for line in (d / "masks.tsv").read_text().splitlines()}
        assert {"V3Becker.with_opening", "VerificationMaster.result", "V3Main.combined"} <= names
        assert not names.intersection({"V3Transfer.BeckerLowerBound", "V3Transfer.invariant_from_becker"})
    print("Live declaration match and uncached dependency audit passed", flush=True)
    live.nanoda(args.nanoda, d, hashes, expected["report"]["records"], env)
    print("Nanoda accepted the proof and rejected the corruption", flush=True)
    live.guest(args, d, hashes, env)
    live.verify(share, hashes)
    print("Doppio passed three trials of each verdict", flush=True)
    if (src / "substitutions.json").is_file() and not args.skip_substitutions:
        substitutions(live, src, d, roots, env, exe, t / "leanchecker")
    (d / "verified.json").write_text(json.dumps(hashes, indent=2) + "\n")
    if not args.keep:
        proof.unlink()
        bad.unlink()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("toolchain", "nanoda", "guest", "out"):
        parser.add_argument("--" + name, type=lambda x: Path(x).expanduser().resolve(), required=True)
    parser.add_argument("--stage", choices=tuple(STAGES), help="replay all cases of one stage")
    parser.add_argument("--all", action="store_true", help="replay the 14 selections in all three stages")
    parser.add_argument("--keep", action="store_true", help="retain the large NDJSON exports")
    parser.add_argument("--skip-substitutions", action="store_true", help="omit extra statement substitution tests")
    args = parser.parse_args()
    assert os.environ.get("LEAN_PATH"), "Run under lake env after lake build"
    args.out.mkdir(parents=True, exist_ok=False)
    live = tools(args.out / "tools")
    live.verify(args.toolchain, live.read(live.INP / "runtime.json")["toolchain"])
    env = dict(os.environ, LEAN_SYSROOT=str(args.toolchain), LEAN_NUM_THREADS="1", LC_ALL="C")
    cfg = SimpleNamespace(toolchain=args.toolchain, out=args.out, ext=[])
    for folder in ("home", "tmp", "checker"):
        (args.out / folder).mkdir()
    exe = live.compile_checker(cfg, args.out / "checker")
    for name, path in STAGES.items():
        if not args.all and name != (args.stage or "final"):
            continue
        dest = args.out / name
        dest.mkdir()
        build_env = drivers(dest / "modules", path, args.toolchain, env, live)
        for case in (sorted(live.read(path / "cases.json")) if args.all or args.stage else ["paper"]):
            replay(args, live, exe, build_env, path / case, dest / case)
    print("All requested v3 replays passed.", flush=True)


if __name__ == "__main__":
    main()
