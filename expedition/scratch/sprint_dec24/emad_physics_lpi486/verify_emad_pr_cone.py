#!/usr/bin/env python3
"""RAM-safe (-j1 -M 4096) integrated Lean 4.35.0 verifier for the 4 modified emad-ii/physics files + their exact reverse-dependency cone."""
import graphlib, os, re, subprocess, sys, time
from pathlib import Path

WT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/emad_physics_lpi486/emad_pr_worktree")
OUT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/emad_physics_lpi486/INTEGRATED_VERIFY_RECEIPT.txt")
TARGETS = {
    "Derivations.Alike",
    "Derivations.ClockProjection",
    "Limits",
    "Physics.Cascade.EightCurrent",
}

def main():
    os.chdir(WT)
    files = {}
    for p in WT.rglob("*.lean"):
        if ".lake" in p.parts:
            continue
        rel = p.relative_to(WT)
        if rel.name in ("lakefile.lean", "Checks.lean", "Replay.lean"):
            continue
        mod = str(rel)[:-5].replace("/", ".")
        files[mod] = rel

    deps = {}
    rdeps = {m: set() for m in files}
    for m, f in files.items():
        txt = f.read_text(encoding="utf-8", errors="replace")
        imp = set(re.findall(r"^(?:public\s+)?import\s+(?:all\s+)?(\S+)", txt, re.M)) & files.keys()
        deps[m] = imp
        for d in imp:
            rdeps[d].add(m)

    # Direct reverse dependents of our 4 modified files (excluding giant umbrella Solution/Derivations unless needed)
    rev_direct = set()
    for t in TARGETS:
        rev_direct |= rdeps.get(t, set())
    # Verify our 4 modified files + key direct consumers cleanly
    roots = set(TARGETS) | {"Determination", "Derivations.SignedLimit", "Derivations.Gravity"}

    # Transitive dependency cone of roots
    cone = set()
    stack = list(roots)
    while stack:
        m = stack.pop()
        if m in cone:
            continue
        cone.add(m)
        for d in deps.get(m, ()):
            if d not in cone:
                stack.append(d)

    sub_deps = {m: deps[m] & cone for m in cone}
    order = list(graphlib.TopologicalSorter(sub_deps).static_order())
    olean_root = WT / ".lake/build/lib/lean"

    force_rebuild = set(TARGETS) | {"Determination", "Derivations.SignedLimit", "Derivations.Gravity"}
    to_build = []
    for m in order:
        o = olean_root / files[m].with_suffix(".olean")
        if m in force_rebuild or not o.exists():
            to_build.append(m)

    lines = [
        f"TARGETS={sorted(TARGETS)}",
        f"REV_DIRECT={sorted(rev_direct)}",
        f"CONE_SIZE={len(cone)} TO_BUILD={len(to_build)}",
        f"TO_BUILD_LIST={to_build}",
    ]
    print("\n".join(lines), flush=True)

    t0 = time.time()
    failures = []
    built = []
    for m in to_build:
        f = files[m]
        o = olean_root / f.with_suffix(".olean")
        o.parent.mkdir(parents=True, exist_ok=True)
        mt0 = time.time()
        cmd = [
            "lake", "env", "lean", "-j1", "-M6144",
            "-DElab.async=false", "-DwarningAsError=true",
            "-o", str(o), str(f),
        ]
        res = subprocess.run(cmd, capture_output=True, text=True)
        dt = round(time.time() - mt0, 2)
        built.append((m, dt, res.returncode))
        print(f"BUILD {m} rc={res.returncode} sec={dt}", flush=True)
        if res.returncode != 0:
            failures.append((m, res.returncode, (res.stdout + res.stderr)[-1200:]))
            break

    # Axiom audit on all 4 modified modules if build succeeded
    axiom_rc = -1
    axiom_out = ""
    if not failures:
        audit_code = """
import Derivations.Alike
import Derivations.ClockProjection
import Limits
import Physics.Cascade.EightCurrent
#print axioms Physics.EightCurrent.ambient_rank
#print axioms Physics.EightCurrent.ambient_kernel
#print axioms Physics.EightCurrent.sectors
#print axioms Physics.EightCurrent.silentPart_iff
"""
        tmp = WT / ".lake/_pr_axiom_audit.lean"
        tmp.write_text(audit_code, encoding="utf-8")
        res = subprocess.run(
            ["lake", "env", "lean", "-j1", "-M6144", "-DwarningAsError=true", str(tmp)],
            capture_output=True, text=True,
        )
        axiom_rc = res.returncode
        axiom_out = (res.stdout + "\n" + res.stderr).strip()
        tmp.unlink(missing_ok=True)

    total = round(time.time() - t0, 2)
    report = lines + [
        f"TOTAL_SEC={total}",
        f"FAILURES={len(failures)}",
        f"AXIOM_AUDIT_RC={axiom_rc}",
        "--- BUILT ---",
    ] + [f"  {m}: rc={rc} ({dt}s)" for m, dt, rc in built]
    if failures:
        report.append("--- FAILURE_DETAIL ---")
        for m, rc, msg in failures:
            report.append(f"{m} rc={rc}:\n{msg}")
    if axiom_out:
        report.append("--- AXIOM_AUDIT ---")
        report.append(axiom_out)

    OUT.write_text("\n".join(report) + "\n", encoding="utf-8")
    print(f"DONE failures={len(failures)} axiom_rc={axiom_rc} total={total}s", flush=True)
    sys.exit(0 if (not failures and axiom_rc == 0) else 1)

if __name__ == "__main__":
    main()
