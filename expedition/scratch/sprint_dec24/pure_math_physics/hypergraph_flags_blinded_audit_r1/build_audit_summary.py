"""Reconcile the reproduction logs and independent results. Run after all tests."""
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
SNAP = Path.home()/".cache/aletheia-snaps/hypergraph_flags_blinded_r1"
REPRO = ROOT/"candidate_repro"
RUN = ROOT/"runs"
MODES = dict(IB="-I -B", IOB="-I -O -B", IBWerror="-I -B -W error")


def require(ok, name):
    if not ok:
        raise ValueError(name)


def digest(p):
    return sha256(p.read_bytes()).hexdigest()


def load(p):
    return json.loads(p.read_bytes())


def parity(directory, prefix):
    modes = {}
    for tag in MODES:
        p = directory/(prefix+"."+tag)
        if prefix.startswith("trace_") and tag == "IBWerror":
            p = directory/prefix
            out = Path(str(p)+".json")
        else:
            out = Path(str(p)+".out")
        err = Path(str(p)+".err")
        modes[tag] = dict(flags=MODES[tag],exit=int(Path(str(p)+".rc").read_text()),
                          stdout_sha256=digest(out),stdout_bytes=out.stat().st_size,
                          stderr_bytes=err.stat().st_size,stderr_sha256=digest(err))
    same = len({m["stdout_sha256"] for m in modes.values()}) == 1
    ok = same and all(m["exit"] == m["stderr_bytes"] == 0 for m in modes.values())
    return dict(modes=modes,byte_identical_stdout=same,passed=ok)


def wrapper(p):
    return dict(exit=int(Path(str(p)+".rc").read_text()),
                stdout=Path(str(p)+".out").read_text(),
                stderr=Path(str(p)+".err").read_text(),
                stderr_bytes=Path(str(p)+".err").stat().st_size)


def main():
    inventory = {f:d for d,f in (line.split() for line in (SNAP/"SHA256SUMS").read_text().splitlines())}
    require(len(inventory) == 26 and all(digest(SNAP/f) == d for f,d in inventory.items()),"manifest")
    require(set(inventory) == {str(p.relative_to(SNAP)) for p in SNAP.rglob("*") if p.is_file()}-{"SHA256SUMS"},"inventory")
    require(sorted((REPRO/"wrapper_manifest.txt").read_text().splitlines()) == sorted((SNAP/"SHA256SUMS").read_text().splitlines()), "wrapper inventory")
    baseline = load(SNAP/"R4.json")
    require(baseline == load(REPRO/"R4.json"),"raw R4 reproduction")
    direct = {}
    for script,report in [("verify_hypergraph_flags","verification_report.json"),
                          ("mutate_hypergraph_flags","mutation_report.json"),
                          ("independent_recheck","independent_recheck_report.json")]:
        row = parity(REPRO,script)
        require(all(m["stdout_sha256"] == inventory[report] and m["exit"] == 0 for m in row["modes"].values()),script)
        if script+".py" in baseline["runs"]:
            for tag,m in row["modes"].items():
                require(all(m[k] == v for k,v in baseline["runs"][script+".py"][tag].items()),"baseline")
        direct[script] = row
    tests = {script:parity(RUN,script) for script in
             ("independent","probe","trace_candidate","trace_independent","release_probe")}
    require(all(r["passed"] for r in tests.values()),"audit R4")
    release = load(RUN/"release_R4.json")
    require(release["R4_pass"] and wrapper(RUN/"release")["stderr_bytes"] == 0
            and wrapper(RUN/"release")["exit"] == 0,"release R4")
    attacks = load(RUN/"probe.IB.out")
    fixed = load(RUN/"release_probe.IB.out")
    require([e["sha256"] for e in attacks["results"]] == [e["sha256"] for e in fixed["results"]],"probe correspondence")
    require(fixed["caught"] == attacks["total"] and not any((ROOT/"tmp_attacks").iterdir()),"probe cleanup")
    first = load(RUN/"trace_candidate.json")
    second = load(RUN/"trace_independent.json")
    checks = first.pop("crosscheck")
    results = load(RUN/"independent.IB.out")["certificates"]
    verified = load(SNAP/"verification_report.json")
    recheck = load(SNAP/"independent_recheck_report.json")
    mutations = load(SNAP/"mutation_report.json")
    require(verified["count"] == len(results) == len(checks) == 16 and verified["all_pass"] and recheck["all_pass"],"reports")
    for row,cross,other in zip(results,checks,recheck["results"],strict=True):
        require(row["id"] == cross["id"] == other["id"] and row["models"] == other["models"] and
                row["labelled_models"] == other["labelled"] and row["sha256"] == other["sha256"],"recheck")
        row["snapshot_recheck_slack"] = other["slack_recheck"]
        entries = row.pop("targets")
        require(row["models"] == len(entries) == cross["slacks_matched"],"models")
        if row["sense"] == "min":
            row["incorrect_plus_sign_violations"] = sum(Fraction(v[2])+Fraction(v[3]) < Fraction(row["bound"]) for v in entries)
        row.update(cross)
    blocks = [b for r in results for b in r["blocks"]]
    sizes = sum(b["size"] for b in blocks)
    ranks = sum(b["rank"] for b in blocks)
    count = {k:sum(r[k] for r in results) for k in ("models","labelled_models","missing","spurious","duplicates","products_nonzero","tight_models","sharp")}
    count.update(certificates=len(results),blocks=len(blocks),pivots=sizes,positive_pivots=ranks,
                 zero_pivots=sizes-ranks,negative_pivots=0,strictly_nonsharp=sum(Fraction(r["strict_improvement_at_least"])>0 for r in results),
                 N0=sum(r["novelty"] == "N0" for r in results))
    for probe in (attacks,fixed):
        probe["failed_to_reject_cleanly"] = probe["crash"]+probe["escape"]
        probe["nonzero_exits"] = sum(e["exit"] != 0 for e in probe["results"])
    require(all(m["verdict"] == "killed" for m in mutations["mutants_detail"]) and
            len(mutations["mutants_detail"]) == mutations["killed"] == 259,"mutation report")
    reports = dict(verdict="PASS_WITH_FIXES", math="PASS", unpatched_acceptance="FAIL",
                   snapshot=str(SNAP),snapshot_manifest_sha256=digest(SNAP/"SHA256SUMS"),
                   snapshot_files=inventory, counts=count, certificates=results,
                   float_count=first["floats_observed"]+second["floats_observed"],
                   runtime_trace=dict(candidate=first,independent=second,method="AST and CPython sys.monitoring PY_RETURN/PY_YIELD with recursive checks at proof boundaries"),
                   original_mutations={k:mutations[k] for k in ("mutation_kinds","mutants","killed","survivors","crashes")},
                   empty_inventory_control={label:dict(exit=int((RUN/("inventory_"+label+".rc")).read_text()), report=load(RUN/("inventory_"+label+".out"))) for label in ("original","patched")},
                   probes=attacks,patched_probes=fixed, python=sys.version.split()[0],
                   r4=dict(snapshot_direct=direct,audit=tests,original_wrapper=wrapper(REPRO/"wrapper"),
                           original_r4_json_matches=True,patched_wrapper=wrapper(RUN/"release"),patched=release),
                   hashes={f:digest(ROOT/f) for f in ("candidate_hardening.patch","trace_audit.py",
                            "independent_audit_hypergraph_flags.py","adversarial_probe_hypergraph_flags.py",
                            "build_audit_summary.py","BLINDED_AUDIT_VERDICT.md")})
    print(json.dumps(reports,sort_keys=True,indent=1))


if __name__ == "__main__":
    main()
