"""Validate frozen evidence, test the patch in a local temporary tree, emit the summary."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

out = Path(__file__).resolve().parent
snap = Path("[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/conjectures_hagihara_blinded_r1")


def check(test, label):
    if not test:
        raise RuntimeError(label)


def data(name):
    return out.joinpath(name).read_bytes()


def decode(name):
    return json.loads(data(name))


def sha(name):
    return hashlib.sha256(data(name)).hexdigest()


def command(path, *args, payload=None):
    r = subprocess.run(args, input=payload, capture_output=True, cwd=path, check=False)
    check(r.returncode == 0 and not r.stderr, (args, r.stdout, r.stderr))
    return r.stdout.decode("ascii").splitlines()


def patch_check():
    check(len(command(snap, "sha256sum", "-c", "SHA256SUMS")) == 18, "snapshot")
    with TemporaryDirectory(dir=out) as tmp:
        root = Path(tmp)
        for file in snap.rglob("*"):
            if file.is_file():
                dst = root.joinpath(file.relative_to(snap))
                dst.parent.mkdir(parents=True, exist_ok=True)
                dst.write_bytes(file.read_bytes())
        log = command(root, "patch", "--batch", "--fuzz=0", "-p1",
                      payload=data("candidate_hardening.patch"))
        check(len(log) == 8 and all(line.startswith("patching file ") for line in log), log)
        checks = command(root, "sha256sum", "-c", "SHA256SUMS")
        check(len(checks) == 18 and root.joinpath("SHA256SUMS").read_bytes() ==
              data("evidence/patched_manifest.txt"), "release manifest")
        for line in log:
            name = line.removeprefix("patching file ")
            if name != "SHA256SUMS":
                check(root.joinpath(name).read_bytes() == data("patched/"+name), name)
        return dict(log=log, manifest_checks=checks, fuzz=0, sha256=sha("candidate_hardening.patch"))


def modes(name):
    rows = []
    for suffix, flags in (("plain", "-I -B"), ("optimized", "-I -O -B"),
                          ("warnings", "-I -B -W error")):
        prefix = "evidence/"+name+"."+suffix
        check(data(prefix+".stderr") == b"", prefix)
        check(data(prefix+".json") == data("evidence/"+name+".plain.json"), prefix)
        rows.append(dict(flags=flags, rc=0, stderr_bytes=0, stdout_sha256=sha(prefix+".json")))
    return rows


def suite(directory):
    report = decode(directory+"/R4.json")
    check(data(directory+"/run.stdout") == data(directory+"/R4.json") and
          not data(directory+"/run.stderr"), "runner evidence")
    check(report["all_rc0_no_stderr_identical"] and len(report["runs"]) == 12, directory)
    for row in report["runs"]:
        check(row["rc"] == row["stderr_bytes"] == 0 and row["identical_to_mode0"] and
              row["last_line"].startswith(("ACCEPT", "SUMMARY mutants=346 killed=346 survived=0 crashed=0 baseline=ACCEPT")),
              row)
    return report


def main():
    check(os.environ["CUDA_VISIBLE_DEVICES"] == "" and os.environ["PYTHONDONTWRITEBYTECODE"] == "1",
          "environment")
    check(not out.joinpath("tmp_attacks").exists(), "probe cleanup")
    tested = patch_check()
    original = suite("candidate_repro")
    hardened = suite("patched")
    check(data("candidate_repro/R4.json") == snap.joinpath("R4.json").read_bytes(), "R4 reproduction")
    for path in ("run_R4.sh", "verify_conjectures_exact.py", "independent_recheck.py",
                 "mutate_conjectures_exact.py", "cert/hagihara_certificate.json"):
        check(data("candidate_repro/"+path) == snap.joinpath(path).read_bytes(), path)
    log = data("candidate_repro/mutations.stdout").splitlines()
    check(len(log) == 347 and sum(line.startswith(b"KILLED") for line in log) == 346 and
          not data("candidate_repro/mutations.stderr") and
          sha("candidate_repro/mutations.stdout") == original["runs"][4]["stdout_sha256"], "mutations")
    runs = {key: modes(key) for key in ("independent", "trace", "probes", "patched_probes", "policies")}
    trace = decode("evidence/trace.plain.json")
    checks = decode("evidence/independent.plain.json")
    check(checks["status"] == "PASS" and len(checks["witnesses"]) == 11 and
          checks["positive_prefix_total"] == 111317, "independent")
    for name, digest in trace["source_sha256"].items():
        location = snap if name == "verify_conjectures_exact.py" else out
        check(sha(location.joinpath(name)) == digest, name)
    for name, values in trace["traces"].items():
        expected = (original["runs"][0]["stdout_sha256"] if name == "verify_conjectures_exact.py"
                    else runs["independent"][0]["stdout_sha256"])
        check(values["stdout_sha256"] == expected and values["float_or_complex_hits"] == 0, name)
    probes = decode("evidence/probes.plain.json")
    patched = decode("evidence/patched_probes.plain.json")
    check(probes["total"] == patched["total"] == 88, "census")
    check(probes["outcomes"] == {"REJECT": 81, "ACCEPT": 6, "CRASH": 1} and
          patched["outcomes"]["REJECT"] == 88, "probe outcomes")
    for a, b in zip(probes["probes"], patched["probes"], strict=True):
        check(a["label"] == b["label"] and a["input_sha256"] == b["input_sha256"], "case pairing")
    check(data("BLINDED_AUDIT_VERDICT.md").startswith(b"# PASS_WITH_FIXES"), "verdict")
    summary = dict(
        verdict="PASS_WITH_FIXES", date="2026-12-30", python=sys.version.split()[0],
        proof=dict(A="PASS", B="PASS using finite nonzero version of L5",
                   C="PASS for polynomial recurrence and both certificates",
                   analytic_gap_in_main_conclusions=False, lean=False, conjecture_3_3_resolved=False),
        blockers={"B1": "L5 over zero on arbitrary sheets", "B2": "global dominance false at t=-1000"},
        nonblocking=["N"+str(i) for i in range(1, 9)],
        novelty=dict(A="N1_provisional", B="N1_provisional", C="N0 existence, N1_provisional explicit certificate"),
        sources=dict(hagihara="https://arxiv.org/pdf/2611.10920v2",
                     hagihara_pdf_sha256="a4d574a70212cd64e84bbc6e545536a548efeddfea44a8cd119a736064979222",
                     issue="https://github.com/1337isnot1337/solved-conjectures/issues/3904",
                     davis="https://doi.org/10.5281/zenodo.24941466",
                     davis_pdf_sha256="5350e4a4dfc48cf6b43da53610a94f80bdd288a5b3f83bb4285cb9a2af1a7ff7"),
        independent=checks, trace=trace, trace_scope="Target direct Python function locals and return values",
        parity=runs, candidate_r4=original, patched_r4=hardened, original_r4_byte_match=True,
        candidate_mutations=dict(total=346, killed=346, survived=0, crashed=0, baseline="ACCEPT"),
        probes=dict(total=88, baseline="ACCEPT", original=probes["outcomes"], patched=patched["outcomes"],
                    invalid_rejected=sum(r["category"] == "invalid" and r["status"] == "REJECT"
                                         for r in probes["probes"]),
                    exceptions=[r for r in probes["probes"] if r["status"] != "REJECT"]),
        policy_comparisons=decode("evidence/policies.plain.json"), patch=tested,
        artifacts={name: sha(name) for name in ("BLINDED_AUDIT_VERDICT.md", "independent_audit_hagihara.py",
                   "adversarial_probe_hagihara.py", "candidate_hardening.patch", "crosscheck_formats.py",
                   "trace_exact.py", "run_modes.sh", "package_audit.py", "candidate_repro/R4.json",
                   "patched/R4.json", "evidence/patched_manifest.txt")})
    print(json.dumps(summary, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
