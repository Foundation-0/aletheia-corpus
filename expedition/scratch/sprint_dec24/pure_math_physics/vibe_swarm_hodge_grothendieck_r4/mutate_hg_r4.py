#!/usr/bin/env python3
"""Round 4 mutation harness.

Four categories, all executed against copies inside the system temp:
(A) JSON and certificate value mutations, (B) substantive mathematical
source-logic mutations of the generator (sixteen), (C) prose, numeral,
sign, and theorem-statement mutations on MANUSCRIPT.md and
STUDY_REPORT.md (ten), and (D) fresh-write refusal probes (ten) that
falsify a copy and run run_r4.py --write --jobs 2, requiring a nonzero
exit and untouched seals. Every counter (survivors, misattributed,
exception_only) is computed dynamically from the observed runs; nothing
is hardcoded. The last stdout line is a JSON summary consumed by the
orchestrator; progress goes to stderr.

Hygiene contract for this file: pure stdlib, inexact numeric types are
never used, no self-check statements, no division operators of any kind,
no dynamic code execution, ASCII only.

Usage:
    python3 -I -B mutate_hg_r4.py [--root DIR]
"""

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

SEALED9 = [
    "verify_hg_r4.py",
    "independent_checks.py",
    "mutate_hg_r4.py",
    "run_r4.py",
    "hg_r4_certificates.json",
    "MANUSCRIPT.md",
    "STUDY_REPORT.md",
    "R4_RECEIPT.json",
    "SHA256SUMS.txt",
]
PROBE_ENV = "R4_MUTATION_PROBE"
MARK_START = "<!-- MUTATION-BREAKDOWN-START -->"
MARK_END = "<!-- MUTATION-BREAKDOWN-END -->"

A_MUTATIONS = [
    ("A1", ["independently_computed", "vector1", "cs_bound"], 46),
    ("A2", ["independently_computed", "vector1", "passing_trace3"], 20491),
    ("A3", ["independently_computed", "vector1", "margin"], 631),
    ("A4", ["independently_computed", "vector3", "facets"], 1133740801),
    ("A5", ["independently_computed", "vector3", "normal_det_pow2_exp"], 6),
    ("A6", ["independently_computed", "vector2", "headline", "det_G"], -2),
    ("A7", ["specification_inputs", "vector3", "polar_orbits", "O"], 2161),
    ("A8", ["independently_computed", "vector2", "curve389", "j_den"], 390),
]

B_MUTATIONS = [
    ("B1", "V1_N = 75", "V1_N = 76"),
    ("B2", "V1_LAMBDA = -7", "V1_LAMBDA = -8"),
    ("B3", "V1_LAW_MOD = 4", "V1_LAW_MOD = 3"),
    ("B4", "[[-7, 45], [9, 9]", "[[-7, 44], [9, 9]"),
    ("B5", "[9, 9], [11, 20]", "[10, 9], [11, 20]"),
    ("B6", "V1_REF_QUAD_SUM = 21", "V1_REF_QUAD_SUM = 22"),
    ("B7", "V1_REF_QUAD_PRODUCT = 109", "V1_REF_QUAD_PRODUCT = 110"),
    ("B8", "V1_MARGIN_FACTOR = 2", "V1_MARGIN_FACTOR = 3"),
    ("B9", "V1_POW7_EXP = 5", "V1_POW7_EXP = 6"),
    ("B10", "V1_GRAM_DEN = 7", "V1_GRAM_DEN = 8"),
    ("B11", "V2_HEAD_PHI = [[0, 2], [2, 0]]", "V2_HEAD_PHI = [[0, 3], [3, 0]]"),
    ("B12", "V2_HEAD_G = [[1, 2], [2, 1]]", "V2_HEAD_G = [[1, 3], [3, 1]]"),
    ("B13", "V3_ORBIT_O = 2160", "V3_ORBIT_O = 2161"),
    ("B14", "V3_ORBIT_S = 17280", "V3_ORBIT_S = 17281"),
    ("B15", "V3_CORANK_EXP = 26", "V3_CORANK_EXP = 25"),
    ("B16", "V3_FREUD_EXP = 48", "V3_FREUD_EXP = 47"),
]

C_MUTATIONS = [
    ("C1", "MANUSCRIPT.md", "3*19440^2 = 1133740800", "3*19440^2 = 1133740801"),
    ("C2", "MANUSCRIPT.md", "tr(S^3) = 20490", "tr(S^3) = 20491"),
    ("C3", "MANUSCRIPT.md", "det G = -3", "det G = -2"),
    ("C4", "MANUSCRIPT.md", "G2 associative 3-form sign recovery is REFUTED", "G2 associative 3-form sign recovery is PROVED"),
    ("C5", "MANUSCRIPT.md", "10 <= b <= 69", "10 <= b <= 70"),
    ("C6", "MANUSCRIPT.md", "2541865828329 = 3^26", "2541865828329 = 3^25"),
    ("C7", "MANUSCRIPT.md", "640 = 2^7*5", "640 = 2^6*5"),
    ("C8", "MANUSCRIPT.md", "classified N0", "classified N1_prov"),
    ("C9", "STUDY_REPORT.md", "Total: 471", "Total: 472"),
]

D_PROBES = [
    ("D1", "json", ["independently_computed", "vector1", "cs_bound"], 46, "consistency_gate"),
    ("D2", "json", ["independently_computed", "vector3", "facets"], 1133740801, "consistency_gate"),
    ("D3", "source", "verify_hg_r4.py", "V1_N = 75", "V1_N = 76", "consistency_gate"),
    ("D4", "source", "verify_hg_r4.py", "V3_ORBIT_O = 2160", "V3_ORBIT_O = 2161", "consistency_gate"),
    ("D5", "text", "MANUSCRIPT.md", "3*19440^2 = 1133740800", "3*19440^2 = 1133740801", "consistency_gate"),
    ("D6", "text", "MANUSCRIPT.md", "G2 associative 3-form sign recovery is REFUTED", "G2 associative 3-form sign recovery is PROVED", "consistency_gate"),
    ("D7", "text", "STUDY_REPORT.md", "Total: 471", "Total: 472", "consistency_gate"),
    ("D8", "source", "verify_hg_r4.py", "V2_HEAD_G = [[1, 2], [2, 1]]", "V2_HEAD_G = [[1, 3], [3, 1]]", "consistency_gate"),
    ("D9", "source", "independent_checks.py", "N75 = 75", "N75 = 76", "independent_checks"),
    ("D10", "source", "independent_checks.py", "ORBIT_O = 2160", "ORBIT_O = 2161", "independent_checks"),
]


def read_text(path):
    with open(path, "r", encoding="utf-8") as handle:
        return handle.read()


def write_text(path, text):
    with open(path, "w", encoding="utf-8") as handle:
        handle.write(text)


def sha256_file(path):
    digest = hashlib.sha256()
    with open(path, "rb") as handle:
        while True:
            chunk = handle.read(65536)
            if not chunk:
                break
            digest.update(chunk)
    return digest.hexdigest()


def run_cmd(cmd, cwd, extra_env=None, timeout=600):
    env = dict(os.environ)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    if extra_env:
        env.update(extra_env)
    try:
        proc = subprocess.run(
            cmd, cwd=cwd, env=env, capture_output=True, text=True, timeout=timeout
        )
        return proc.returncode, proc.stdout, proc.stderr
    except subprocess.TimeoutExpired as exc:
        out = exc.stdout if isinstance(exc.stdout, str) else ""
        err = exc.stderr if isinstance(exc.stderr, str) else ""
        return 124, out, err


def classify(rc, err):
    if rc == 0:
        return "pass"
    if "Traceback" in err:
        return "exception"
    return "clean"


def copy_bundle(src_root, dst):
    for name in SEALED9:
        src = os.path.join(src_root, name)
        if os.path.exists(src):
            shutil.copyfile(src, os.path.join(dst, name))


def edit_json(path, keys, value):
    with open(path, "r", encoding="utf-8") as handle:
        data = json.load(handle)
    cur = data
    for key in keys[:-1]:
        cur = cur[key]
    cur[keys[-1]] = value
    write_text(path, json.dumps(data, indent=2, sort_keys=True) + "\n")


def edit_source(path, anchor, replacement):
    text = read_text(path)
    if text.count(anchor) != 1:
        return False
    write_text(path, text.replace(anchor, replacement))
    return True


def run_independent(tmp, cert_name="hg_r4_certificates.json"):
    cmd = [
        sys.executable,
        "-I",
        "-B",
        os.path.join(tmp, "independent_checks.py"),
        "--root",
        tmp,
        "--certificates",
        os.path.join(tmp, cert_name),
    ]
    return run_cmd(cmd, tmp)


def snapshot(tmp):
    snap = {}
    for name in SEALED9:
        path = os.path.join(tmp, name)
        if os.path.exists(path):
            snap[name] = sha256_file(path)
    return snap


def log(msg):
    print(msg, file=sys.stderr)


def main():
    sys.dont_write_bytecode = True
    parser = argparse.ArgumentParser(description="Round 4 mutation harness")
    parser.add_argument("--root", default=".")
    args = parser.parse_args()
    root = args.root

    records = []

    def record(cat, rid, detected, classification, stage, designated, seals_ok=True):
        records.append({
            "cat": cat,
            "id": rid,
            "detected": detected,
            "classification": classification,
            "stage": stage,
            "designated": designated,
            "seals_ok": seals_ok,
        })
        log("[" + cat + "] " + rid + " detected=" + str(detected) + " class=" + classification + " stage=" + str(stage))

    # Category A: JSON and certificate value mutations.
    for rid, keys, value in A_MUTATIONS:
        with tempfile.TemporaryDirectory() as tmp:
            copy_bundle(root, tmp)
            edit_json(os.path.join(tmp, "hg_r4_certificates.json"), keys, value)
            rc, out, err = run_independent(tmp)
            record("json_value", rid, rc != 0, classify(rc, err), "independent_checks", "independent_checks")

    # Category B: substantive source-logic mutations of the generator.
    for rid, anchor, replacement in B_MUTATIONS:
        with tempfile.TemporaryDirectory() as tmp:
            copy_bundle(root, tmp)
            target = os.path.join(tmp, "verify_hg_r4.py")
            if not edit_source(target, anchor, replacement):
                record("source_logic", rid, True, "exception", "harness_anchor", "independent_checks")
                continue
            gen = os.path.join(tmp, "gen.json")
            cmd = [sys.executable, "-I", "-B", target, "--root", tmp, "--out", gen]
            rcv, outv, errv = run_cmd(cmd, tmp)
            if rcv != 0:
                record("source_logic", rid, True, classify(rcv, errv), "generator", "independent_checks")
                continue
            rc, out, err = run_independent(tmp, "gen.json")
            record("source_logic", rid, rc != 0, classify(rc, err), "independent_checks", "independent_checks")

    # Category C: prose, numeral, sign, and theorem-statement mutations.
    for rid, fname, anchor, replacement in C_MUTATIONS:
        with tempfile.TemporaryDirectory() as tmp:
            copy_bundle(root, tmp)
            target = os.path.join(tmp, fname)
            if not edit_source(target, anchor, replacement):
                record("prose", rid, True, "exception", "harness_anchor", "independent_checks")
                continue
            rc, out, err = run_independent(tmp)
            record("prose", rid, rc != 0, classify(rc, err), "independent_checks", "independent_checks")

    # C10: dynamic counts-block mutation (increment the survivors digit).
    with tempfile.TemporaryDirectory() as tmp:
        copy_bundle(root, tmp)
        target = os.path.join(tmp, "STUDY_REPORT.md")
        text = read_text(target)
        start = text.index(MARK_START)
        end = text.index(MARK_END)
        block = text[start:end]
        match = re.search(r"survivors=(\d+)", block)
        if not match:
            record("prose", "C10", True, "exception", "harness_anchor", "independent_checks")
        else:
            old = match.group(0)
            new = "survivors=" + str(int(match.group(1)) + 1)
            write_text(target, text[:start] + block.replace(old, new) + text[end:])
            rc, out, err = run_independent(tmp)
            record("prose", "C10", rc != 0, classify(rc, err), "independent_checks", "independent_checks")

    # Category D: fresh-write refusal probes.
    for probe in D_PROBES:
        rid = probe[0]
        kind = probe[1]
        designated = probe[-1]
        with tempfile.TemporaryDirectory() as tmp:
            copy_bundle(root, tmp)
            if kind == "json":
                edit_json(os.path.join(tmp, "hg_r4_certificates.json"), probe[2], probe[3])
            elif kind == "source":
                ok = edit_source(os.path.join(tmp, probe[2]), probe[3], probe[4])
                if not ok:
                    record("fresh_write_refusal", rid, True, "exception", "harness_anchor", designated)
                    continue
            else:
                ok = edit_source(os.path.join(tmp, probe[2]), probe[3], probe[4])
                if not ok:
                    record("fresh_write_refusal", rid, True, "exception", "harness_anchor", designated)
                    continue
            before = snapshot(tmp)
            cmd = [
                sys.executable,
                "-I",
                "-B",
                os.path.join(tmp, "run_r4.py"),
                "--write",
                "--jobs",
                "2",
            ]
            rc, out, err = run_cmd(cmd, tmp, extra_env={PROBE_ENV: "1"}, timeout=900)
            after = snapshot(tmp)
            seals_ok = before == after
            match = re.search(r"stage=([a-z_]+)", out)
            stage = match.group(1) if match else "unknown"
            detected = (rc != 0) and seals_ok
            record("fresh_write_refusal", rid, detected, classify(rc, err), stage, designated, seals_ok)

    # Dynamic counters from observed runs.
    total = len(records)
    cats = {"json_value": 0, "source_logic": 0, "prose": 0, "fresh_write_refusal": 0}
    survivors = 0
    misattributed = 0
    exception_only = 0
    for rec in records:
        cats[rec["cat"]] = cats[rec["cat"]] + 1
        if not rec["detected"]:
            survivors = survivors + 1
            continue
        if rec["classification"] == "exception":
            exception_only = exception_only + 1
        if rec["stage"] != rec["designated"]:
            misattributed = misattributed + 1

    result = {
        "total": total,
        "categories": cats,
        "survivors": survivors,
        "misattributed": misattributed,
        "exception_only": exception_only,
        "detected": total - survivors,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
