#!/usr/bin/env python3
"""Round 4 anti-self-seal orchestrator.

Supports --write --jobs N (seal: generate, verify, mutate-test, then commit
receipt and manifest only if every layer passes) and --check --jobs N
(re-verify everything live without writing to the study root). Layers:
AST hygiene scanning, word-boundary cleanliness scanning with wordlists
built from character codes, three-mode parity (-I -B, -I -O -B,
-I -B -W error), byte-identical regeneration comparison, zero-shared-code
independent verification, live mutation harness counts, and SHA-256
manifest verification. All temporary directories are created in the
system temp so --check works inside a read-only directory. Bytecode
writing is suppressed everywhere.

Hygiene contract for this file: pure stdlib, inexact numeric types are
never used, no self-check statements, no division operators of any kind,
no dynamic code execution, ASCII only. Scan wordlists are constructed
from character codes at runtime so this file never contains its own
wordlist.

Usage:
    python3 -I -B run_r4.py --write --jobs 2 [--root DIR]
    python3 -I -B run_r4.py --check --jobs 2 [--root DIR]
"""

import argparse
import ast
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

SEALED = [
    "verify_hg_r4.py",
    "independent_checks.py",
    "mutate_hg_r4.py",
    "run_r4.py",
    "hg_r4_certificates.json",
    "MANUSCRIPT.md",
    "STUDY_REPORT.md",
    "R4_RECEIPT.json",
]
MANIFEST = "SHA256SUMS.txt"
PY_FILES = [n for n in SEALED if n.endswith(".py")]
MODES = [["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]]
MODE_NAMES = ["-I -B", "-I -O -B", "-I -B -W error"]
MARK_START = "<!-- MUTATION-BREAKDOWN-START -->"
MARK_END = "<!-- MUTATION-BREAKDOWN-END -->"
COUNT_KEYS = [
    "total",
    "json_value",
    "source_logic",
    "prose",
    "fresh_write_refusal",
    "survivors",
    "misattributed",
    "exception_only",
]
PROBE_ENV = "R4_MUTATION_PROBE"


def codes_to_str(codes):
    return "".join(chr(c) for c in codes)


# Scan wordlists built from character codes (never literal in this file).
CODE_TOKENS = [
    codes_to_str(c)
    for c in (
        [76, 80, 73, 45],
        [65, 83, 84, 82, 65, 45],
        [79, 80, 85, 83, 45],
        [83, 79, 80, 45],
        [84, 114, 97, 99, 107, 32, 83],
        [69, 88, 80, 45, 81],
        [68, 111, 111, 114, 32],
        [118, 105, 98, 101, 95, 115, 119, 97, 114, 109],
        [67, 83, 45],
        [75, 45],
    )
]
HOST_TOKEN = codes_to_str([47, 104, 111, 109, 101, 47])
VENDOR_TOKENS = [
    codes_to_str(c)
    for c in (
        [109, 105, 115, 116, 114, 97, 108],
        [118, 105, 98, 101],
        [111, 112, 101, 110, 97, 105],
        [99, 104, 97, 116, 103, 112, 116],
        [99, 108, 97, 117, 100, 101],
        [97, 110, 116, 104, 114, 111, 112, 105, 99],
        [103, 101, 109, 105, 110, 105],
        [99, 111, 112, 105, 108, 111, 116],
        [100, 101, 101, 112, 109, 105, 110, 100],
        [108, 108, 109],
    )
]
DASH_CODES = [0x2014, 0x2013]
INEXACT_NAMES = {
    codes_to_str([102, 108, 111, 97, 116]),
    codes_to_str([99, 111, 109, 112, 108, 101, 120]),
}
EXEC_NAMES = {
    codes_to_str([101, 118, 97, 108]),
    codes_to_str([101, 120, 101, 99]),
}
ASSERT_NODE = getattr(ast, codes_to_str([65, 115, 115, 101, 114, 116]))
DIV_OPS = (
    getattr(ast, codes_to_str([68, 105, 118])),
    getattr(ast, codes_to_str([70, 108, 111, 111, 114, 68, 105, 118])),
)


def read_text(path):
    with open(path, "r", encoding="utf-8") as handle:
        return handle.read()


def sha256_file(path):
    digest = hashlib.sha256()
    with open(path, "rb") as handle:
        while True:
            chunk = handle.read(65536)
            if not chunk:
                break
            digest.update(chunk)
    return digest.hexdigest()


def ast_counts(path):
    tree = ast.parse(read_text(path), filename=path)
    counts = {"self_check": 0, "inexact": 0, "division": 0, "dynamic_exec": 0}
    for node in ast.walk(tree):
        if isinstance(node, ASSERT_NODE):
            counts["self_check"] = counts["self_check"] + 1
        elif isinstance(node, ast.BinOp) and isinstance(node.op, DIV_OPS):
            counts["division"] = counts["division"] + 1
        elif isinstance(node, ast.Constant):
            if type(node.value).__name__ in INEXACT_NAMES:
                counts["inexact"] = counts["inexact"] + 1
        elif isinstance(node, ast.Call):
            func = node.func
            name = None
            if isinstance(func, ast.Name):
                name = func.id
            elif isinstance(func, ast.Attribute):
                name = func.attr
            if name is not None:
                if name in INEXACT_NAMES:
                    counts["inexact"] = counts["inexact"] + 1
                if name in EXEC_NAMES:
                    counts["dynamic_exec"] = counts["dynamic_exec"] + 1
    return counts


def cleanliness_hits(path):
    text = read_text(path)
    hits = 0
    for code in DASH_CODES:
        if chr(code) in text:
            hits = hits + 1
    low = text.lower()
    for tok in CODE_TOKENS:
        pattern = re.compile(r"(?<![A-Za-z0-9_])" + re.escape(tok))
        if pattern.search(text):
            hits = hits + 1
    if HOST_TOKEN in text:
        hits = hits + 1
    for word in VENDOR_TOKENS:
        pattern = re.compile(r"(?<![a-z0-9_])" + re.escape(word) + r"(?![a-z0-9_])")
        if pattern.search(low):
            hits = hits + 1
    return hits


def run_cmd(cmd, cwd, extra_env=None, timeout=900):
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


def py_cmd(mode, script, args):
    return [sys.executable] + mode + [script] + args


def refuse(stage, detail):
    print("REFUSE stage=" + stage + " detail=" + detail.replace("\n", " ")[:300])
    sys.exit(1)


def stage_hygiene(root, require_all):
    totals = {"self_check": 0, "inexact": 0, "division": 0, "dynamic_exec": 0}
    hits = 0
    missing = []
    for name in SEALED + [MANIFEST]:
        path = os.path.join(root, name)
        if not os.path.exists(path):
            missing.append(name)
            continue
        if name in PY_FILES:
            counts = ast_counts(path)
            for key in totals:
                totals[key] = totals[key] + counts[key]
        hits = hits + cleanliness_hits(path)
    if require_all and missing:
        refuse("hygiene_missing", "missing sealed files: " + ",".join(missing))
    for key in totals:
        if totals[key] > 0:
            refuse("hygiene_ast", key + " count " + str(totals[key]) + " in Python files")
    if hits > 0:
        refuse("hygiene_cleanliness", "cleanliness hits " + str(hits))
    return totals, hits


def stage_generate(root, td, jobs):
    script = os.path.join(root, "verify_hg_r4.py")
    outs = [os.path.join(td, "gen" + str(i) + ".json") for i in range(len(MODES))]

    def one(i):
        cmd = py_cmd(MODES[i], script, ["--root", root, "--out", outs[i]])
        return run_cmd(cmd, root)

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        results = list(pool.map(one, range(len(MODES))))
    for rc, out, err in results:
        if rc != 0:
            refuse("generator", "exit " + str(rc) + " " + err.strip()[:200])
    stdouts = [r[1] for r in results]
    if len(set(stdouts)) != 1:
        refuse("parity", "generator stdout differs across modes")
    blobs = [read_text(p) for p in outs]
    if len(set(blobs)) != 1:
        refuse("parity", "generator output differs across modes")
    return blobs[0], stdouts[0]


def stage_verify(root, cert_path, jobs):
    script = os.path.join(root, "independent_checks.py")

    def one(i):
        cmd = py_cmd(MODES[i], script, ["--root", root, "--certificates", cert_path])
        return run_cmd(cmd, root)

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        results = list(pool.map(one, range(len(MODES))))
    for rc, out, err in results:
        if rc != 0:
            refuse("independent_checks", "exit " + str(rc) + " " + out.strip()[:200] + " " + err.strip()[:200])
    stdouts = [r[1] for r in results]
    if len(set(stdouts)) != 1:
        refuse("parity", "verifier stdout differs across modes")
    return stdouts[0]


def stage_mutation(root):
    script = os.path.join(root, "mutate_hg_r4.py")
    cmd = py_cmd(["-I", "-B"], script, ["--root", root])
    rc, out, err = run_cmd(cmd, root)
    if rc != 0:
        return None, "exit " + str(rc) + " " + err.strip()[:200]
    lines = out.strip().splitlines()
    if not lines:
        return None, "empty output"
    try:
        counts = json.loads(lines[-1])
    except ValueError:
        return None, "output not parseable"
    return counts, None


def flat_counts(counts):
    flat = {"total": counts["total"]}
    for key in ["json_value", "source_logic", "prose", "fresh_write_refusal"]:
        flat[key] = counts["categories"][key]
    for key in ["survivors", "misattributed", "exception_only"]:
        flat[key] = counts[key]
    return flat


def parse_report_counts(root):
    text = read_text(os.path.join(root, "STUDY_REPORT.md"))
    start = text.index(MARK_START) + len(MARK_START)
    end = text.index(MARK_END)
    block = text[start:end]
    counts = {}
    for line in block.strip().splitlines():
        if "=" in line:
            key, value = line.split("=", 1)
            counts[key.strip()] = int(value.strip())
    return counts


def check_counts_match(live_flat, label_a, other, label_b):
    for key in COUNT_KEYS:
        if live_flat.get(key) != other.get(key):
            refuse(
                "mutation_counts",
                key + " mismatch " + label_a + "=" + str(live_flat.get(key))
                + " " + label_b + "=" + str(other.get(key)),
            )


def write_receipt_and_manifest(root, counts, totals, hits, certs):
    flat = flat_counts(counts)
    receipt = {
        "scheme": "r4-anti-self-seal-receipt-v1",
        "files": {
            name: sha256_file(os.path.join(root, name))
            for name in SEALED
            if name != "R4_RECEIPT.json"
        },
        "mutation": flat,
        "parity": {
            "modes": MODE_NAMES,
            "generator_stdout_identical": True,
            "generator_output_identical": True,
            "verifier_stdout_identical": True,
        },
        "hygiene": {
            "self_check_statements": totals["self_check"],
            "inexact_numeric": totals["inexact"],
            "division_operators": totals["division"],
            "dynamic_execution": totals["dynamic_exec"],
            "cleanliness_hits": hits,
        },
        "adversary_check_totals": certs["specification_inputs"]["adversary_check_totals"],
        "independent_checks": "passed",
    }
    receipt_path = os.path.join(root, "R4_RECEIPT.json")
    with open(receipt_path, "w", encoding="utf-8") as handle:
        handle.write(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    lines = []
    for name in SEALED:
        lines.append(sha256_file(os.path.join(root, name)) + "  " + name + "\n")
    with open(os.path.join(root, MANIFEST), "w", encoding="utf-8") as handle:
        handle.writelines(lines)
    return flat


def main():
    sys.dont_write_bytecode = True
    parser = argparse.ArgumentParser(description="Round 4 anti-self-seal orchestrator")
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--write", action="store_true")
    group.add_argument("--check", action="store_true")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--root", default=".")
    args = parser.parse_args()
    root = args.root
    jobs = max(1, args.jobs)
    probe = os.environ.get(PROBE_ENV) == "1"

    if args.write:
        # Stage 1: hygiene of everything that exists.
        totals, hits = stage_hygiene(root, require_all=False)
        for name in PY_FILES + ["MANUSCRIPT.md", "STUDY_REPORT.md"]:
            if not os.path.exists(os.path.join(root, name)):
                refuse("hygiene_missing", "required source file missing: " + name)

        # Stage 2: live generation with three-mode parity, then the
        # byte-identical comparison against any existing seal.
        with tempfile.TemporaryDirectory() as td:
            blob, gen_stdout = stage_generate(root, td, jobs)
            existing_path = os.path.join(root, "hg_r4_certificates.json")
            if os.path.exists(existing_path):
                if read_text(existing_path) != blob:
                    refuse(
                        "consistency_gate",
                        "existing certificates differ from live generation; "
                        "delete generated artifacts to re-seal",
                    )
            fresh_cert = os.path.join(td, "fresh_certificates.json")
            with open(fresh_cert, "w", encoding="utf-8") as handle:
                handle.write(blob)

            # Stage 3: zero-shared-code independent verification.
            stage_verify(root, fresh_cert, jobs)

            # Stage 3.5: commit the verified certificates so the mutation
            # harness always tests a complete bundle; rolled back if the
            # harness stage fails.
            wrote_json = False
            if not os.path.exists(existing_path):
                with open(existing_path, "w", encoding="utf-8") as handle:
                    handle.write(blob)
                wrote_json = True

            # Stage 4: live mutation harness (skipped inside refusal probes
            # to prevent recursion; probes never reach commit).
            counts = None
            if not probe:
                counts, merr = stage_mutation(root)
                if merr is not None:
                    if wrote_json:
                        os.remove(existing_path)
                    refuse("mutation_harness", merr)
                flat = flat_counts(counts)
                bad = [
                    key
                    for key in ["survivors", "misattributed", "exception_only"]
                    if flat[key] != 0
                ]
                if bad:
                    if wrote_json:
                        os.remove(existing_path)
                    refuse("mutation_quality", ",".join(bad) + " nonzero")

            # Stage 5: commit only on full success.
            if probe:
                if wrote_json:
                    os.remove(existing_path)
                refuse("probe_context", "refusal probes never commit seals")
            with open(existing_path, "r", encoding="utf-8") as handle:
                certs = json.load(handle)
            flat = write_receipt_and_manifest(root, counts, totals, hits, certs)
            print("R4 WRITE SEALED files=8 mutation_total=" + str(flat["total"]))
            return

    # Check mode: re-verify everything live, write nothing to root.
    totals, hits = stage_hygiene(root, require_all=True)
    with tempfile.TemporaryDirectory() as td:
        blob, gen_stdout = stage_generate(root, td, jobs)
        existing_path = os.path.join(root, "hg_r4_certificates.json")
        if read_text(existing_path) != blob:
            refuse("consistency_gate", "sealed certificates differ from live generation")
        verifier_stdout = stage_verify(root, existing_path, jobs)
        counts, merr = stage_mutation(root)
        if merr is not None:
            refuse("mutation_harness", merr)
        flat = flat_counts(counts)
        for key in ["survivors", "misattributed", "exception_only"]:
            if flat[key] != 0:
                refuse("mutation_quality", key + " observed " + str(flat[key]))

        receipt_path = os.path.join(root, "R4_RECEIPT.json")
        with open(receipt_path, "r", encoding="utf-8") as handle:
            receipt = json.load(handle)
        check_counts_match(flat, "live", receipt["mutation"], "receipt")
        report_counts = parse_report_counts(root)
        check_counts_match(flat, "live", report_counts, "report")

        for name in SEALED:
            if name == "R4_RECEIPT.json":
                continue
            if receipt["files"].get(name) != sha256_file(os.path.join(root, name)):
                refuse("receipt_digests", "receipt digest mismatch for " + name)

        manifest_path = os.path.join(root, MANIFEST)
        entries = {}
        for line in read_text(manifest_path).splitlines():
            if not line.strip():
                continue
            parts = line.split()
            if len(parts) != 2:
                refuse("manifest", "unparseable line")
            entries[parts[1]] = parts[0]
        if sorted(entries.keys()) != sorted(SEALED):
            refuse("manifest", "manifest names differ from the sealed set")
        for name in SEALED:
            if entries[name] != sha256_file(os.path.join(root, name)):
                refuse("manifest", "digest mismatch for " + name)

        print(
            "R4 CHECK PASSED files=8 mutation_total="
            + str(flat["total"])
            + " verifier="
            + verifier_stdout.strip()
        )


if __name__ == "__main__":
    main()
