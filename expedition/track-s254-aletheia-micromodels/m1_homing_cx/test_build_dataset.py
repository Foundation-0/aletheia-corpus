#!/usr/bin/env python3
"""R5-style tests for the M1a-v2 frozen trajectory dataset (Track S254 / EXP-Q122).

Covers the transcript.jsonl-joined v2 export (trajectories_v2.jsonl, 8,382 runs:
train=5448 / val=1257 / test=1677, T=20 causal prefix bins, 19 numeric features):
terminal-outcome mapping, footer stripping, R5 footer-swap + future-prefix
invariance, strict chronological monotonicity, causal cumulative monotonicity on
the real export, label consistency, the unseen STALL_TIMEOUT slice counts,
anonymity (zero forbidden tokens), SHA-256 manifest + builder pinning, and
hermetic double-build determinism on a synthetic transcript-joined mini-corpus.

Run 3x: python3 -I -B / python3 -I -O -B / python3 -I -B -W error.
Zero bare asserts; stdlib only; no raw host paths in fixtures or expectations.
"""
from __future__ import annotations

import hashlib
import importlib.util
import json
import math
import os
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("build_dataset", os.path.join(HERE, "build_dataset.py"))
bd = importlib.util.module_from_spec(spec)
spec.loader.exec_module(bd)

HOME = os.path.expanduser("~")
EXP = os.path.join(HOME, "Projects", "expedition")
DATA = os.path.join(HOME, "hf-releases", "aletheia-micromodels", "m1-homing-cx", "data", "trajectories_v2.jsonl")
MANIFEST = os.path.join(HERE, "dataset_manifest.json")

EXPECTED_RUNS = 8382
EXPECTED_SPLITS = {"train": 5448, "val": 1257, "test": 1677}
EXPECTED_RECORDS = EXPECTED_RUNS * bd.T_BINS
EXPECTED_STALLS = {"train": 15, "val": 0, "test": 20}

FORBIDDEN = (
    HOME.encode() + b"/", os.path.basename(HOME).encode(), b"/home/",
    b".gemini", b"scratch/", b"task-", b"Command exited",
    b"ext_worker_run", b"Run aborted", b"Reached max session turns", b"Traceback",
    b"rc=53", b"rc=55", b'"rc=', b"antigravity",
)

SCHEMA_KEYS = {"run_id", "t", "prefix_frac", "split", "source_kind", "outcome_class",
               "y_fail_or_stall", "y_stall", "is_agent_worker", "ts", "f"}


def synth_log(n_body: int = 40, footer: str = "Command exited with code 53", seed_word: str = "alpha") -> bytes:
    lines = [f'{{"type":"assistant","seq":{i},"text":"{seed_word} event {i}"}}' for i in range(n_body)]
    lines.append(footer)
    return ("\n".join(lines) + "\n").encode("utf-8")


def synth_outcome(cls: str) -> dict:
    return {"rc": 0 if cls == bd.OUTCOME_OK else 1, "outcome_class": cls,
            "elapsed_s": None, "has_stall_marker": cls == bd.OUTCOME_STALL,
            "source": "transcript_task", "ts": 1_800_000_000}


def load_manifest() -> dict:
    with open(MANIFEST, "r", encoding="utf-8") as fh:
        return json.load(fh)


def scan_export() -> dict:
    """One streaming pass: schema, per-run causality, labels, split/ts summaries."""
    runs: dict = {}
    splits = {s: {"n_records": 0, "ts_min": None, "ts_max": None} for s in ("train", "val", "test")}
    n_records = 0
    with open(DATA, "r", encoding="utf-8") as fh:
        for line in fh:
            rec = json.loads(line)
            n_records += 1
            if set(rec.keys()) != SCHEMA_KEYS:
                raise RuntimeError(f"schema keys mismatch at record {n_records}")
            if not isinstance(rec["run_id"], str) or len(rec["run_id"]) != 16:
                raise RuntimeError("bad run_id")
            int(rec["run_id"], 16)
            if rec["split"] not in splits:
                raise RuntimeError("bad split enum")
            if rec["source_kind"] not in ("scratch", "task"):
                raise RuntimeError("bad source_kind enum")
            if rec["outcome_class"] not in bd.OUTCOME_ENUM:
                raise RuntimeError("bad outcome enum")
            if not isinstance(rec["t"], int) or not 1 <= rec["t"] <= bd.T_BINS:
                raise RuntimeError("bad t")
            if rec["prefix_frac"] != round(rec["t"] / bd.T_BINS, 3):
                raise RuntimeError("prefix_frac mismatch")
            if rec["y_fail_or_stall"] not in (0, 1) or rec["y_stall"] not in (0, 1):
                raise RuntimeError("bad labels")
            if rec["is_agent_worker"] not in (0, 1):
                raise RuntimeError("bad is_agent_worker")
            if not isinstance(rec["ts"], int):
                raise RuntimeError("bad ts")
            if set(rec["f"].keys()) != set(bd.FEATURE_NAMES):
                raise RuntimeError("feature names mismatch")
            for k, v in rec["f"].items():
                if not isinstance(v, (int, float)) or not math.isfinite(v):
                    raise RuntimeError(f"non-finite feature {k}")
            s = splits[rec["split"]]
            s["n_records"] += 1
            s["ts_min"] = rec["ts"] if s["ts_min"] is None else min(s["ts_min"], rec["ts"])
            s["ts_max"] = rec["ts"] if s["ts_max"] is None else max(s["ts_max"], rec["ts"])
            r = runs.get(rec["run_id"])
            if r is None:
                r = runs[rec["run_id"]] = {
                    "split": rec["split"], "ts": rec["ts"], "outcome": rec["outcome_class"],
                    "y": rec["y_fail_or_stall"], "ys": rec["y_stall"], "aw": rec["is_agent_worker"],
                    "mask": 0, "prev_cum": None, "prev_tool": None, "causal_ok": True,
                }
            else:
                if (r["split"], r["ts"], r["outcome"], r["y"], r["ys"], r["aw"]) != (
                        rec["split"], rec["ts"], rec["outcome_class"],
                        rec["y_fail_or_stall"], rec["y_stall"], rec["is_agent_worker"]):
                    raise RuntimeError(f"run-level fields vary within run {rec['run_id']}")
            r["mask"] |= 1 << rec["t"]
            f = rec["f"]
            cum = (f["cum_bytes_log1p"], f["cum_lines_log1p"])
            tool = f["tool_call_cum_log1p"]
            if r["prev_cum"] is not None:
                if cum[0] < r["prev_cum"][0] - 1e-9 or cum[1] < r["prev_cum"][1] - 1e-9:
                    r["causal_ok"] = False
                if tool < r["prev_tool"] - 1e-9:
                    r["causal_ok"] = False
            r["prev_cum"], r["prev_tool"] = cum, tool
            for k in ("delta_bytes_log1p", "delta_lines_log1p", "tool_call_delta",
                      "write_event_delta", "read_event_delta", "shell_event_delta", "error_token_delta"):
                if f[k] < -1e-9:
                    r["causal_ok"] = False
    return {"runs": runs, "splits": splits, "n_records": n_records}


_SCAN: dict | None = None


def cached_scan() -> dict:
    global _SCAN
    if _SCAN is None:
        _SCAN = scan_export()
    return _SCAN


def make_mini_corpus(root: str) -> tuple[str, str]:
    """Synthetic home+expedition with transcript-joined task, footer task, ext scratch, footer scratch."""
    home = os.path.join(root, "home")
    exp = os.path.join(root, "exp")
    conv = "11111111-2222-3333-4444-555555555555"
    sysdir = os.path.join(home, ".gemini", "antigravity-cli", "brain", conv, ".system_generated")
    os.makedirs(os.path.join(sysdir, "logs"))
    os.makedirs(os.path.join(sysdir, "tasks"))
    os.makedirs(os.path.join(exp, "scratch"))
    body1 = "\n".join(f'{{"type":"assistant","seq":{i},"text":"joined task line {i}"}}' for i in range(40))
    task1 = ("Created At: 2026-11-21T09:59:00Z\n" + body1 + "\nCommand exited with code 0\n").encode()
    with open(os.path.join(sysdir, "tasks", "task-1.log"), "wb") as fh:
        fh.write(task1)
    body2 = "\n".join(f"footer fallback body line {i} with enough bytes to pass the size floor" for i in range(20))
    task2 = ("Created At: 2026-11-22T10:00:00Z\n" + body2 + "\nCommand exited with code 1\n").encode()
    with open(os.path.join(sysdir, "tasks", "task-2.log"), "wb") as fh:
        fh.write(task2)
    sa = synth_log(30, "Command exited with code 53", "scratch-a")
    pa = os.path.join(exp, "scratch", "a.log")
    with open(pa, "wb") as fh:
        fh.write(sa)
    os.utime(pa, (1_800_000_100, 1_800_000_100))
    sb = synth_log(30, "Command exited with code 0", "scratch-b")
    pb = os.path.join(exp, "scratch", "b.log")
    with open(pb, "wb") as fh:
        fh.write(sb)
    os.utime(pb, (1_800_000_200, 1_800_000_200))
    pc = os.path.join(exp, "scratch", "c.log")
    with open(pc, "wb") as fh:
        fh.write(synth_log(10, "still running, no terminal line", "scratch-c"))
    os.utime(pc, (1_800_000_300, 1_800_000_300))
    tline1 = {"created_at": "2026-11-21T10:00:00Z",
              "content": f'{conv}/task-1" finished with result: Command exited with code 0\n'}
    tline2 = {"created_at": "2026-11-22T09:00:00Z",
              "content": f"[ext_worker_run] cli=qwen rc=0 elapsed=12.0s log={pb} ({len(sb)} B)"}
    with open(os.path.join(sysdir, "logs", "transcript.jsonl"), "w", encoding="utf-8", newline="\n") as fh:
        fh.write(json.dumps(tline1) + "\n")
        fh.write(json.dumps(tline2) + "\n")
    return exp, home


class TestM1DatasetV2(unittest.TestCase):
    def test_01_terminal_outcome_mapping(self) -> None:
        cases = {
            "Command exited with code 0": bd.OUTCOME_OK,
            "Command exited with code 53": bd.OUTCOME_STALL,
            "Command exited with code 55": bd.OUTCOME_STALL,
            "Command exited with code 124": bd.OUTCOME_STALL,
            "Command exited with code 137": bd.OUTCOME_STALL,
            "Command exited with code 1": bd.OUTCOME_FAIL,
            "[ext_worker_run] cli=qwen rc=53 elapsed=10.0s log=x (1 B)": bd.OUTCOME_STALL,
            "[ext_worker_run] cli=qwen rc=0 elapsed=10.0s log=x (1 B)": bd.OUTCOME_OK,
            "Run aborted: wall-clock budget of 600s exceeded (--max-wall-time).": bd.OUTCOME_STALL,
            "Reached max session turns for this session. Increase the number of turns.": bd.OUTCOME_STALL,
            "QWEN_RC=0": bd.OUTCOME_OK,
            "ValueError: FALSIFIED(S251-S2): something": bd.OUTCOME_FAIL,
            '{"type":"result","subtype":"success","is_error":false}': bd.OUTCOME_OK,
            '{"type":"result","subtype":"error_max_turns","is_error":true}': bd.OUTCOME_STALL,
            '{"type":"result","subtype":"error_during_execution","is_error":true}': bd.OUTCOME_FAIL,
            '{"payload_type":"run.terminal.completed","payload":{"terminal":"completed","reason":null}}': bd.OUTCOME_OK,
        }
        for line, expected in cases.items():
            self.assertEqual(bd.terminal_outcome(line), expected, msg=line)
        self.assertIsNone(bd.terminal_outcome("some random body content rc=53 mentioned mid-log"))
        self.assertIsNone(bd.terminal_outcome('{"type":"assistant","text":"still running"}'))
        self.assertEqual(bd.rc_to_outcome(0), bd.OUTCOME_OK)
        self.assertEqual(bd.rc_to_outcome(143), bd.OUTCOME_STALL)
        self.assertEqual(bd.rc_to_outcome(2), bd.OUTCOME_FAIL)
        oc, stall = bd.classify_result(0, "DEFERRED_RAM_GUARD held the phase")
        self.assertEqual(oc, bd.OUTCOME_FAIL)
        self.assertFalse(stall)
        oc, stall = bd.classify_result(None, "TimeoutExpired after 600s")
        self.assertEqual(oc, bd.OUTCOME_STALL)
        self.assertTrue(stall)

    def test_02_footer_stripped_before_slicing(self) -> None:
        raw = synth_log(40, "Command exited with code 53")
        run = bd.parse_run(raw, "scratch", "k:fixture", 1_800_000_000.0, synth_outcome(bd.OUTCOME_STALL))
        self.assertIsNotNone(run)
        self.assertEqual(run["outcome_class"], bd.OUTCOME_STALL)
        self.assertEqual(len(run["body"]), 40)
        for ln in run["body"]:
            self.assertNotIn("Command exited", ln)
            self.assertNotIn("rc=53", ln)
        wrapped = (b"Created At: 2026-11-21T09:00:00Z\nCommand: foo\n"
                   + synth_log(20, "Command exited with code 0"))
        run2 = bd.parse_run(wrapped, "task", "k:fixture2", 1_800_000_000.0, synth_outcome(bd.OUTCOME_OK))
        self.assertIsNotNone(run2)
        self.assertEqual(len(run2["body"]), 20)
        self.assertEqual(run2["ts"], 1_800_000_000)

    def test_03_r5_footer_swap_invariance(self) -> None:
        raw_a = synth_log(40, "Command exited with code 53")
        raw_b = synth_log(40, "Command exited with code 0")
        run_a = bd.parse_run(raw_a, "scratch", "k:a", 1_800_000_000.0, synth_outcome(bd.OUTCOME_STALL))
        run_b = bd.parse_run(raw_b, "scratch", "k:b", 1_800_000_000.0, synth_outcome(bd.OUTCOME_OK))
        self.assertIsNotNone(run_a)
        self.assertIsNotNone(run_b)
        self.assertEqual(run_a["body"], run_b["body"])
        recs_a = bd.trajectory_records(run_a, "train")
        recs_b = bd.trajectory_records(run_b, "train")
        self.assertEqual(len(recs_a), bd.T_BINS)
        for ra, rb in zip(recs_a, recs_b):
            self.assertEqual(ra["f"], rb["f"])
        self.assertEqual({r["y_fail_or_stall"] for r in recs_a}, {1})
        self.assertEqual({r["y_fail_or_stall"] for r in recs_b}, {0})
        self.assertEqual({r["y_stall"] for r in recs_a}, {1})
        self.assertEqual({r["y_stall"] for r in recs_b}, {0})

    def test_04_r5_future_prefix_independence(self) -> None:
        lines_a = [f"line {i} alpha" for i in range(40)] + [f"tail {i} beta" for i in range(40)]
        lines_b = [f"line {i} alpha" for i in range(40)] + [f"tail {i} " + "x" * (i + 5) for i in range(40)]
        raw_a = ("\n".join(lines_a) + "\nCommand exited with code 0\n").encode()
        raw_b = ("\n".join(lines_b) + "\nCommand exited with code 55\n").encode()
        run_a = bd.parse_run(raw_a, "task", "k:a", 1_800_000_000.0, synth_outcome(bd.OUTCOME_OK))
        run_b = bd.parse_run(raw_b, "task", "k:b", 1_800_000_000.0, synth_outcome(bd.OUTCOME_STALL))
        recs_a = bd.trajectory_records(run_a, "train")
        recs_b = bd.trajectory_records(run_b, "train")
        for t in range(10):
            self.assertEqual(recs_a[t]["f"], recs_b[t]["f"], msg=f"bin {t + 1}")
        self.assertNotEqual(recs_a[19]["f"], recs_b[19]["f"])

    def test_05_export_zero_forbidden_tokens(self) -> None:
        overlap = max(len(t) for t in FORBIDDEN) - 1
        carry = b""
        with open(DATA, "rb") as fh:
            while True:
                chunk = fh.read(1 << 20)
                if not chunk:
                    break
                window = carry + chunk
                for token in FORBIDDEN:
                    self.assertNotIn(token, window, msg=token.decode("utf-8", "replace"))
                carry = window[-overlap:] if overlap else b""

    def test_06_schema_and_v2_counts(self) -> None:
        scan = cached_scan()
        man = load_manifest()
        self.assertEqual(scan["n_records"], EXPECTED_RECORDS)
        self.assertEqual(scan["n_records"], man["n_records"])
        self.assertEqual(len(scan["runs"]), EXPECTED_RUNS)
        self.assertEqual(man["n_runs"], EXPECTED_RUNS)
        self.assertEqual(man["schema_version"], "m1-homing-cx-trajectories-v2")
        per_split_runs = {s: 0 for s in EXPECTED_SPLITS}
        for r in scan["runs"].values():
            per_split_runs[r["split"]] += 1
        self.assertEqual(per_split_runs, EXPECTED_SPLITS)
        for s, n in EXPECTED_SPLITS.items():
            self.assertEqual(man["splits"][s]["n_runs"], n, msg=s)
            self.assertEqual(scan["splits"][s]["n_records"], n * bd.T_BINS, msg=s)
        self.assertEqual(len(bd.FEATURE_NAMES), 19)
        self.assertEqual(man["feature_names"], list(bd.FEATURE_NAMES))

    def test_07_chronological_split_monotonicity(self) -> None:
        scan = cached_scan()
        man = load_manifest()
        ts = {s: (scan["splits"][s]["ts_min"], scan["splits"][s]["ts_max"]) for s in EXPECTED_SPLITS}
        for s, (lo, hi) in ts.items():
            self.assertIsNotNone(lo, msg=s)
            self.assertLessEqual(lo, hi, msg=s)
        self.assertLessEqual(ts["train"][1], ts["val"][0])
        self.assertLessEqual(ts["val"][1], ts["test"][0])
        for s in EXPECTED_SPLITS:
            self.assertEqual(bd.iso(ts[s][0]), man["splits"][s]["ts_min"], msg=s)
            self.assertEqual(bd.iso(ts[s][1]), man["splits"][s]["ts_max"], msg=s)
        ordered = sorted(scan["runs"].values(), key=lambda r: (r["ts"],))
        splits = [r["split"] for r in ordered]
        self.assertEqual(splits, ["train"] * 5448 + ["val"] * 1257 + ["test"] * 1677)

    def test_08_labels_and_stall_slice(self) -> None:
        scan = cached_scan()
        man = load_manifest()
        stalls = {s: 0 for s in EXPECTED_SPLITS}
        pos = {s: 0 for s in EXPECTED_SPLITS}
        full_mask = (1 << (bd.T_BINS + 1)) - 2
        for rid, r in scan["runs"].items():
            bad = 0 if r["outcome"] == bd.OUTCOME_OK else 1
            stall = 1 if r["outcome"] == bd.OUTCOME_STALL else 0
            self.assertEqual(r["y"], bad, msg=rid)
            self.assertEqual(r["ys"], stall, msg=rid)
            self.assertEqual(r["mask"], full_mask, msg=rid)
            stalls[r["split"]] += stall
            pos[r["split"]] += bad
        self.assertEqual(stalls, EXPECTED_STALLS)
        for s in EXPECTED_SPLITS:
            self.assertEqual(man["splits"][s]["y_stall_pos"], stalls[s], msg=s)
            self.assertEqual(man["splits"][s]["y_fail_or_stall_pos"], pos[s], msg=s)
        self.assertEqual(sum(stalls.values()), man["class_distribution"][bd.OUTCOME_STALL])

    def test_09_real_export_causal_monotonicity(self) -> None:
        scan = cached_scan()
        bad = [rid for rid, r in scan["runs"].items() if not r["causal_ok"]]
        self.assertEqual(bad, [], msg=f"non-causal cumulative features in {len(bad)} runs")

    def test_10_manifest_sha_and_builder_pinning(self) -> None:
        man = load_manifest()
        h = hashlib.sha256()
        nbytes = 0
        with open(DATA, "rb") as fh:
            while True:
                chunk = fh.read(1 << 20)
                if not chunk:
                    break
                h.update(chunk)
                nbytes += len(chunk)
        self.assertEqual(h.hexdigest(), man["data_sha256"])
        self.assertEqual(nbytes, man["data_bytes"])
        self.assertEqual(sum(man["class_distribution"].values()), man["n_runs"])
        self.assertEqual(man["source_breakdown"]["scratch_kept"] + man["source_breakdown"]["task_kept"],
                         man["n_runs"])
        with open(os.path.join(HERE, "build_dataset.py"), "rb") as fh:
            builder_sha = hashlib.sha256(fh.read()).hexdigest()
        self.assertEqual(builder_sha, man["builder_sha256"])

    def test_11_hermetic_rebuild_determinism(self) -> None:
        with tempfile.TemporaryDirectory(prefix="m1v2_hermetic_") as tmp:
            exp, home = make_mini_corpus(tmp)
            out1 = os.path.join(tmp, "d1")
            out2 = os.path.join(tmp, "d2")
            m1 = bd.build(exp, home, out1, os.path.join(tmp, "m1.json"))
            m2 = bd.build(exp, home, out2, os.path.join(tmp, "m2.json"))
            self.assertEqual(m1["data_sha256"], m2["data_sha256"])
            self.assertEqual(m1["n_runs"], 4)
            self.assertEqual(m1["n_records"], 4 * bd.T_BINS)
            self.assertEqual(m1["class_distribution"],
                             {bd.OUTCOME_OK: 2, bd.OUTCOME_STALL: 1, bd.OUTCOME_FAIL: 1})
            self.assertEqual(m1["join_breakdown"]["task_transcript_joined"], 1)
            self.assertEqual(m1["join_breakdown"]["task_footer_fallback"], 1)
            self.assertEqual(m1["join_breakdown"]["scratch_ext_worker_run"], 1)
            self.assertEqual(m1["join_breakdown"]["scratch_footer"], 1)
            self.assertEqual(m1["discovery_stats"]["scratch_no_outcome"], 1)
            with open(os.path.join(out1, "trajectories_v2.jsonl"), "rb") as fh:
                b1 = fh.read()
            with open(os.path.join(out2, "trajectories_v2.jsonl"), "rb") as fh:
                b2 = fh.read()
            self.assertEqual(b1, b2)
            self.assertEqual(hashlib.sha256(b1).hexdigest(), m1["data_sha256"])

    def test_12_chronological_split_boundaries(self) -> None:
        runs = [{"run_id": f"{i:016x}", "ts": 1_800_000_000 + i} for i in range(10)]
        parts = bd.chronological_split(list(reversed(runs)))
        self.assertEqual([len(parts[s]) for s in ("train", "val", "test")], [6, 1, 3])
        self.assertEqual([r["ts"] for r in parts["train"]],
                         [1_800_000_000 + i for i in range(6)])
        tied = [{"run_id": "b" * 16, "ts": 5}, {"run_id": "a" * 16, "ts": 5}]
        parts2 = bd.chronological_split(tied)
        self.assertEqual(parts2["train"][0]["run_id"], "a" * 16)


if __name__ == "__main__":
    unittest.main(verbosity=2)
