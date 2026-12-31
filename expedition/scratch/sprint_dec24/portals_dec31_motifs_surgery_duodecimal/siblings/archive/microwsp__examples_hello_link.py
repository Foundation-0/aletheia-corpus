"""Build two tiny .wsp models, link them into one file, and run in Python + Node.

Run from the repo root:
    python examples/hello_link.py

Generated .wsp files go into a temporary folder by default so your working
tree stays clean. Pass `--out some_dir` if you want to keep the files.
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
import tempfile
from pathlib import Path

import numpy as np

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import microwsp as mw  # noqa: E402

SAMPLE_LOG = (
    "db_west: started health check\n"
    "# error: this comment line should be ignored\n"
    "db_west: retrying connection\n"
    "worker_1: out of memory on shard 4\n"
    "db_west: connection timed out again\n"
    "cache_2: fatal disk full on /var/data\n"
    "worker_1: healthy\n"
)


def build_alert_scanner(out_path: Path) -> dict:
    """Model 1: spot alert words/phrases, while ignoring text after `#`."""
    # Step 1: mark every byte that comes BEFORE any `#` on the same line.
    # Embedding has 1 channel: 1 on `#` (ASCII 35), 0 everywhere else.
    tok_emb = np.zeros((128, 1), dtype=np.int8)
    tok_emb[ord("#"), 0] = 1

    # Left-to-right running sum of `#` before the current column.
    pref1_w = np.array([[1]], dtype=np.int8)

    # Gate input is [is_hash_here, hashes_seen_to_the_left].
    # Output is clamp01(1 - is_hash_here - hashes_seen_to_the_left).
    # That equals 1 on active text and 0 on `#` and everything after it.
    gate1_w = np.array([[-1], [-1]], dtype=np.int8)
    gate1_b = np.array([1.0], dtype=np.float32)

    # Step 2: lowercase word lookup table (runs only on non-comment cells).
    # CSR tables store signed int8 weights (-127..127) multiplied by `scale` at runtime,
    # so weight 10 with scale 0.1 gives 1.0 on a match.
    lut = mw.make_lut("abcdefghijklmnopqrstuvwxyz0123456789_", case_fold=True)
    table = mw.build_sparse_table(
        {
            mw.hash_token("error", lut): {0: 10},
            mw.hash_token("fatal", lut): {0: 10},
            mw.hash_token("panic", lut): {0: 10},
            mw.hash_ngram(["disk", "full"], lut): {1: 10},
            mw.hash_ngram(["out", "of", "memory"], lut): {1: 10},
        },
        out_dim=2,
        scale=0.1,
    )

    # Step 3: turn the 2 lookup features into a 0..1 probability per line.
    # sigmoid(6 * x - 3) gives 0.047 on 0 hits, 0.953 on 1 hit, and 1.000 on 2 hits.
    line_w = np.array([[1], [1]], dtype=np.int8)
    line_scale = np.array([6.0], dtype=np.float32)
    line_b = np.array([-3.0], dtype=np.float32)

    manifest = {
        "module_name": "alerts",
        "grid_cols": 128,
        "tab_width": 2,
        "num_regs": 2,
        "blocks": [
            {
                "id": "comment_mask",
                "type": "byte_conv_prefix",
                "tok_emb": "mask.tok_emb",
                "pref1_w": "mask.pref1_w",
                "pref1_exclusive": True,
                "gate1_w": "mask.gate1_w",
                "gate1_b": "mask.gate1_b",
                "gate1_act": "clamp01",
                "cell_out": "active_text",
                "out_offset": 0,
                "out_dim": 0,
            },
            {
                "id": "phrase_lookup",
                "type": "sparse_assoc",
                "mode": "token_hash",
                "lut": "lut.words",
                "mask_bus": "active_text",
                "mask_channel": 0,
                "mask_threshold": 0.5,
                "ngram_orders": [1, 2, 3],
                "table": "sp.alerts",
                "reduce": "clamp01",
                "out_offset": 0,
                "out_dim": 2,
            },
            {
                "id": "readout",
                "type": "banded_attn_readout",
                "in_offset": 0,
                "in_dim": 2,
                "line_w": "ro.line_w",
                "line_b": "ro.line_b",
                "head_names": ["alert"],
                "doc_pool": "max",
            },
        ],
    }

    tensors = {
        "trits": {
            "mask.tok_emb": tok_emb,
            "mask.pref1_w": pref1_w,
            "mask.gate1_w": gate1_w,
            "ro.line_w": (line_w, line_scale),
        },
        "vecs": {
            "mask.gate1_b": gate1_b,
            "ro.line_b": line_b,
        },
        "luts": {"lut.words": lut},
        "sparse_tables": {"sp.alerts": table},
    }
    return mw.save(manifest, tensors, out_path)


def build_repeat_watcher(out_path: Path) -> dict:
    """Model 2: count how often the first word on each line repeats across lines."""
    lut = mw.make_lut("abcdefghijklmnopqrstuvwxyz0123456789_", case_fold=True)

    # Working columns layout (num_regs = 4):
    #   [0]: bucket id (1..32) for the first word on the line (0 if blank)
    #   [1]: total word count on the line
    #   [2]: how many times this key appeared BEFORE this line
    #   [3]: highest count seen across all keys so far
    #
    # looped_state cell_in = [col0, col1, m_prev_key, m_prev_max] (4 values).
    # h_t fires 1.0 whenever the line has at least one word (col1 > 0.5).
    h_w = np.array([[0], [1], [0], [0]], dtype=np.int8)
    h_b = np.array([-0.5], dtype=np.float32)
    slot_val_w = np.array([[1]], dtype=np.int8)
    slot_val_b = np.array([0.0], dtype=np.float32)

    # Flag a line when its leading key already appeared 2+ times before.
    line_w = np.array([[1], [0]], dtype=np.int8)
    line_scale = np.array([4.0], dtype=np.float32)
    line_b = np.array([-6.0], dtype=np.float32)

    manifest = {
        "module_name": "repeats",
        "grid_cols": 128,
        "tab_width": 2,
        "num_regs": 4,
        "blocks": [
            {
                "id": "first_word_key",
                "type": "sparse_assoc",
                "mode": "key_hash",
                "lut": "lut.words",
                "select": "first",
                "num_keys": 1,
                "num_buckets": 32,
                "emit_count": True,
                "out_offset": 0,
                "out_dim": 2,
            },
            {
                "id": "count_slots",
                "type": "looped_state",
                "in_offset": 0,
                "in_dim": 2,
                "out_offset": 2,
                "out_dim": 2,
                "state_dim": 0,
                "h_w": "ls.h_w",
                "h_b": "ls.h_b",
                "h_act": "step",
                "out_sources": ["m_prev"],
                "slots": {
                    "num_slots": 32,
                    "slot_dim": 1,
                    "read_key_regs": [0],
                    "read_reduce": "max",
                    "slot_summary": ["max"],
                    "write_key_regs": [0],
                    "slot_mode": "accumulate",
                    "slot_min": 0.0,
                    "slot_max": 10.0,
                    "slot_val_w": "ls.sv_w",
                    "slot_val_b": "ls.sv_b",
                },
            },
            {
                "id": "readout",
                "type": "banded_attn_readout",
                "in_offset": 2,
                "in_dim": 2,
                "line_w": "ro.line_w",
                "line_b": "ro.line_b",
                "head_names": ["repeat_key"],
                "doc_pool": "max",
            },
        ],
    }

    tensors = {
        "trits": {
            "ls.h_w": h_w,
            "ls.sv_w": slot_val_w,
            "ro.line_w": (line_w, line_scale),
        },
        "vecs": {
            "ls.h_b": h_b,
            "ls.sv_b": slot_val_b,
            "ro.line_b": line_b,
        },
        "luts": {"lut.words": lut},
    }
    return mw.save(manifest, tensors, out_path)


def run_node(wsp_path: Path, text: str) -> dict | None:
    engine_mjs = REPO_ROOT / "microwsp" / "engine.mjs"
    try:
        proc = subprocess.run(
            ["node", str(engine_mjs), str(wsp_path)],
            input=text,
            text=True,
            capture_output=True,
            encoding="utf-8",
            check=False,
        )
    except FileNotFoundError:
        return None
    if proc.returncode != 0:
        raise RuntimeError(f"Node.js failed: {proc.stderr.strip()}")
    return json.loads(proc.stdout.strip())


def run_demo(out_dir: Path) -> None:
    alert_path = out_dir / "alert_scan.wsp"
    repeat_path = out_dir / "repeat_watch.wsp"
    combined_path = out_dir / "combined.wsp"

    info_a = build_alert_scanner(alert_path)
    info_r = build_repeat_watcher(repeat_path)
    info_c = mw.link([alert_path, repeat_path], combined_path)

    print("1. Built and linked .wsp files:")
    print(f"   alert_scan.wsp   {info_a['size_bytes']:>5} bytes ({info_a['size_kib']:.2f} KiB)")
    print(f"   repeat_watch.wsp {info_r['size_bytes']:>5} bytes ({info_r['size_kib']:.2f} KiB)")
    print(f"   combined.wsp     {info_c['size_bytes']:>5} bytes ({info_c['size_kib']:.2f} KiB)")

    res_a = mw.run(mw.load(alert_path), SAMPLE_LOG)
    res_r = mw.run(mw.load(repeat_path), SAMPLE_LOG)
    res_c = mw.run(mw.load(combined_path), SAMPLE_LOG)

    print("\n2. Per-line scores from combined.wsp:")
    lines = SAMPLE_LOG.splitlines()
    p_alert = res_c["line_probs"]["alerts.alert"]
    p_repeat = res_c["line_probs"]["repeats.repeat_key"]
    for idx, line in enumerate(lines, start=1):
        print(f"   L{idx}  alert={p_alert[idx - 1]:.3f}  repeat={p_repeat[idx - 1]:.3f}  | {line}")

    link_diff = max(
        float(np.max(np.abs(res_a["line_probs"]["alert"] - p_alert))),
        float(np.max(np.abs(res_r["line_probs"]["repeat_key"] - p_repeat))),
        abs(res_a["scores"]["alert"] - res_c["scores"]["alerts.alert"]),
        abs(res_r["scores"]["repeat_key"] - res_c["scores"]["repeats.repeat_key"]),
    )
    print(f"\n3. Standalone vs linked max diff (Python): {link_diff:.6f}")

    js_c = run_node(combined_path, SAMPLE_LOG)
    if js_c is None:
        print("4. Node.js not found on PATH (skipped JS parity check).")
        return

    js_diff = max(
        float(np.max(np.abs(p_alert - np.asarray(js_c["line_probs"]["alerts.alert"], dtype=np.float32)))),
        float(np.max(np.abs(p_repeat - np.asarray(js_c["line_probs"]["repeats.repeat_key"], dtype=np.float32)))),
        abs(res_c["scores"]["alerts.alert"] - float(js_c["scores"]["alerts.alert"])),
        abs(res_c["scores"]["repeats.repeat_key"] - float(js_c["scores"]["repeats.repeat_key"])),
    )
    print(f"4. Python vs Node.js max diff (combined):  {js_diff:.2e}")


def main() -> int:
    parser = argparse.ArgumentParser(description="Build, link, and run two tiny .wsp models.")
    parser.add_argument(
        "--out",
        default=None,
        help="Optional directory to keep the generated .wsp files (uses a temp dir by default).",
    )
    args = parser.parse_args()

    if args.out is not None:
        out_dir = Path(args.out)
        out_dir.mkdir(parents=True, exist_ok=True)
        run_demo(out_dir)
        print(f"\nSaved files in: {out_dir}")
        return 0

    with tempfile.TemporaryDirectory() as tmp:
        run_demo(Path(tmp))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
