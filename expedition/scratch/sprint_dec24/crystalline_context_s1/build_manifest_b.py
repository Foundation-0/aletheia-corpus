"""Offline CPU-only manifest builder for Track B (LPI-328b Crystalline-Context-1.5B).

Pins Qwen2.5-1.5B, WikiText-2 (2,048 V5 cal + 32,768 fit + 1,025 test), and C4
unique-hostname split [0, 600) disjoint from Track C [2048, 2648) with zero
256-token substring overlap. Zero bare assertions.
"""
import gzip
import hashlib
import json
from pathlib import Path
from urllib.parse import urlparse

import pyarrow.parquet as pq
from tokenizers import Tokenizer

ROOT = Path(__file__).resolve().parent
HUB = Path.home() / ".cache/huggingface/hub"
MODEL = HUB / "models--Qwen--Qwen2.5-1.5B/snapshots/8faed761d45a263340a0528343f099c05c9a4323"
WIKI = HUB / "datasets--Salesforce--wikitext/snapshots/b08601e04326c79dfdd32d625aee71d232d685c3/wikitext-2-raw-v1"
C4 = HUB / "datasets--allenai--c4/snapshots/1588ec454efa1a09f29cd18ddd04fe05fc8653a2/en/c4-validation.00000-of-00008.json.gz"
REPLAY_V5 = ROOT.parent / "gpu_async_hardware_mcp/replay_v5.json"

EXPECTED_WEIGHT_BLOB = "8bff19ad30d83352b41b698b3a39904f966f62029771306387e57cb4b2664073"
EXPECTED_C4_ROWS = 45576
EXPECTED_C4_DOMAINS = 13371


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def sha256_bytes(data):
    return hashlib.sha256(data).hexdigest()


def build():
    require(MODEL.is_dir(), "missing offline Qwen2.5-1.5B snapshot")
    require(WIKI.is_dir(), "missing offline wikitext-2-raw-v1 snapshot")
    require(C4.is_file(), "missing offline c4-validation shard")

    weight_blob = (MODEL / "model.safetensors").resolve().name
    tok_blob = (MODEL / "tokenizer.json").resolve().name
    require(weight_blob == EXPECTED_WEIGHT_BLOB, f"weight blob mismatch: {weight_blob}")

    tok = Tokenizer.from_file(str(MODEL / "tokenizer.json"))

    tr_path = next(WIKI.glob("train-*.parquet"))
    te_path = next(WIKI.glob("test-*.parquet"))
    tr_col = pq.read_table(tr_path, columns=["text"])["text"]
    te_col = pq.read_table(te_path, columns=["text"])["text"]

    # Join first 2048 rows with double newlines; prefix [:2049] matches V3/V4/V5 bit-for-bit.
    tr_text = "\n\n".join(tr_col[:2048].to_pylist())
    tr_ids = tok.encode(tr_text, add_special_tokens=False).ids[:34817]
    require(len(tr_ids) == 34817, f"short WT2 train: {len(tr_ids)}")

    te_text = "\n\n".join(te_col[:512].to_pylist())
    te_ids = tok.encode(te_text, add_special_tokens=False).ids[:1025]
    require(len(te_ids) == 1025, f"short WT2 test: {len(te_ids)}")

    # Verify exact parity with V5 corpus when present.
    v5_parity = False
    if REPLAY_V5.is_file():
        v5_c = json.loads(REPLAY_V5.read_bytes())["corpus"]
        require(tr_ids[:2049] == v5_c["train"]["tokens"], "WT2 train[:2049] V5 mismatch")
        require(te_ids == v5_c["test"]["tokens"], "WT2 test[:1025] V5 mismatch")
        v5_parity = True

    # C4 unique-hostname deterministic filter: >= 2049 UTF-8 bytes, sorted by SHA256(hostname).
    seen = {}
    total_rows = 0
    with gzip.open(C4, "rt", encoding="utf-8") as fh:
        for line in fh:
            total_rows += 1
            row = json.loads(line)
            txt = row["text"]
            if len(txt.encode("utf-8")) < 2049:
                continue
            host = (urlparse(row["url"]).hostname or "").lower()
            if host and host not in seen:
                seen[host] = (sha256_bytes(host.encode("utf-8")), txt)

    require(total_rows == EXPECTED_C4_ROWS, f"C4 row count mismatch: {total_rows}")
    require(len(seen) == EXPECTED_C4_DOMAINS, f"C4 unique domains mismatch: {len(seen)}")

    ordered = sorted(seen.items(), key=lambda kv: kv[1][0])
    c4_b = []
    for idx, (_host, (hsha, txt)) in enumerate(ordered[:600]):
        ids = tok.encode(txt, add_special_tokens=False).ids
        require(len(ids) >= 257, f"C4 Track B doc {idx} short: {len(ids)}")
        c4_b.append(dict(idx=idx, host_sha256=hsha, tokens=ids[:257]))

    c4_c_hashes = [kv[1][0] for kv in ordered[2048:2648]]
    require(len(c4_c_hashes) == 600, "Track C hash slice mismatch")
    require(set(d["host_sha256"] for d in c4_b).isdisjoint(c4_c_hashes), "Track B/C overlap")

    # Zero 256-ID substring leakage across WT2 train, WT2 test, and C4 Track B.
    tr_subs = {tuple(tr_ids[i:i + 256]) for i in range(len(tr_ids) - 255)}
    te_subs = {tuple(te_ids[i:i + 256]) for i in range(len(te_ids) - 255)}
    c4_subs = {tuple(d["tokens"][i:i + 256]) for d in c4_b for i in range(len(d["tokens"]) - 255)}
    require(tr_subs.isdisjoint(te_subs), "WT2 train/test 256-ID leak")
    require(tr_subs.isdisjoint(c4_subs), "WT2 train/C4-B 256-ID leak")
    require(te_subs.isdisjoint(c4_subs), "WT2 test/C4-B 256-ID leak")

    manifest = dict(
        schema="lpi328b.manifest.v1",
        seed=328,
        model=dict(
            repo="Qwen/Qwen2.5-1.5B",
            revision=MODEL.name,
            weight_blob=weight_blob,
            tokenizer_blob=tok_blob,
        ),
        wikitext2=dict(
            revision=WIKI.parent.name,
            train_blob=tr_path.resolve().name,
            test_blob=te_path.resolve().name,
            v5_prefix_parity=v5_parity,
            cal_tokens=tr_ids[:2049],
            fit_tokens=tr_ids[2048:34817],
            fit_windows=256,
            fit_window_len=128,
            test_tokens=te_ids,
        ),
        c4=dict(
            revision=C4.parent.parent.name,
            shard_blob=C4.resolve().name,
            total_rows=total_rows,
            unique_domains=len(seen),
            track_b_range=[0, 600],
            track_c_range=[2048, 2648],
            docs_b=c4_b,
            track_c_host_sha256=c4_c_hashes,
        ),
    )

    out_path = ROOT / "manifest_b.json"
    payload = (json.dumps(manifest, separators=(",", ":"), allow_nan=False) + "\n").encode("utf-8")
    out_path.write_bytes(payload)
    digest = sha256_bytes(payload)
    (ROOT / "manifest_b.sha256").write_text(f"{digest}  {out_path.name}\n", encoding="utf-8")
    print(f"manifest_b.json written: bytes={len(payload)} sha256={digest}")


if __name__ == "__main__":
    build()
