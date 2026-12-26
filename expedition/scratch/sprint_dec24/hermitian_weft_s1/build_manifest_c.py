"""Offline CPU-only manifest builder for Track C (LPI-328c Hermitian-Weft-151M / 37.9M).

Pins wiki.train.raw (11 MB), C4 unique-hostname [2048, 2648) (600 docs x 2,049 UTF-8 bytes)
disjoint from Track B [0, 600) in manifest_b.json with zero 256-byte overlap against
wiki.train.raw, plus 600 deterministic synthetic associative-binding / XOR draws (seed=329,
length=2,048 bytes). Zero bare assertions.
"""
import gzip
import hashlib
import json
from pathlib import Path
import random
from urllib.parse import urlparse

ROOT = Path(__file__).resolve().parent
HUB = Path.home() / ".cache/huggingface/hub"
WIKI_RAW = Path.home() / "hf-releases/cache/wiki.train.raw"
C4 = HUB / "datasets--allenai--c4/snapshots/1588ec454efa1a09f29cd18ddd04fe05fc8653a2/en/c4-validation.00000-of-00008.json.gz"
MANIFEST_B = ROOT.parent / "crystalline_context_s1/manifest_b.json"

EXPECTED_WIKI_SHA = "9e9fa1ad55b1c2c95b08e37dd8e653f638fac2c6de904b79e813611eefbc985f"
EXPECTED_C4_ROWS = 45576
EXPECTED_C4_DOMAINS = 13371
BINDING_SEED = 329
BINDING_N = 600
BINDING_LEN = 2048
PAIRS = ("Aa", "Ab", "Ba", "Bb")
DIGITS = "0123456789"
FILLER = "cdefghijklmnopqrstuvwxyz"  # Lowercase ASCII strictly excluding 'a' and 'b'.


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def sha256_bytes(data):
    return hashlib.sha256(data).hexdigest()


def generate_binding_draw(rng, length=BINDING_LEN):
    """Generate one associative-binding / XOR byte sequence of exact length bytes.

    Layout:
      [0..16):        4 writes in random order, each 4 bytes: k1, k2, digit, '\\n'
                      with 4 distinct ASCII digits sampled uniformly without replacement.
      [16..length-4): random lowercase filler excluding 'a' and 'b'.
      [length-4..):   uniform query k1, k2, '?', answer_digit.
    """
    require(length >= 24 and length % 4 == 0, "binding length must be >=24 and multiple of 4")
    order = list(PAIRS)
    rng.shuffle(order)
    vals = rng.sample(DIGITS, 4)
    mapping = dict(zip(order, vals))
    header = "".join(f"{pair}{mapping[pair]}\n" for pair in order)
    filler_len = length - 20
    filler = "".join(rng.choice(FILLER) for _ in range(filler_len))
    q_pair = rng.choice(PAIRS)
    ans = mapping[q_pair]
    seq = (header + filler + f"{q_pair}?{ans}").encode("ascii")
    require(len(seq) == length, "binding draw length mismatch")
    return seq, q_pair, ans


def build():
    require(WIKI_RAW.is_file(), "missing wiki.train.raw")
    require(C4.is_file(), "missing C4 validation shard")
    require(MANIFEST_B.is_file(), "missing Track B manifest_b.json")

    wiki_bytes = WIKI_RAW.read_bytes()
    wiki_sha = sha256_bytes(wiki_bytes)
    require(wiki_sha == EXPECTED_WIKI_SHA, f"wiki.train.raw sha mismatch: {wiki_sha}")

    man_b = json.loads(MANIFEST_B.read_bytes().decode("utf-8"))
    b_hosts = {d["host_sha256"] for d in man_b["c4"]["docs_b"]}
    expected_c_hosts = man_b["c4"]["track_c_host_sha256"]

    seen = {}
    total_rows = 0
    with gzip.open(C4, "rt", encoding="utf-8") as fh:
        for line in fh:
            total_rows += 1
            row = json.loads(line)
            raw = row["text"].encode("utf-8")
            if len(raw) < 2049:
                continue
            host = (urlparse(row["url"]).hostname or "").lower()
            if host and host not in seen:
                seen[host] = (sha256_bytes(host.encode("utf-8")), raw[:2049])

    require(total_rows == EXPECTED_C4_ROWS, f"C4 row count mismatch: {total_rows}")
    require(len(seen) == EXPECTED_C4_DOMAINS, f"C4 domain count mismatch: {len(seen)}")

    ordered = sorted(seen.items(), key=lambda kv: kv[1][0])
    c_slice = ordered[2048:2648]
    c_hashes = [kv[1][0] for kv in c_slice]
    require(len(c_slice) == 600, "Track C slice length mismatch")
    require(set(c_hashes).isdisjoint(b_hosts), "Track C overlaps Track B hosts")
    require(c_hashes == expected_c_hosts, "Track C hosts differ from manifest_b pin")

    # Exact 256-byte substring non-overlap check: if any 256-byte match exists,
    # at least one 128-byte aligned chunk inside the 2,049-byte doc must occur in wiki_bytes.
    docs_c = []
    for rel_i, (_host, (hsha, doc_b)) in enumerate(c_slice):
        require(len(doc_b) == 2049, f"short Track C doc {rel_i}")
        for off in range(0, len(doc_b) - 127, 128):
            chunk = doc_b[off:off + 128]
            if wiki_bytes.find(chunk) != -1:
                for start in range(max(0, off - 128), min(len(doc_b) - 255, off + 1)):
                    require(wiki_bytes.find(doc_b[start:start + 256]) == -1, f"256B leak doc {rel_i}")
        docs_c.append(dict(idx=2048 + rel_i, host_sha256=hsha, bytes_hex=doc_b.hex()))

    # Deterministic 600-draw associative-binding / XOR benchmark (seed=329, length=2,048).
    rng = random.Random(BINDING_SEED)
    binding_draws = []
    for draw_i in range(BINDING_N):
        seq, q_pair, ans = generate_binding_draw(rng, length=BINDING_LEN)
        binding_draws.append(dict(
            idx=draw_i,
            query=q_pair,
            answer=ans,
            sha256=sha256_bytes(seq),
            bytes_hex=seq.hex(),
        ))

    manifest = dict(
        schema="lpi328c.manifest.v1",
        train_seed=328,
        binding_seed=BINDING_SEED,
        wiki_train=dict(
            filename=WIKI_RAW.name,
            bytes=len(wiki_bytes),
            sha256=wiki_sha,
        ),
        c4=dict(
            revision=C4.parent.parent.name,
            shard_blob=C4.resolve().name,
            total_rows=total_rows,
            unique_domains=len(seen),
            track_c_range=[2048, 2648],
            track_b_manifest_sha256=sha256_bytes(MANIFEST_B.read_bytes()),
            track_b_host_sha256=sorted(b_hosts),
            docs_c=docs_c,
        ),
        binding_eval=dict(
            count=BINDING_N,
            length=BINDING_LEN,
            seed=BINDING_SEED,
            pairs=list(PAIRS),
            filler_alphabet=FILLER,
            draws=binding_draws,
        ),
    )

    out_path = ROOT / "manifest_c.json"
    payload = (json.dumps(manifest, separators=(",", ":"), allow_nan=False) + "\n").encode("utf-8")
    out_path.write_bytes(payload)
    digest = sha256_bytes(payload)
    (ROOT / "manifest_c.sha256").write_text(f"{digest}  {out_path.name}\n", encoding="utf-8")
    print(f"manifest_c.json written: bytes={len(payload)} sha256={digest}")


if __name__ == "__main__":
    build()
