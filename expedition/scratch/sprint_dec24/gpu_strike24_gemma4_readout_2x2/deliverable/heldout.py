"""Construct scored windows only after the model, scripts and protocol are frozen."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from lock import *
from tokenizers import Tokenizer
import pyarrow.parquet as pq


def grams(x, n):
    return {x[i : i + n] for i in range(len(x) - n + 1)}


def build():
    verify()
    proof = read(S23 / "results/overlap.json")
    check(proof["freeze"] == sha(S23 / "results/freeze.sha256"), "old freeze")
    check(sha(OLD / "data.json") == proof["data_sha256"], "old corpus")
    old = read(OLD / "data.json")
    cal = read(OLD / "cal.json")
    check(old["cal"] == cal, "calibration")
    tok = Tokenizer.from_file(str(A / "tokenizer.json"))

    def features(seq):
        return grams(tuple([2] + seq), 8), grams(
            tok.decode(seq, skip_special_tokens=False), 64
        )

    def index(rows):
        a, b = features(sum(rows, []))
        for w in rows:
            u, v = features(w)
            a.update(u)
            b.update(v)
        return a, b

    previous = old["eval"]
    prior_windows = sum((previous[k] for k in SPLITS), [])
    groups = dict(
        calibration=cal[:48],
        hyper=cal[56:],
        selection=cal[48:56],
        all_cal=cal,
        old_test=prior_windows,
        old_prompts=sum(old["prompts"].values(), []),
    )
    groups.update({"old_" + k: previous[k] for k in SPLITS})
    refs = {k: index(rows) for k, rows in groups.items()}
    used8 = set().union(*(a for a, b in refs.values()))
    used64 = set().union(*(b for a, b in refs.values()))
    paths = {
        "wiki": next(
            (
                HUB
                / "datasets--Salesforce--wikitext/snapshots"
                / reference["dataset"]["revision"]
                / "wikitext-2-raw-v1"
            ).glob("test-*.parquet")
        ),
        "math": HUB
        / "datasets--openai--gsm8k/snapshots/740312add88f781978c0658806c59bc2815b9866/main/test-00000-of-00001.parquet",
        "arc": HUB
        / "datasets--allenai--ai2_arc/snapshots/210d026faf9955653af8916fad021475a3f00453/ARC-Challenge/test-00000-of-00001.parquet",
    }
    fresh = {}
    offsets = {}
    skips = {}
    for k, path in paths.items():
        pin = proof["sources"][k]
        check(sha(path) == pin["file_sha256"], k)
        rows = pq.read_table(path).to_pylist()
        if k == "wiki":
            lines = [r["text"] for r in rows]
        elif k == "math":
            lines = [r["question"] + "\n" + r["answer"] for r in rows]
        else:
            lines = [
                r["question"] + "\n" + "\n".join(r["choices"]["text"]) for r in rows
            ]
        ids = tok.encode("\n\n".join(lines), add_special_tokens=False).ids
        check(digest(json.dumps(ids).encode()) == pin["ids_sha256"], "tokenization")
        off = pin["offset"] + 2048
        for key in ["long", "wiki"] if k == "wiki" else [k]:
            width, count = (512, 32) if key == "long" else (256, 8)
            fresh[key] = []
            offsets[key] = []
            skips[key] = 0
            while len(fresh[key]) < count:
                w = ids[off : off + width]
                check(len(w) == width, "insufficient " + key)
                u, v = features(w)
                if u & used8 or v & used64:
                    skips[key] += 1
                else:
                    fresh[key].append(w)
                    offsets[key].append(off)
                    used8.update(u)
                    used64.update(v)
                off += width
    counts = {}
    seen8, seen64 = set(), set()
    for key in SPLITS:
        a, b = set(), set()
        for w in fresh[key]:
            u, v = features(w)
            check(not (seen8 & u or seen64 & v), "fresh collision")
            seen8.update(u)
            seen64.update(v)
            a.update(u)
            b.update(v)
        counts[key] = {
            k: dict(token8=len(u & a), char64=len(v & b)) for k, (u, v) in refs.items()
        }
        check(all(c["token8"] == c["char64"] == 0 for c in counts[key].values()), key)
    data = dict(FRESH=fresh, DIAGNOSTIC_OLD_TEST=previous)
    save(TMP / "windows.json", data)
    save(
        RES / "overlap.json",
        dict(
            freeze=sha(FREEZE),
            old_sha256=proof["data_sha256"],
            sources=proof["sources"],
            offsets=offsets,
            skipped=skips,
            overlaps=counts,
            within_fresh=dict(token8=0, char64=0),
            sha256=sha(TMP / "windows.json"),
        ),
    )
    print("zero overlaps", skips, sha(TMP / "windows.json"))


if __name__ == "__main__":
    build()
