"""Read held-out sources only under a verified decision."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from lock import *
from tokenizers import Tokenizer
import pyarrow.parquet as pq


def grams(x, n):
    return {x[i : i + n] for i in range(len(x) - n + 1)}


def build():
    sel = verify()
    inputs = read(RES / "inputs.json")
    check(sha(PRIOR / "overlap.json") == inputs["overlap_pin"], "training pins")
    check(sha(TMP / "cal.json") == inputs["cal"], "training")
    tok = Tokenizer.from_file(str(A / "tokenizer.json"))

    def enc(s):
        return tok.encode(s, add_special_tokens=False).ids

    def dec(x):
        return tok.decode(x, skip_special_tokens=False)

    def wiki(split):
        return next(
            (
                HUB
                / "datasets--Salesforce--wikitext/snapshots"
                / reference["dataset"]["revision"]
                / "wikitext-2-raw-v1"
            ).glob(split + "-*.parquet")
        )

    paths = {
        "wiki": wiki("test"),
        "math": HUB
        / "datasets--openai--gsm8k/snapshots/740312add88f781978c0658806c59bc2815b9866/main/test-00000-of-00001.parquet",
        "arc": HUB
        / "datasets--allenai--ai2_arc/snapshots/210d026faf9955653af8916fad021475a3f00453/ARC-Challenge/test-00000-of-00001.parquet",
    }
    tests = {}
    ev = {}
    prompts = {}
    sources = {}
    for k, p in paths.items():
        rows = pq.read_table(p).to_pylist()
        if k == "wiki":
            lines = [r["text"] for r in rows]
        elif k == "arc":
            lines = [
                r["question"] + "\n" + "\n".join(r["choices"]["text"]) for r in rows
            ]
        else:
            lines = [r["question"] + "\n" + r["answer"] for r in rows]
        text = "\n\n".join(lines)
        ids = enc(text)
        if k == "wiki":
            check(
                digest(json.dumps(ids).encode())
                == reference["dataset"]["ids_json_sha256"],
                "benchmark tokens",
            )
            ev["long"] = [ids[i : i + 512] for i in range(0, 16384, 512)]
        else:
            prompts[k] = [
                [2] + enc(s)
                for s in (
                    lines[:8] if k == "arc" else [r["question"] for r in rows[:8]]
                )
            ]
        start = 16384 if k == "wiki" else len(ids) // 4
        ev[k] = [ids[i : i + 256] for i in range(start, start + 2048, 256)]
        a, b = grams(tuple(ids), 8), grams(text, 64)
        for seq in (
            ev[k] + prompts.get(k, []) + (ev.get("long", []) if k == "wiki" else [])
        ):
            a.update(grams(tuple([2] + seq), 8))
            b.update(grams(dec(seq), 64))
        tests[k] = (a, b)
        sources[k] = dict(
            file_sha256=sha(p),
            tokens=len(ids),
            offset=start,
            ids_sha256=digest(json.dumps(ids).encode()),
        )
    windows = read(TMP / "cal.json")
    flat = sum(windows, [])
    a, b = grams(tuple(flat), 8), grams(dec(flat), 64)
    for w in windows:
        a.update(grams(tuple([2] + w), 8))
        b.update(grams(dec(w), 64))
    for k, (u, v) in tests.items():
        sources[k].update(common_8grams=len(a & u), common_64chars=len(b & v))
        check(not (a & u or b & v), k)
    pin = read(PRIOR / "overlap.json")
    data = dict(cal=windows, eval=ev, prompts=prompts)
    save(TMP / "data.json", data)
    check(
        sha(TMP / "data.json") == pin["data_sha256"] and sources == pin["tests"],
        "corpus parity",
    )
    save(
        RES / "overlap.json",
        dict(freeze=sha(FREEZE), data_sha256=sha(TMP / "data.json"), sources=sources),
    )
    print("corpus verified", sha(FREEZE))


if __name__ == "__main__":
    build()
