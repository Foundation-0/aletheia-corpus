import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import *
from tokenizers import Tokenizer
import pyarrow.parquet as pq


def prepare():
    TMP.mkdir(parents=True, exist_ok=True, mode=0o700)
    pin = read(PRIOR / "overlap.json")
    tok = Tokenizer.from_file(str(A / "tokenizer.json"))

    def enc(s):
        return tok.encode(s, add_special_tokens=False).ids

    train = next(
        (
            HUB
            / "datasets--Salesforce--wikitext/snapshots"
            / reference["dataset"]["revision"]
            / "wikitext-2-raw-v1"
        ).glob("train-*.parquet")
    )
    check(sha(train) == pin["prose_sha256"], "train")
    words = enc("\n\n".join(pq.read_table(train)["text"].to_pylist()))
    cache = {}
    cal = []
    for spec in pin["windows"]:
        ids = words
        if spec["kind"] == "code":
            path = Path(os.environ["CODE_TRAIN"]) / spec["file"]
            if path not in cache:
                check(sha(path) == spec["sha256"], "source")
                cache[path] = pq.read_table(path, columns=["messages"])["messages"]
            ids = enc(cache[path][spec["row"]].as_py()[spec["message"]]["content"])
        off = spec["offset"]
        cal.append(ids[off : off + 256])
    check(len(cal) == 64 and all(len(x) == 256 for x in cal), "cal")
    save(TMP / "cal.json", cal)
    print("calibration", sha(TMP / "cal.json"), flush=True)
    inv = inventory()
    check(inv["W8"] == 248 and inv["LUT4"] == 95, "inventory")
    check(sha(B / "gemma4_lut4.py") == manifest["loader_sha256"], "loader")
    size = inv["payload_start"]
    with (A / FILE).open("rb") as x, (B / FILE).open("rb") as y:
        block = x.read(size)
        raw = digest(block)
        check(block == y.read(size), "header")
    for path, expected in [
        (B, B_SHA),
        (A, manifest["model_sha256"]),
        (T, manifest["source_sha256"]),
    ]:
        actual = sha(path / FILE)
        print(actual, flush=True)
        check(expected == actual, "weights")
    save(
        RES / "inputs.json",
        dict(
            A=manifest["model_sha256"],
            B3=B_SHA,
            teacher=manifest["source_sha256"],
            revision=manifest["revision"],
            loader=manifest["loader_sha256"],
            cal=sha(TMP / "cal.json"),
            overlap_pin=sha(PRIOR / "overlap.json"),
            packed_header=raw,
            sharing=inv["sharing"],
            slots=inv["projections"],
        ),
    )


if __name__ == "__main__":
    check(not (RES / "freeze.sha256").exists(), "frozen")
    prepare()
