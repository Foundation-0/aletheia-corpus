"""Make the self-contained CPU replay tokenizer from a local offline tokenizer."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from evidence55 import *

if __name__ == "__main__":
    seals()
    check(
        digest(cache("instruct") / "tokenizer.json")
        == obj("MODELS.json")["models"]["instruct"]["files"]["tokenizer.json"],
        "tokenizer",
    )
    subset = tokenizer_subset()
    Path("inputs/bpe.gz").write_bytes(
        gzip.compress(json.dumps(subset, separators=(",", ":")).encode(), mtime=0)
    )
    print("BPE ranks", len(subset["ranks"]), "tokens", len(subset["vocab"]))
