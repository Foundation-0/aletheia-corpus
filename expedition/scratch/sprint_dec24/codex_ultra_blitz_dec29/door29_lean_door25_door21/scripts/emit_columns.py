"""Store the five Door 25 schemes as Lean data. No target entries or proofs."""
from hashlib import sha256
import json
from pathlib import Path
from sys import argv

digest = "30a83c0805c450c73cd021c774f50593a3a8f6e6c422bf38318d027f566acf3b"
source = Path(argv[1]).read_bytes()
if sha256(source).hexdigest() != digest:
    raise ValueError("Door 25 schemes file differs from the pinned source")
schemes = json.loads(source)["schemes"]
lines = [
    "import Init",
    "",
    "/-!",
    "The columns of U,V,W and the divisors in schemes_door25.json.",
    "Input SHA-256 " + digest,
    "Regenerate with scripts/emit_columns.py path/to/schemes_door25.json.",
    "-/",
    "",
    "namespace Door25",
    "",
    "structure Term where",
    "  d : Int",
    "  u : List Int",
    "  v : List Int",
    "  w : List Int",
    "",
]
for code in ("Z21", "F20", "F21T", "O24", "O28T"):
    obj = schemes[code]
    us, vs, ws = (zip(*obj[k], strict=True) for k in "UVW")
    terms = [f"⟨{d}, {list(u)}, {list(v)}, {list(w)}⟩"
             for d, u, v, w in zip(obj["d"], us, vs, ws, strict=True)]
    lines += [f"def {code} : List Term :=", "  [" + ",\n   ".join(terms) + "]", ""]
from generated import section
section('Door29.Products','Columns',"\n".join([*lines, "end Door25", ""]))
