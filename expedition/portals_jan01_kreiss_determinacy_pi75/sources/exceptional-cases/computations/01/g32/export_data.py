"""Follow extract.g with this script. GAP3 wraps long lines with backslashes."""
import json
from pathlib import Path


def gap_list(filename):
    return json.loads(Path(filename).read_text().replace("\\\n", ""))


V, words, sizes, T, params = gap_list("g32.raw")
# GAP3 displays the empty word as the empty string.
assert words[0] in ("", [])
words[0] = []
data = dict(V=V, words=words, sizes=sizes, T=T, params=params)
Path("g32.json").write_text(json.dumps(data, separators=(",", ":")))
tests = [dict(h=w, v=v, parts=sorted(parts))
         for w, v, parts, _, _ in gap_list("../higher/G32.out")]
Path("g32-test.json").write_text(json.dumps(tests))
