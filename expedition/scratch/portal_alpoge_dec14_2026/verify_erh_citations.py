"""Offline ERH source check. Run with Python -I. No Lean invocation."""
import hashlib
import re
import sys
from pathlib import Path

ROOT = Path("/var/tmp/alpoge_erh_strike")
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT / "scripts"))
from edition import Library

lib = Library()
guide = (ROOT / "Guides/ERH.md").read_text(encoding="utf-8")
module = r"(?:P\.M[0-9]{5}|Statements\.ExtendedRiemannHypothesis(?:ProvedB)?)"
ref = re.compile(rf"({module})(?:[ :])([0-9]+)(?:[–-]([0-9]+))?")
code = re.compile(r"[vw][0-9]{6}")
files, refs, anchors = {}, [], {}
pin = hashlib.sha256()


def check(ok, msg):
    if not ok:
        raise SystemExit(f"Mismatch: {msg}")


def lines(name):
    if name not in files:
        if name.endswith(".lean"):
            raw = (ROOT / name).read_bytes()
        else:
            key = ("project-zeros", name)
            raw = lib.recover(lib.lookup(*key))
            check(hashlib.sha256(raw).hexdigest() == lib.hashes[key], key)
        files[name] = raw.decode("utf-8").splitlines()
    return files[name]


def cite(name, first, last):
    lo, hi = int(first), int(last or first)
    src = lines(name)
    label = f"{name}:{lo}-{hi}"
    check(1 <= lo <= hi <= len(src), label)
    check(src[lo - 1].strip() and src[hi - 1].strip(), label)
    excerpt = "\n".join(src[lo - 1:hi])
    refs.append((name, lo, hi))
    pin.update(f"{label}\n{excerpt}\n".encode())
    return excerpt


for item in ref.finditer(guide):
    cite(*item.groups())
for item in re.finditer(r"\(\.\./(EntryPoints/[\w./-]+\.lean)#L(\d+)-L(\d+)\)", guide):
    cite(*item.groups())
example = re.search(r"--read \. project-zeros (P\.M\d+) .*?'(\d+),(\d+)p'", guide)
check(example, "inventory example")
cite(*example.groups())
check(len(re.findall(module, guide)) == len(refs) - 1, "unparsed source reference")

# Bind each dictionary name to its exact header. Check every character of the
# longer signatures, including local names that have no global declaration.
row = r"^\| `([vw]\d{6})` \| `([^`]+)` \| ([^|]+) \|"
for symbol, label, cell in re.findall(row, guide, re.M):
    match = ref.fullmatch(label)
    check(match, label)
    name, first, last = match.groups()
    start = int(first)
    raw = "\n".join(lines(name)[start - 1:int(last or first)])
    check(code.search(raw)[0] == symbol, label)
    if last:
        heading = f"#### {symbol}\n\n`{label}`\n\n```lean\n"
        check(cell == f"[Full signature](#{symbol})", label)
        check(heading + raw.removesuffix(" := by") + "\n```" in guide, label)
    else:
        check(cell == "`" + raw.strip().split(" :=")[0].removesuffix(" where") + "`", label)
    anchors[symbol] = (name, start)

# Exact lines for pre-existing prose, qualified references and local binders.
extra = """Statements.ExtendedRiemannHypothesisProvedB 8 w118672 w920300 w740790
Statements.ExtendedRiemannHypothesisProvedB 10 w765667 w591126 w012975
80051 12 w551064 v648205 v879065 w797686 w883580 w578280
33739 11 w930170
33739 66 w012975
79029 55 w230043
87040 16 w697485
33739 27 w989352
33739 37 w180505
33739 54 w271190
44861 54 w961512
45357 27 w270045
56506 55 w250920
44861 16 w009331
26845 13 w257672
26845 18 w442776
18924 23 w924064
13249 24 w528948
29208 34 w536640
98999 12 w979540
14558 22 w879939
48539 37 w272371"""
for record in extra.splitlines():
    name, num, *ids = record.split()
    name = "P.M" + name if name.isdigit() else name
    for symbol in ids:
        check(symbol in code.findall(lines(name)[int(num)-1]), record)
        anchors[symbol] = (name, int(num))
for symbol, (name, line) in anchors.items():
    check(any(m == name and lo <= line <= hi for m, lo, hi in refs), symbol)
prose = guide.partition("## Source dictionary")[0]
check(not (set(code.findall(prose)) - anchors.keys()), "unmapped prose identifier")
check("P : w022612 w c c' w879939 cH m q₀" in lines("P.M56340")[20], "record")
ids = code.findall(guide)
# A reviewed digest locks even unnamed proof spans against in-range shifts.
# Include the order and grouping of all identifiers and citations in the text.
for line in guide.splitlines():
    parts = list(re.finditer(ref.pattern + "|" + code.pattern, line))
    if parts:
        pin.update((" ".join(x[0] for x in parts) + "\n").encode())
digest = pin.hexdigest()
check(digest == "a09c9f4868faaa526f2370a44190c91e15c6f2525b4a82e97ec924f3166daf3f", f"citation or identifier drift {digest}")
print(f"files={len(files)} identifiers={len(set(ids))} occurrences={len(ids)} "
      f"citations={len(refs)} unique_ranges={len(set(refs))} mismatches=0 sha256={digest}")
