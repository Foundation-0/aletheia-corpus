import collections, re, sys
from pathlib import Path
src, dst = Path(sys.argv[1]), Path(sys.argv[2])
old = src.read_text(encoding="utf-8")
t = old
# 1. Formatting only: a rule's title and its one-paragraph body share a line.
t = re.sub(r"(?m)^(\d+\. \*\*.+\*\*(?: Keep `@coordinator` thin:)?)\n +(?!- )(?=\S)", r"\1 ", t)
# 2. Formatting only: bold stays on titles, models, bans and never/zero rules; it goes from other words, which stay.
KEEP = re.compile(r"^(?:0 |never|NEVER$|BAN|STOP$|two pairwise|Push & open|All 9|Option|`<=25`|`(?:gemini|gpt|fusion|qwen|thinking|mistral|subq|muse|claude))|:$|^free unlimited")
t = re.sub(r"\*\*(.+?)\*\*", lambda m: m[0] if KEEP.search(m[1]) else m[1], t)
t = t.replace(" — ", " - ").replace("–", "-")
# 3. Wording: each pair says the same thing in fewer bytes.
PAIRS = [l.split(" => ") for l in Path(sys.argv[3]).read_text(encoding="utf-8").splitlines() if " => " in l]
for a, b in PAIRS:
    if t.count(a) != 1: raise SystemExit(f"{t.count(a)} matches: {a}")
    t = t.replace(a, b)
t = t.replace(", & ", " & ").replace("(vs. ", "(vs ")  # punctuation only
norm = lambda s: s.replace("—", "-").replace("–", "-")
spans = lambda s: collections.Counter(re.findall(r"`[^`\n]+`", norm(s)))
nums = lambda s: collections.Counter(re.findall(r"\d[\d.,]*", norm(s)))
tags = lambda s: collections.Counter(re.findall(r"\b(?:SOP|CS|K|LPI|U|T|R|N|B|V|S|EXP)-?\d+\w*|Laws? ?\d\w*|H4", s))
neg = lambda s: collections.Counter(w.lower() for w in re.findall(r"\b(?:never|not|no|only|ban|omit|skip|strictly|mandatory|must|refuses|permanent|halt|kill|stop|all|any|every|keep|enforce|require|verify)\b", s, re.I))
for name, f in (("code spans", spans), ("numbers", nums), ("tags", tags), ("constraint words", neg)):
    a, b = f(old), f(t)
    print(f"{name}: {len(a)} distinct; vanished={sorted(set(a)-set(b))}; new={sorted(set(b)-set(a))}; fewer={dict(a-b)}; more={dict(b-a)}")
rules = lambda s: re.findall(r"(?m)^(\d+)\. \*\*", s)
print("rules", len(rules(old)), rules(old) == rules(t), "bytes", len(old.encode()), "->", len(t.encode()))
dst.write_text(t, encoding="utf-8", newline="\n")
