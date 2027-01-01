#!/usr/bin/env python3
"""Whitespace-normalized diff of current vs deleted Dec-30 version.
Prints PASS/FAIL checks; exits nonzero on failure."""
import re, sys, hashlib

BASE = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_jan01_lpi513_cllc_rgbv/raw_t0/"
CUR = BASE + "pdf_text/Rational CLLC for GL_n preprint.txt"
DEL = BASE + "pdf_text/historical/Rational_CLC_GL_n_deleted_version.txt"
OUT = BASE + "child_work/audit_sub/normalized_diff.txt"

def norm(line):
    # collapse all whitespace runs to single space, strip
    return re.sub(r"\s+", " ", line).strip()

cur = open(CUR, encoding="utf-8", errors="replace").read().splitlines()
dl = open(DEL, encoding="utf-8", errors="replace").read().splitlines()

print(f"current lines: {len(cur)}  deleted lines: {len(dl)}")

# Sequence-match on normalized lines
import difflib
cn = [norm(l) for l in cur]
dn = [norm(l) for l in dl]
sm = difflib.SequenceMatcher(None, dn, cn, autojunk=False)
ops = sm.get_opcodes()

substantive = []  # (tag, del_range, cur_range, del_lines, cur_lines)
for tag, i1, i2, j1, j2 in ops:
    if tag == "equal":
        continue
    dlines = [l for l in dl[i1:i2] if norm(l)]
    clines = [l for l in cur[j1:j2] if norm(l)]
    # ignore pure blank-line / formfeed / page-number changes
    def is_noise(lines):
        for l in lines:
            n = norm(l).replace("\x0c", "").strip()
            if n == "":
                continue
            if re.fullmatch(r"\d{1,3}", n):  # page numbers
                continue
            return False
        return True
    if is_noise(dlines) and is_noise(clines):
        continue
    substantive.append((tag, i1+1, i2, j1+1, j2, dlines, clines))

with open(OUT, "w", encoding="utf-8") as f:
    f.write(f"current lines: {len(cur)}  deleted lines: {len(dl)}\n")
    f.write(f"substantive diff hunks (whitespace-normalized, page-number/blank noise removed): {len(substantive)}\n\n")
    for tag, a1, a2, b1, b2, dlines, clines in substantive:
        f.write(f"=== hunk {tag} deleted[{a1}-{a2}] current[{b1}-{b2}] ===\n")
        for l in dlines:
            f.write(f"- {l}\n")
        for l in clines:
            f.write(f"+ {l}\n")
        f.write("\n")

print(f"substantive hunks: {len(substantive)}")
total_d = sum(len(h[5]) for h in substantive)
total_c = sum(len(h[6]) for h in substantive)
print(f"substantive deleted-side lines: {total_d}, current-side lines: {total_c}")

# Check 1: author change present
joined_del = "\n".join(dl[:60])
joined_cur = "\n".join(cur[:60])
ok1 = ("Sungwoo Cho" in joined_del) and ("Sungwoo Cho" not in "\n".join(cur))
print(("PASS" if ok1 else "FAIL") + ": Sungwoo Cho in deleted author list, absent everywhere in current version")

# Check 2: count occurrences of Cho anywhere in current
cho_count = sum(1 for l in cur if re.search(r"Sungwoo|Cho\b|suc035", l))
print(f"occurrences of Sungwoo/Cho/suc035 in current version: {cho_count}")
ok2 = (cho_count == 0)
print(("PASS" if ok2 else "FAIL") + ": zero Cho references remain in current version")

# Check 3: abstract change
hunk_tags = [h[0] for h in substantive]
print("hunk tags:", {t: hunk_tags.count(t) for t in set(hunk_tags)})

sys.exit(0 if (ok1 and ok2) else 1)
