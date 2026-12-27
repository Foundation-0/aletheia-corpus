#!/usr/bin/env python3
"""Build RECONSTRUCTION.md from LAVER_SECOND_ORDER_RECONSTRUCTION.md.

Word-level edits (2): drop the internal PROMPT.md reference, drop the SOP-27 tag.
All other changes are blank-line paragraph splits at sentence boundaries so the
apros gate paragraph limit (420 chars) is met. Every word is preserved; the
script verifies this by rejoining split chunks and diffing against the original.
"""
import sys

SRC = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_laver_second_order/LAVER_SECOND_ORDER_RECONSTRUCTION.md"
DST = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/laver_math0_pr/math0/studies/laver-second-order-arithmetic/RECONSTRUCTION.md"

with open(SRC, encoding="utf-8") as f:
    original = f.read()
lines = original.split("\n")


def fail(msg):
    sys.stderr.write("FAIL: " + msg + "\n")
    sys.exit(1)


def find_one(prefix):
    idx = [i for i, l in enumerate(lines) if l.startswith(prefix)]
    if len(idx) != 1:
        fail("prefix %r matched %d lines" % (prefix, len(idx)))
    return idx[0]


# --- word edit 1: Status line, drop internal PROMPT.md reference
i = find_one("**Status.**")
if " as quoted in `PROMPT.md`" not in lines[i]:
    fail("status line does not contain expected PROMPT.md reference")
lines[i] = lines[i].replace(" as quoted in `PROMPT.md`", "")

# --- word edit 2: section 9 heading, drop SOP-27 tag
i = find_one("## 9. Recursive")
if " (SOP-27)" not in lines[i]:
    fail("section 9 heading does not contain expected SOP-27 tag")
lines[i] = lines[i].replace(" (SOP-27)", "")

# --- split specifications: prefix -> (break-after substrings, indent of continuation)
SPLITS = {
    "*Proof.* Induct on the number": (["on A_{4n}.", "on A_{2n+1}."], ""),
    "*Proof.* (a) Closure": (["false in B_fin."], ""),
    "1. **Imported theorem": (["did not finish."], "   "),
    "* **Why is there arithmetic": (["already defines."], "  "),
}

# --- blank-line-before prefixes
BLANK_BEFORE = [
    "Theorem D is cited",
    "Lemma 4 also follows",
    "If c = 2^v",
    "2. **Dependence",
    "3. **Finite tables",
    "4. **Free algebra",
    "2. **Period stalls",
    "3. **Top cut",
    "4. **Truncated maxima",
    "5. **c = 0",
    "6. **p versus",
    "7. **A tempting",
    "8. **Overlapping",
    "9. **A_1",
    "10. **Separation",
    "* **Why can the operation",
    "* **Why the limit",
]

out = []
split_log = []  # (original line, [chunks]) for verification
for ln in lines:
    handled = False
    for prefix, (breaks, indent) in SPLITS.items():
        if ln.startswith(prefix):
            chunks = []
            rest = ln
            for b in breaks:
                pos = rest.find(b)
                if pos < 0:
                    fail("break substring %r not found in line %r" % (b, ln[:60]))
                end = pos + len(b)
                chunks.append(rest[:end])
                rest = rest[end:]
                if rest.startswith(" "):
                    rest = rest[1:]
            if rest:
                chunks.append(rest)
            # blank line before the first chunk when the split line starts a new block
            if prefix in ("*Proof.* (a) Closure", "* **Why is there arithmetic"):
                out.append("")
            for k, c in enumerate(chunks):
                if k > 0:
                    out.append("")
                    c = indent + c
                out.append(c)
            split_log.append((ln, chunks))
            handled = True
            break
    if handled:
        continue
    if any(ln.startswith(p) for p in BLANK_BEFORE):
        out.append("")
    out.append(ln)

new_text = "\n".join(out)

# --- verification: token streams must be identical (only whitespace changed)
edited_original = "\n".join(lines)
if edited_original.split() != new_text.split():
    a = edited_original.split()
    b = new_text.split()
    for k in range(min(len(a), len(b))):
        if a[k] != b[k]:
            fail("token %d differs: %r vs %r" % (k, a[k], b[k]))
    fail("token count differs: %d vs %d" % (len(a), len(b)))

with open(DST, "w", encoding="utf-8") as f:
    f.write(new_text)

print("wrote %s (%d lines, was %d)" % (DST, len(new_text.split("\n")), len(lines)))
print("split lines: %d" % len(split_log))
