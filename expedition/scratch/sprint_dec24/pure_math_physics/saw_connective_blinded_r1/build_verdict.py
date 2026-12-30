"""Assemble BLINDED_AUDIT_VERDICT.md from the written audit and the captured logs."""
import hashlib
import os

W = os.path.dirname(os.path.abspath(__file__)) + "/"


def rd(p):
    with open(W + p, encoding="utf-8") as f:
        return f.read().rstrip("\n")


def sha(p):
    with open(W + p, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


text = rd("verdict_body.md")
for tag, val in {
    "@@IND_OUT@@": rd("logs/ind_1.out"),
    "@@ADV_OUT@@": rd("logs/adversarial.out").split("\n\nreal")[0],
    "@@SURV_OUT@@": rd("logs/survivors.out"),
    "@@Z3K16@@": rd("logs/competitor_z3k16.txt"),
    "@@TRI16@@": rd("logs/competitor_tri16.txt"),
    "@@SHA_IND@@": sha("logs/ind_1.out"),
    "@@SHA_SRC@@": sha("independent_saw_recheck.py"),
    "@@SHA_CAND@@": sha("logs/cand_1.out"),
    "@@SHA_MUT@@": sha("logs/mut_1.out"),
}.items():
    if tag not in text:
        raise SystemExit("missing tag " + tag)
    text = text.replace(tag, val)
for stem, n in (("ind", 3), ("cand", 3), ("mut", 3)):
    if len({sha("logs/%s_%d.out" % (stem, i)) for i in range(1, n+1)}) != 1:
        raise SystemExit("parity broken " + stem)
    if any(os.path.getsize(W + "logs/%s_%d.err" % (stem, i)) for i in range(1, n+1)):
        raise SystemExit("stderr not empty " + stem)
with open(W + "BLINDED_AUDIT_VERDICT.md", "w", encoding="utf-8") as f:
    f.write(text + "\n")
print("written", len(text))
