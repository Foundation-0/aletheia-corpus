"""zero the multipliers of identically-vanishing R1LINE rows (no effect on any
value: their mu-coefficient and their feature are both identically 0)"""
import json, os, sys
from math import comb
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
for sub in ("certificates", "certificates/small"):
    d = os.path.join(ROOT, sub)
    for fn in sorted(os.listdir(d)):
        if not fn.endswith(".json"):
            continue
        p = os.path.join(d, fn)
        data = json.load(open(p))
        ch = False
        for c in data["certificates"]:
            if c and c.get("model") in ("R1LINE",):
                t, b = c["t"], c["b"]
                N = {4: 4 * comb(t, 2), 5: 2 * t * b, 6: comb(b, 2)}
                for r in (4, 5, 6):
                    if N[r] == 0 and c["Y"][r] != "0":
                        c["Y"][r] = "0"; ch = True
            if c and c.get("model") == "R1DEL":
                t, b = c["t"], c["b"]
                N = {4: 4 * comb(t, 2), 5: 2 * t * b, 6: comb(b, 2)}
                for r in (4, 5, 6):
                    if N[r] == 0 and c["YE"][r] != "0":
                        c["YE"][r] = "0"; ch = True
        if ch:
            json.dump(data, open(p, "w"), indent=1, sort_keys=True)
            print("canonicalized", sub, fn)
