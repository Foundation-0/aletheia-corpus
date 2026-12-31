"""Differential CPU fixture for a packed live-key projection of the #103 ledger."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from runpy import run_path
from struct import Struct

ROW = Struct("<16s16sB3xIII")
SLOTS = 32
REF = (Path(__file__).resolve().parent.parent /
       "codex_ultra_blitz_dec29/kernels103_graph_intelligence/stage1_harness/graph_ledger.py")
PIN = "29e91c2790c52251e458a762723636bff1efeba67863f33f8854fdc7be08342d"


class Packed:
    """Oldest live record first. A zero source marks the unused suffix."""
    def __init__(self):
        self.data = bytearray(SLOTS*ROW.size)

    def rows(self):
        for s, o, r, p, start, end in ROW.iter_unpack(self.data):
            if not s[0]:
                break
            yield s.rstrip(b"\0").decode(), r, o.rstrip(b"\0").decode(), p, start, end

    def apply(self, e, span):
        op, s, r, o, p = e
        if op not in ("WRITE", "RETRACT", "ABSTAIN", "REJECT") or type(p) is not int or not 0 <= p < 2**32:
            raise ValueError("event")
        if op in ("ABSTAIN", "REJECT"):
            return op, "", None
        if r not in (0, 1, 2) or any(not (w.isascii() and w.isalpha() and len(w) <= 16) for w in (s, o)):
            return "INVALID", "", None
        if not 0 <= span[0] < span[1] < 2**32:
            raise ValueError("span")
        n, low, victim, hit, old = 0, 2**32, None, None, ""
        for i, row in enumerate(self.rows()):
            n += 1
            if row[:2] == (s, r):
                hit, old = i, row[2]
            if row[3] < low:
                low, weakest, victim = row[3], i, row[:3]
        evicted = None
        if hit is None:
            if op == "RETRACT":
                return "MISSING", "", None
            if n == SLOTS:
                if p < low:
                    return "LOW", "", None
                hit, evicted = weakest, victim
        if hit is not None:
            for j in range(hit, n-1):
                a = ROW.size*j
                self.data[a:a+ROW.size] = self.data[a+ROW.size:a+2*ROW.size]
            n -= 1
        if op == "RETRACT":
            self.data[n*ROW.size:(n+1)*ROW.size] = bytes(ROW.size)
            return "DELETED", old, None
        ROW.pack_into(self.data, ROW.size*n, s.encode(), o.encode(), r, p, *span)
        return "UPDATED" if old else "INSERTED", old, evicted

    def read(self, s, rels, expected=None):
        if not 1 <= len(rels) <= 4 or any(r not in (0, 1, 2) for r in rels):
            raise ValueError("path")
        if expected is not None and len(expected) != len(rels):
            raise ValueError("path labels")
        bad, trail = 0, []
        for i, r in enumerate(rels, 1):
            row = next((t for t in self.rows() if t[:2] == (s, r)), None)
            if row is None:
                return ("", bad or i), trail
            if expected is not None and row[:3] != expected[i-1]:
                bad = bad or i
            trail.append(row[4:])
            s = row[2]
        return (s, bad), trail


def run():
    counts, effects = Counter(), Counter()
    def check(kind, got, want):
        if got != want:
            raise RuntimeError((kind, got, want))
        counts[kind] += 1

    check("pin", sha256(REF.read_bytes()).hexdigest(), PIN)
    ref = run_path(str(REF))
    ledger, event, packed = ref["Ledger"](), ref["Event"], Packed()
    names = list("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuv")+["Z"*16]
    events = [event("WRITE", names[i], 0, names[i+1], 3) for i in range(32)]
    events += [event("WRITE", "A", 0, "B", 3), event("WRITE", "h", 0, "Q", 2),
               event("WRITE", "h", 0, "Q", 3), event("RETRACT", "A", 0, "X"),
               event("RETRACT", "A", 0, "B"), event("WRITE", "X"*17, 2, "O"),
               event("WRITE", "ä", 2, "X"), event("REJECT"), event("ABSTAIN"),
               event("WRITE", names[-1], 2, "Y", 2**32-1)]
    events += [event("RETRACT" if i % 11 == 0 else "WRITE", names[i%49], i%3,
                     names[(i+1)%49], (i*7)%17) for i in range(1000)]
    spans = {}
    for i, e in enumerate(events):
        span = (2*i, 2*i+1)
        change = ledger.apply(e)
        effects[change.effect] += 1
        check("effect", packed.apply(e, span), (change.effect, change.old, change.evicted))
        if change.evicted:
            del spans[change.evicted[:2]]
        if change.effect in ("INSERTED", "UPDATED"):
            spans[e.s, e.r] = span
        if change.effect == "DELETED":
            del spans[e.s, e.r]
        expected = tuple((*key, o, p, *spans[key]) for key, (o, p) in ledger.rows.items())
        check("state", tuple(packed.rows()), expected)
        check("bytes", len(packed.data), 1536)
        for k in range(1, 5):
            r = (0,)*k if i < 42 else tuple((i+j)%3 for j in range(k))
            start = "A" if i < 42 else e.s
            labels = [("A", 0, "B")]*k if i%2 else None
            got, trail = packed.read(start, r, labels)
            check("read", got, tuple(ledger.read(start, r, labels)))
            source = start
            witness = []
            for typ in r:
                if (source, typ) not in spans:
                    break
                witness.append(spans[source, typ])
                source = ledger.get(source, typ)
            check("spans", trail, witness)
    check("coverage", sorted(effects), ["ABSTAIN", "DELETED", "INSERTED", "INVALID", "LOW", "MISSING", "REJECT", "UPDATED"])
    print("effects", dict(sorted(effects.items())))
    print("checks", dict(sorted(counts.items())))
    print("PASS", sum(counts.values()))


if __name__ == "__main__":
    run()
