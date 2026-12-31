#!/usr/bin/env python3
"""diff_spotcheck.py — flash-graph-verify targeted spot-checks of the FROZEN
graph_det_layer.py (sha256 0eeff78e…db10d) against the independent oracle
findings. Differential driver: imports the frozen module (expected lint
finding: local import), shares no logic with it.

Checks:
  T1 root cause of the 434 local-vs-component return differences
  T2 CX-4 against the frozen decode() (silent miscorrection demo + loud path)
  T3 FLAG-1 guarded drop semantics on frozen code
  T4 couple() gate=0 short-circuit with booby-trapped delta
  T5 sentinel encoding divergence (None vs "null")
  T6 scrambled-edge null spot check (topology break kills walk)
"""
import sys

sys.path.insert(0, ".")
import graph_det_layer as G  # frozen target under test

P = 65521
fails = []


def check(cond, msg):
    print(("PASS " if cond else "FAIL ") + msg)
    if not cond:
        fails.append(msg)


class Boom:
    def __iter__(self):
        raise SystemExit("BOOM delta evaluated")

    def __eq__(self, other):
        raise SystemExit("BOOM delta compared")

    def __add__(self, other):
        raise SystemExit("BOOM delta added")


# T1: consistent chord inserted into an ALREADY-BAD component.
a = G.Graph(3, 1)
a.link(0, 1, 1)
a.link(1, 0, 2)                      # bad chord -> component bad
r_frozen = a.link(0, 1, 1)           # consistent chord, bad component
print("T1 frozen link(consistent chord into bad comp) ->", r_frozen)
check(r_frozen is False, "T1 frozen returns component-level False")
# independent oracle (chord-local in same-component branch) returns True:
import verify_graph_det_independent as H  # runs oracle main() on import
b = H.Graph(3, 1)
b.link(0, 1, 1)
b.link(1, 0, 2)
r_oracle = b.link(0, 1, 1)
print("T1 oracle link(same input) ->", r_oracle)
check(r_oracle is True, "T1 oracle returns chord-local True (root cause of 434)")
# state-level agreement on the same input:
check(a.diff(0, 1) == "conflict" and b.diff(0, 1) == "conflict",
      "T1 state (diff) agrees: conflict both")

# T2: CX-4 input against frozen decode.
# q(i) = (i-3)(i-4) = i^2 - 7i + 12 mod P  -> intercept d_q = 12
# p = 0 polynomial -> d_p = 0. r = [q(1), q(2), 0, 0, 0] = [6, 2, 0, 0, 0].
r = [6, 2, 0, 0, 0]
try:
    d = G.decode(r)
    print("T2 frozen decode([6,2,0,0,0]) ->", d)
    check(d == 12, "T2 CX-4 CONFIRMED on frozen code: decode maps r to q "
          "(d=12), truth p=0 (d=0) would be SILENTLY miscorrected")
except ValueError as e:
    check(False, "T2 frozen decode raised loudly: %s (CX-4 not reproduced)" % e)
# loud path exists for beyond-radius inputs not near another codeword:
loud = 0
miscorrect = 0
for y1 in (1, 5, 100, 999, 12345):
    for y2 in (2, 7, 200, 888, 54321):
        try:
            G.decode([y1, y2, 0, 0, 0])
            miscorrect += 1
        except ValueError:
            loud += 1
print("T2 2-error probe grid: loud=%d miscorrect=%d (of 25)" % (loud, miscorrect))
check(loud + miscorrect == 25, "T2 probe grid complete")
check(loud == 25, "T2 generic 2-error probes all raise LOUDLY (25/25) — "
      "loud path works off-codeword; but CX-4 constructed input above "
      "miscorrects silently, so universal loud abstention on 2 errors "
      "remains impossible at d_min=3")

# T3: FLAG-1 guarded drop on frozen code.
g = G.Graph(256, 2)
g.put(0, 0, 100)
g.put(0, 0, 200)
check(g.drop(0, 0, expected=100) is False and g.walk(0, [0]) == 200,
      "T3 guarded drop no-ops on stale expected value (FLAG 1 addressed)")
check(g.drop(0, 0, expected=200) is True and g.walk(0, [0]) is None,
      "T3 guarded drop deletes on matching expected value")
check(g.drop(0, 0) is False, "T3 unguarded drop on empty key -> False")

# T4: couple gate=0 short-circuit with booby-trapped delta.
out = G.couple((1, 2, 3), Boom(), 0)
check(out == (1, 2, 3), "T4 couple gate=0 returns base, delta never evaluated")
out2 = G.couple((1, 2), (10, 20), 1)
check(out2 == (11, 22), "T4 couple gate=1 exact add")
from fractions import Fraction
out3 = G.couple((1, 2), (10, 20), Fraction(1, 2))
check(out3 == (6, 12), "T4 couple Fraction gate exact rational")

# T5: sentinel encoding divergence.
g2 = G.Graph(4, 1)
check(g2.diff(0, 1) is None, "T5 frozen disconnected sentinel is None "
      "(oracle pins the string 'null' — cosmetic divergence, mapped in "
      "compare driver)")

# T6: scrambled-edge null spot check (deterministic LCG Fisher-Yates on dsts).
g3 = G.Graph(8, 2)
edges = [(0, 0, 1), (1, 0, 2), (2, 0, 3), (3, 0, 4),
         (4, 1, 5), (5, 1, 6), (6, 1, 7)]
for (u, rel, v) in edges:
    g3.put(u, rel, v)
strict_ok = (g3.walk(0, [0, 0, 0, 0]) == 4 and g3.walk(0, [0, 0, 0, 0, 1, 1, 1]) == 7)
check(strict_ok, "T6 strict topology walks resolve (128/128 claim spot check)")
MASK64 = (1 << 64) - 1
state = 0x5C12AB1E
dsts = [e[2] for e in edges]
for i in range(len(dsts) - 1, 0, -1):
    state = (state * 6364136223846793005 + 1442695040888963407) & MASK64
    j = state % (i + 1)
    dsts[i], dsts[j] = dsts[j], dsts[i]
g4 = G.Graph(8, 2)
for (u, rel, _), v in zip(edges, dsts):
    g4.put(u, rel, v)
scrambled_ok = (g4.walk(0, [0, 0, 0, 0]) == 4
                and g4.walk(0, [0, 0, 0, 0, 1, 1, 1]) == 7)
check(not scrambled_ok, "T6 scrambled-edge null breaks walks (0/128 claim "
      "spot check) — no lexical leakage path in frozen layer")

print("SPOTCHECK_DONE fails=%d" % len(fails))
if fails:
    raise SystemExit(1)
