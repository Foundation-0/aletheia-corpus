"""One-off edits of the prose drafts. Every replacement must match exactly once."""
import collections, json, re, sys
from pathlib import Path
P = Path(sys.argv[1])
def sub(name, pairs):
    p = P / name; t = p.read_text()
    for a, b in pairs:
        if t.count(a) != 1: raise SystemExit(f"{name}: {t.count(a)} matches for {a[:60]!r}")
        t = t.replace(a, b)
    p.write_text(t)
sub("FINDINGS.md", [
 ("Doses count the size of the group times its coverage.", "Doses are group size times coverage. Cooperators gain `a` and parasites `b > a` from catalysis; `P` is the share of cooperators."),
 ("A sum over pairs of witness vectors; exact for a hub with leaves |", "A sum over pairs of witness vectors; exact for a hub with leaves if the hub is cheap enough |"),
 ("peak above `33673/200000`", "peak at least `33673/200000`"),
 ("1 among 99: above `99199/19701`", "1 among 99, `a = 1`, `b = 2`: at least `99199/19701`"),
 ("limit `1/12`: variance", "`a = 1`, `b = 2`, limit `1/12`: variance"),
 ("populations are fractions, and rates are constant and at most 1.", "populations are fractions, and epidemic rates are at most 1 per step."),
])
sub("README.md", [
 ("| Catalytic networks, cooperators and parasites | the gain between compartments equals the loss inside them |",
  "| Cooperators against parasites in separate compartments | the gain from differences between compartments equals the loss inside them |\n\nThe package also finds the largest part of a catalytic network that can sustain itself from food."),
])
sub("EPIDEMIC_ERROR_THRESHOLD_REPORT.md", [
 ("Every network has a lower bound on doses from pairs of witness vectors below `K`", "Pairs of nonnegative vectors `a`, `b` with `a[i] b[j] <= K[i][j]` give a lower bound on the doses of every plan that controls, in any network"),
 ("Both potentials fall by the number of cases removed, so they fall most at the peak", "The sum `I + (S-h)^2/(2S)` then drops by the number of cases removed, so it drops most at the peak"),
 ("for suitable `X` with `(A-a)X^2 >= a B`, where `B` bounds back mutation", "for `X` with `(A-a)X^2 >= a B` and `(A-a)X <= a`, where `B` bounds back mutation"),
])
claims = [
 ("extinction", "weighted cases shrink by a given factor per generation"), ("outbreak", "a profile grows by a given factor, and the network is not under control"),
 ("uniform", "a uniform coverage threshold is sharp"), ("targeted", "a plan controls, no plan costs less than the floor, uniform coverage costs more"),
 ("star", "the exact dose floor for a hub with leaves"), ("sis", "extinction or the endemic level, one group"),
 ("network", "extinction or not, several groups"), ("sir", "step and size of the peak, final share of susceptibles"),
 ("timing", "one isolation step beats all others"), ("master", "the best sequence is kept at a given level or lost"),
 ("length", "the longest sequence that can be kept"), ("collapse", "a small loss of fidelity costs a given factor"),
 ("raf", "the largest set that sustains itself"), ("obstruction", "no set sustains itself"),
 ("parasite", "takeover in one pool, with a bound after a number of rounds"), ("cells", "both rescue conditions for given compartments"),
 ("price", "the covariance balance for given compartments"), ("founder", "rise or fall with random founders, and a lasting floor")]
d = json.loads((P / "certificates.json").read_text())
good, bad = (collections.Counter(x["certificate"]["kind"] for x in d[k]) for k in ("genuine", "tampered"))
lines = [i for i, l in enumerate((P / "lean/BioThreshold/Checker.lean").read_text().splitlines(), 1) if l.startswith("theorem sound ")]
if len(lines) != 18 or {k for k, _ in claims} != set(good): raise SystemExit("kinds")
rows = "\n".join(f"| `{k}` | {c} | {good[k]} | {bad[k]} | line {n} |" for (k, c), n in zip(claims, lines))
sub("EPIDEMIC_ERROR_THRESHOLD_REPORT.md", [("@KINDS@", rows)])
