"""Run the snapshot's mutation suite (unmodified text, cwd=snapshot) and tally WHICH check kills each mutant."""
import sys, collections
src = open("audit_mutations.py", encoding="utf-8").read()
a = "    except ValueError:\n        counts[group]"
if src.count(a) != 1: raise SystemExit("anchor")
src = src.replace(a, "    except ValueError as ex:\n        REASONS[group, str(ex)] += 1\n        counts[group]")
R = collections.Counter()
exec(compile(src, "audit_mutations.py", "exec"), {"__name__": "x", "REASONS": R})
print("=== kill reasons")
tot = collections.Counter()
for (g, r), n in sorted(R.items()): print("%-28s %-45s %d" % (g, r, n)); tot[r] += n
print("=== by reason")
for r, n in tot.most_common(): print("%4d %s" % (n, r))
