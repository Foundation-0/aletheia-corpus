#!/usr/bin/env python3
"""Dev-tool (NOT a deliverable): regenerate the EXPECTED_CHECKS literal in
verify_hg_frontier.py from the live registry."""
import re
import sys

VF = "verify_hg_frontier.py"
sys.path.insert(0, ".")
import verify_hg_frontier as V

lines = ["EXPECTED_CHECKS = ("]
for g, l, fn in V.REGISTRY:
    lines.append("    (%r, %r)," % (g, l))
lines.append(")")
lit = "\n".join(lines)

s = open(VF).read()
start = s.index("EXPECTED_CHECKS = (")
end = s.index("\n)", start) + 2
s = s[:start] + lit + s[end:]
open(VF, "w").write(s)
print("EXPECTED_CHECKS regenerated: %d entries" % len(V.REGISTRY))
