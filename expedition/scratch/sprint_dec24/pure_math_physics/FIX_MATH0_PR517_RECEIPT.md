# FIX MATH0 PR517 RECEIPT

Follow-up PR: https://github.com/Foundation-0/math0/pull/537 (OPEN)
Commit: bfcbb547fcc7abadc0893590df7244c092683754
Branch: fix/fh3644-checker-witness-bindings (base: main)
Original PR #517: MERGED

## Three mislabeled-witness regressions now rejected by BOTH checkers

1. extras.seven = ["0123", "01234567", [0,1,2,4,8]] (8-vertex host, 4 disjoint edges, 5 masks, 5/16) rejected; label requires C5+K2 host on 7 vertices, 6 edges, 17 masks, 17/64.
2. panels.C4 = panels.C5 (5-edge cycle, group order 10, p^5) rejected; C4 template requires 4-edge cycle, group order 8, p^4.
3. long.AAA <-> long.EEEEE value swap rejected; each long label now bound to its component multiset via LONG_TEMPLATES (A=P3, B=P4, C=K1,3, D=P5, E=K2, F=K1,4, G=T-shape, T=triangle).

## Verification (all under PYTHONDONTWRITEBYTECODE=1)

- 3-mode replay (-I -B, -I -O -B, -I -B -W error): 9/9 pass, byte-identical stdout, empty stderr.
- Mutation: 188/188 killed by each checker, 0 survivors, 0 crashes (was 185, +3 regressions).
- sha256sum -c SHA256SUMS.txt: 12/12 OK.
- PYCACHE=0 (no __pycache__ or .pyc).
- apros gate --dupes --strict: 0/0 on README.md, live PR title, live PR body.
- Git author/committer: shahid arifuddin <shahid@askaconsult.com>, zero Co-Authored-By trailers.
- Zero internal IDs, zero /home/ paths, zero em/en dashes, zero @-mentions in added lines and PR text.