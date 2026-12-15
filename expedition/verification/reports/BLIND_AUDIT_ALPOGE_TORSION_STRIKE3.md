# Blinded referee audit: TorsionConjecture trace-projection multiplier chain

Verdict: PASS

## Scope
Source review only. No Lean build was run or claimed. The staged change touches only
`Guides/TorsionConjecture.md` (+106/-1) on branch `feat/translate-torsion-trace-multiplier`.

## Claim and overlap
- Claim issue already open by the repo author account: #162
  (project-01, P.M98369 31-65, P.M35410 98-123).
- Open issue/PR scan: no other open item covers `Guides/TorsionConjecture.md` lines 64-72.
  No OVERLAP_BLOCKED condition.
- `origin/main` still at 299d4d5f8; no rebase required.

## Independent verification
- Citation script (no bare asserts; failures collected and reported via exit code):
  145 citation occurrences, 109 distinct ranges, 2 plain line refs, 45 dictionary rows,
  61 identifiers, 10 modules, 0 mismatches. Identical output under three isolated runs:
  `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (all exit 0).
- Archive spot-check (project-01, SHA-256 checked against the source inventory):
  - P.M98369 31-65: `v233583` transport argument; N fixed before x (line 35);
    `x * T = n * (T * x1)` (44-47); trace cyclicity via `Matrix.trace_mul_comm` (61-65). Matches the guide.
  - P.M35410 53-55: `w323364` identifies Hom at bottom with the j-only Hom;
    64-65: `v537254` gives N <= W_18; 98: `w505831`; 118-123: assembly ending in
    `w323364 ... ▸ b`. Matches.
  - P.M84879 47-49: `v844889` concludes at W_61(R,d); 59-61: exponent count. Matches.
  - P.M29306 63-67: `w614715`, `w190465`, `w707996`; 109-112: `w926195`, `w433116`
    with `w505831 w926195` as first field. Matches.
  - P.M74371 61-62, 66-70, 107-115: `Proj`, `v359527`, `w614323`, `v296077` with `tor` last. Matches.
- Style: archive line references sit beside every step; dictionary column header reads
  "Lean excerpt or abbreviated form"; traced statements are distinguished from cited inputs;
  scope note "This is a source review only. No Lean build is claimed." is present;
  no em-dash rhetoric, host paths, internal IDs, or model/vendor names in the added lines.

## Repo hygiene
- `scripts/check.py` exits 0.
- Only `Guides/TorsionConjecture.md` committed; verification script moved out of the repo tree.

## Shipping
- Commit f4d4b04678229e7ef6078335a79e0e2b740d91e4 pushed to the fork branch.
- PR: https://github.com/1337isnot1337/alpoge-lean-deobfuscated/pull/176 (Closes #162).
