# Audit Flash Verdict - Discrete Hodge / Spectral-Expander Study
Blinded independent 7-gate audit. CPU-only. Deliverable read-only; all builds/checks ran in
a throwaway copy. No model/vendor/CLI/agent names. Date: 2026-12-28.

## 7-gate table
| Gate | Check | Result |
| --- | --- | --- |
| 1 | Manifest + hygiene | PASS |
| 2 | Clean Lean 4.37.1 Init-only build --wfail | PASS |
| 3 | leanchecker --fresh + independent #print axioms | PASS |
| 4 | 3-mode Python verifier + mutations + zero-shared-code spot checks | PASS |
| 5 | Static security / CodeQL hygiene | PASS |
| 6 | Prose gate --dupes --strict (README, FINDINGS) | PASS |
| 7 | SOP-27 recursive Why-Peel (T1-T4 sieve) | PASS |

## Exact independent counts (re-derived, not from receipts)
- SHA256SUMS 31/31 OK; 0 .lake/__pycache__/.pyc/ELF/weights/host-paths/tracking-IDs/
  vendor-names/em-dashes; 0 sorry/admit/axiom /unsafe/implemented_by/extern/native_decide.
- Toolchain leanprover/lean4:v4.37.1; lakefile 0 external deps; manifest empty.
- Clean build from scratch: exit 0, 0 warnings, 0 errors, 43 jobs. leanchecker --fresh: exit 0.
- Public theorems 375 (independent); axiom-free 0; forbidden axioms 0. Sets: 368 x
  {propext,Classical.choice,Quot.sound}, 6 x {propext}, 1 x {propext,Classical.choice} (matches report 375/0/0).
- Python 3 modes (-I -B, -I -O -B, -I -B -W error): all exit 0, byte-identical receipts
  (sha256 dd34290f...c886163), 0 __pycache__. Mutations 43/43 rejected. AST: 0 asserts, 0 floats, stdlib-only imports.
- Zero-shared-code spot checks (own charpoly/girth/cut/Gauss/Wardrop/heat), all PASS:
  (a) Petersen {3^1,1^5,-2^4}, lam^2=4<=8, girth 5, Hoffman alpha=4 tight, cut 1/3;
  (b) two-bridge n=8 lam^2=5<=8 (Ramanujan), gap 3-sqrt5 (x^2-6x+4, bracket 0.7639-0.764), cut 1/6;
  (c) Wheatstone (4+3c)/(3+2c) monotone 4/3->3/2, Braess 83->92 (homog. 33/33);
  (d) sharp eta<=2/(l2+lmax)=1/3, strict eta<2/lmax=1/2. Cube + one-bridge claims confirmed.
- Security: no shell=True/pickle/eval/exec/yaml.load/bare-except/unsafe-temp; one subprocess call uses list-argv (no shell).
- Prose gate: README 0/0, FINDINGS 0/0. Why-Peel written: 73 lines (<=80), T1-T4, blinded.

## Blockers
None.

## Non-blocking notes
- N1: naive AST flags one `_` throwaway reuse (nested repeat-loops); `_` never read, idiomatic, inert. 0 genuine shadowed loop vars.
- N2: report's "1597 constants" scan and "5/5 false statements refused" not re-derived item-by-item; the 375-theorem axiom audit and all numeric spot checks confirm substance.

VERDICT: PASS
