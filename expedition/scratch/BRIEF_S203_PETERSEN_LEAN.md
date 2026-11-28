# Track S203 (`EXP-Q101b`) — Pure-`Init` Lean `4.36.0` Petersen $4/3$ Snark, `Aquarius`/`Winding` Unit-Dials & `SOP-10` Exact Math (CPU-Only)

## Mission
Execute the `#3` CPU-lane Smith-EV (`6.4800`) Wave-23 pure-math track in `$HOME/Projects/expedition/track-s203-petersen-lean/` targeting promotion to `Foundation-0/math0` (and `Foundation-0/quotient-lp-bounds`):
- Read `$HOME/Projects/expedition/scratch/PORTALS_P243_MATH_COLONY.md` (`<=120L` slices) and `$HOME/Projects/expedition/scratch/PORTALS_SOP10_BACKFILL_W22.md` (`<=120L` slices, `kenwu-lab` `Had.16.3 -3/7` & `PR #27 Roller Coaster n=17`, `LuminaBench` `+4` new solves).
- **HARD RULES:** CPU-only (zero GPU/PyTorch/Claude), **zero `Classical.choice` / `propext` / `Quot.sound` in Lean `4.36.0`** (verify live via `#print axioms` using local Lean `4.36.0` binary!), pure exact `int`/`Fraction` Python cross-check oracles (zero floats, zero `ast.Div` on trust paths, zero bare `assert`s), zero `unix_home_path` leaks, zero edits to existing tracks or ledgers.

## Exact Scope (`track-s203-petersen-lean/`)
1. **Part A — Pure-`Init` Lean `4.36.0` Formalization (`PetersenAndDials.lean` + `VerifyAxioms.lean`):**
   - Formalize the Petersen graph $P_{10} = KG(5,2)$ (`10` vertices, `15` edges, `3`-regular, girth `5`) purely over `Init` (`Bool`/`Nat`/`Fin`):
     - Prove exact chromatic polynomial evaluation witnesses & divisibility $120 \mid P(P_{10}, t)$ for all $t \in \mathbb{Z}$ (directly proving why $n = 7349018265530947712856 \equiv 96 \pmod{120}$ CANNOT equal $P(P_{10}, t)$ for any integer $t$!).
     - Prove exact **fractional chromatic index $\chi'_f(P_{10}) = 3$** via explicit primal certificate (`6` perfect matchings with weight $1/2$ summing to $1$ on every edge, scaled by $2$ to pure `Nat`) AND matching dual certificate (`y_e = 1/5` on all `15` edges, verifying every matching has size $\le 5$ and $\sum y_e = 3$!).
     - Prove exact **integer chromatic index $\chi'(P_{10}) = 4$** (exhaustive `3`-edge-coloring impossibility via exact finite kernel decision + explicit valid `4`-edge-coloring witness), establishing the exact **$4/3$ odd-cycle LP integrality gap**!
   - Formalize `Aquarius` (`P243b`) **exact carry-junction ring isomorphism $\mathbb{Z}/12\mathbb{Z} \cong \mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$** (CRT bijection + ring homomorphism laws, `SOP-16` bridge to `bayt-al-hikma` Qin Jiushao/Ibn al-Haytham CRT!) and `Winding` (`P243c`) **degree-3 signed monopole parity $\pm 1 / \pm 3$** (`3` odd-parity signs sum to $\{-3,-1,+1,+3\}$, never $0$ or $\pm 2$).
   - Formalize `kenwu-lab` **`Had.16.3` inner-product bound $-3/7$** (pure `Int` scaled verification of exact cross-Gram/equiangularity certificate vs our `Sloane Had.16.3` in `SiliQuant`!).
   - Compile live with local `lean` (`4.36.0`) and run `VerifyAxioms.lean` proving EVERY theorem uses **zero axioms** (`[]` / zero `Classical.choice`, `propext`, `Quot.sound`, `sorryAx`).
2. **Part B — Zero-Shared-Code Pure-$\mathbb{Q}$ Python Exact Verifier (`verify_s203_exact.py`):**
   - Independently recomputes $P(P_{10}, t)$ from scratch (`KG(5,2)` deletion-contraction / Whitney rank polynomial), verifies the $4/3$ odd-cycle LP primal/dual + integer $\chi' = 4$, proves $n \equiv 96 \pmod{120}$ and exact prime factorization of $n$, verifies $\mathbb{Z}/12\mathbb{Z} \cong \mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$ & $W_{10}$ monopole parity, and cross-checks `kenwu-lab` `Had.16.3` (`-3/7`) + `PR #27` Roller Coaster $n=17$ witness (if publicly inspectable) or honest scope note!
   - Includes **R5 must-fail adversarial controls** (perturbed non-valid 3-coloring, non-matching dual, invalid CRT map, wrong prime factor) that MUST fail closed.
   - Offline `--check` verifying `rederived == STAGE1_VERDICT.json`, `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) bit-identical stdout/verdict SHA-256!

## Verification & Handoff
- Write `STAGE1_VERDICT.json` and `STAGE1_REPORT.md` (with explicit `N0/N1/N2`, oracle class `exact`, live Lean version + `#print axioms` receipt, and `Foundation-0/{math0, quotient-lp-bounds, bayt-al-hikma}` promotion map).
- Verify `aletheia audit-check <SINGLE_PATH> --safety-scan --include-host-hygiene` PASS (`0` leaks, `0` bare asserts, `0` CRLF).
- Post a `<= 12`-line `@coordinator [done]` summary with theorem count, live Lean `#print axioms` status, `3x -I` & `audit-check` status, and SHA-256s, AND call `swarm_wait` in the same final turn!
