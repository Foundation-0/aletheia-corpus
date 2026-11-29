# Brief: `probe-s228-hex-echelon` — Track S228 Pure-`Init` Zero-Axiom Lean `4.36.0` (`EXP-Q113a/b/d` `hexagonmath` `2611.00174v1/175v1` x `cave-expedition`/`continuum`/`Moissanite-Labs` + `EXP-Q109b` `Echelon-Lean` Pure-`Init`)

Load your role profile from `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` first.
Work strictly CPU-only (zero PyTorch/GPU loads, zero external CLIs inside probe, zero `unix_home_path` leaks).

## Objective & Scope (`Track S228` -> `$HOME/Projects/expedition/track-s228-hexagon-echelon-lean/`)
Build an airtight, self-contained **pure-`Init` zero-axiom Lean `4.36.0`** formalization (`#print axioms` == empty: ZERO `propext`, `Classical.choice`, `Quot.sound`!) + zero-shared-code exact Python oracle (`int`/`Fraction`/`math.isqrt`) + R1–R5 test suite + `100%` mutation-tested verifier + deterministic `STAGE1_VERDICT.json` & `STAGE1_REPORT.md` uniting the two remaining top-ranked Wave-27 formal-math pillars:
- Read `$HOME/Projects/expedition/scratch/WAVE27_CLUSTER_D_HEXAGON.md` & `WAVE27_CLUSTER_A_QUANT_INFERENCE.md` (bounded slices) for exact formulas/witnesses, and follow the hardened pure-`Init` Lean `4.36.0` & R4/R5 architecture of `$HOME/Projects/expedition/track-s226-ddlog-zset-mean-lean/` (bounded slices).

## Mandatory Pure-`Init` Zero-Axiom Lean `4.36.0` Theorem Families (`>= 20` Theorems, 0 Axioms!)
1. **`hexagonmath.org/2611.00174v1 & 00175v1` Exact Rational & $\mathbb{Q}(\sqrt{3})$ Certificates (`EXP-Q113a/b/c/d`, bridging `Foundation-0/cave-expedition`, `continuum`, `point-charges`, `quotient-lp-bounds`, & `Moissanite-Labs`):**
   - **Eighth-turn $R$ symmetry (`174v1`) & $\mathbb{Q}(\sqrt{3})$ exact algebraic arithmetic (`PT-13`):** Exact integer/$\mathbb{Z}[\sqrt{3}]$ matrix algebra proving $R^8 = I$, $R^4 = -I$, exact norm/inner-product preservation, and zero-float rational bounds on `App. G Table-4` / hexagonal lattice shells (bridging `point-charges` `S21h` & `cave-expedition`/`continuum`).
   - **Cutoff Counterterm Exact Cancellation (`175v1` `U-4`):** Exact rational algebraic identity proving the $-\frac{4}{3} h_2^{\mathrm{Coul}}$ cutoff counterterm cancels the leading UV boundary error term in exact finite-difference/discrete-sum form, plus an explicit R5 counterexample where omitting $-\frac{4}{3}$ leaves a non-zero residual (`Aletheia` R5 gate / `Had16` discrete-error analogy with strict Law-5 scope).
   - **Delsarte / Mellin LP Positivity Certificate (`U-2`):** Exact rational polynomial certificate (pure-$\mathbb{Q}$ Gegenbauer/Jacobi expansion witness over `Int`/`Rat` cross-multiplied form) proving an exact upper bound on spherical-code cardinality / inner-product packing, bridging `hexagonmath` Mellin/Delsarte directly to `quotient-lp-bounds` & `Moissanite-Labs` spherical KV codebooks (`V120`/`V720`) with ZERO vocabulary smuggling!
   - **Gauss-sum / Quadratic-Residue Norm Identity (`U-5` `Cor. D.2`):** Exact finite prime Gauss-sum / Legendre symbol orthogonality identity for prime $p = 7$ or $p = 11$ (connecting `hexagonmath` `Cor. D.2`, `ramanujan`, AND `LAMQ PR#16` Paley-conference orthogonality $P^T P = p I$!).
2. **`evolving-machines-lab/echelon-lean` Pure-`Init` Zero-Axiom Reconstruction (`EXP-Q109b`, Smith `6.93`):**
   - Exact zero-axiom pure-`Init` `HeadTail` / fraction-free Bareiss / row-echelon elimination step over $\mathbb{Z}$ (zero `Classical.choice`, zero Mathlib!):
     - Prove row-swap, row-scale, and row-elimination preserve exact linear-system solution sets (`Ax = b <-> (E A)x = E b`) and exact integer determinant/rank witness!
     - Prove exact $O(m n r)$ operation-count upper bound (constructive step bound in `Nat`) and explicit rank-deficiency obstruction witness (`det = 0`, explicit non-trivial nullspace vector `v != 0` with `A v = 0`).
3. **Historical-Corpus Interposition (`SOP-16`, `OWN_TERMS_FIRST`):**
   - Exact Al-Kāshī / Al-Samaw'al polynomial & elimination table exactness over $\mathbb{Z}$ (`S90` bridge).

## Strict R1–R5 & Audit-Hardening Contract
- Zero bare `assert`s on trust paths; R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`); `PYTHONDONTWRITEBYTECODE=1`; zero `__pycache__`, zero `.lake` left in final clean state AFTER running `lake build` + `leanchecker --fresh` + live `#print axioms` check (capture live `#print axioms` output & verify `--live-lean` / `--check`!).
- Strict JSON `--check` parity (`type(a) is type(b)`, `allow_nan=False`, zero hardcoded `True`, `>= 20` R5 must-fail controls, `aletheia mutate` `100%` kill rate, `audit-check --lean-audit --safety-scan PASS`, `3x -I --check` bit-identical, zero leaks).
- Close via `post_message` (`<=8L`, `<=1,500 B` `[done]` with theorem/axiom/mutation/R5 counts, verdict, SHA-256s) + `swarm_wait` in the SAME final turn.
