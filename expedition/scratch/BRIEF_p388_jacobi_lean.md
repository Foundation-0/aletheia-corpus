# Brief: `p388-jacobi-lean` — Clean-Room Pure-`Init` Lean 4.36.0 Formalization of `0M+8S` Jacobi Doubling & Exact Vieta/Dirichlet Sums (`EXP-P388-JACOBI-DFT-LEAN`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first (NEVER load from `publish/aletheia-corpus/`). Keep context `<250K`. Strict `H4`: ZERO Claude models/tools. CPU-only (`CUDA_VISIBLE_DEVICES=""`).

## Strict Quarantine Rule (`license:null` Clean-Room)
- Portal 388 (`CassOnMars/rhoboat`) is **`license:null` QUARANTINED — ZERO code reuse, ZERO copying of text/snippets!**
- Work strictly **clean-room from standard public mathematics** (Hisil-Wong-Carter-Dawson / Billet-Joye / Bernstein-Lange EFD Jacobi quartics `y^2 = x^4 + 2 a x^2 + 1` & classical Dirichlet $L$-function finite Gauss/DFT sums!) inside **`$HOME/Projects/expedition/studies/p388_jacobi_dft_lean/`**.
- You may read ONLY the 2-line mathematical scope summary in `$HOME/Projects/expedition/scratch/PORTAL_386_389_REPORT.md` to confirm the mathematical topic; DO NOT clone or open `rhoboat`!

## Deliverables (In `$HOME/Projects/expedition/studies/p388_jacobi_dft_lean/`)
1. **Pure-`Init` Lean 4.36.0 Formalization (`JacobiDoubling.lean` — `0` Mathlib, `0` `Classical.choice`, `0` `sorryAx`):**
   - Formalize the classical Jacobi quartic curve `E_a : Y^2 = X^4 + 2 a X^2 Z^2 + Z^4` in extended projective coordinates `(X : Y : Z : X^2 : Z^2)` over an arbitrary commutative ring / exact `Int` (or arbitrary `ZMod p` / `Int` polynomial identities!).
   - Prove the **exact algebraic `0M+8S` (squaring-only, ZERO non-squaring variable multiplications!) doubling identity** (Billet-Joye / Bernstein-Lange extended Jacobi quartic doubling where every term is built from squarings `S` and additions/subtractions/doublings!):
     (a) Exact curve-closure theorem: if `Y^2 = X^4 + 2 a X^2 Z^2 + Z^4` (and auxiliary `T = X*Z` or `(X^2, Z^2)` invariants hold), then the `0M+8S` doubled point `(X', Y', Z')` lies EXACTLY on `E_a` (proved universally for ALL `a, X, Y, Z : Int` via pure `Init` algebra — zero finite-field sampling!)
     (b) Exact equivalence between the `0M+8S` squaring-only formula and the canonical affine Jacobi quartic group-law doubling formula (`x' = 2 x y / (1 - x^4)`, `y' = (1 + 2 a x^2 + x^4 - ...)` cleared of denominators!), PLUS exact identity-element preservation `(0, 1, 1) -> (0, 1, 1)` and order-2 point `(0, -1, 1) -> (0, 1, 1)`!
     (c) Exact **Weber-8 / quadratic form `4n - t^2 = D v^2`** integer congruence lemmas (e.g. mod-16 / `16 | M_+-` divisibility conditions for CM discriminants!) AND exact finite **discrete cosine / Vieta power-sum identities** (e.g., Newton-Vieta exact rational sums $\sum \csc^2(\pi k / p) = (p^2-1)/3$, $\sum \cot^2(\pi k/p) = (p-1)(p-2)/3$ via exact integer polynomials!).
   - Verify with `lake build` (`0` warn), `VerifyAxioms.lean` (`0` `Classical.choice`, `0` `sorryAx`, `0` `ofReduceBool`), and `leanchecker --fresh` (`RC=0`)!
2. **Exact-`Q` & Finite-Field Verification Script (`verify_jacobi_dft.py`):**
   - Zero-shared-code exact `int` / `fractions.Fraction` oracle verifying:
     (a) `0M+8S` doubling vs canonical affine Jacobi quartic group law across multiple prime fields `p` (`100%` exact match on every curve point, including point-at-infinity / 2-torsion edge cases + `R5` negative controls mutating a single sign/coefficient to verify immediate failure!),
     (b) Exact operation count audit (`0` variable-variable multiplications `M`, exactly `8` squarings `S` in the AST/trace of the doubling kernel!),
     (c) Exact rational Vieta / Dirichlet $L(3, \chi_{-p})$ finite sum verification vs high-precision series (`decimal.Decimal` 40-digit) for small primes `p = 3, 7, 11, 19, 23`!
   - Pass `env -u` `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`, `stdout` strictly bit-identical, zero timing on `stdout`!) + programmatic `REPORT.md <-> results.json` parity (`--check-report`) + `audit-check --scripts --lean-audit --allow-project-import JacobiDoubling --safety-scan --include-host-hygiene` (`0` findings, `r4=1/1`).
3. **Receipt & Handoff:** Write `REPORT.md`, `results.json`, and receipt `$HOME/Projects/expedition/scratch/P388_JACOBI_LEAN_RECEIPT.md`. Close your final turn with `post_message` (`<=8L`, `<=1500 B`, `[done]`, theorem count + axiom footprint + exact `0M+8S` & Vieta results + receipt SHA-256) AND `swarm_wait(since=5914)` in the same turn.
