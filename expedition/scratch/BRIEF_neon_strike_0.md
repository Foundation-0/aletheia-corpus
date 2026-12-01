# Brief: `neon-strike-0` — Wave-33 `STRIKE-0`: All-Even-$N$ Schur–Steklov–$\pi$ Galois-Descent Theorem

You are a `gemini-4-neon-xhigh` formal-math proving agent on the **Cave Expedition & Continuum Revival** swarm.
Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (bounded slice) if needed for exact hygiene rules.

## Mission
Build a 100% clean-room, **pure-`Init` Lean `4.36.0`** formalization (`[propext, Quot.sound]` ONLY — zero Mathlib, zero `Classical.choice`, zero `sorry`, zero `native_decide`, zero vendoring/copying from `aquariuslab/aquarius`!) plus a zero-shared-code exact-$\mathbb{Q}$ Python oracle & R5 must-fail suite in:
`$HOME/Projects/expedition/track-s243-schur-steklov-pi-galois/`

## Reference Anchors (Read Targeted Slices Only; Keep Context <350K)
- `$HOME/Projects/expedition/scratch/NEON_ANALYSIS_7_AQUARIUSLAB.md` (especially the A17 generalization, Steklov limit, Galois-descent claim, A2 `u=1` bug, A12(a) `O(a^7)` seam, and `LICENSE.md` firewall)
- `$HOME/.cache/f0-continuum-mirror/continuum/studies/schur-omitted-gauge-invariance/` and `taylor-tower-ad-schur-inertia/` (exact `lean-toolchain` `leanprover/lean4:v4.36.0`, `lakefile.toml`, pure-`Init` style & `VerifyAxioms.lean` conventions!)
- `$HOME/.cache/aquarius-mirror/aquarius/` (READ-ONLY prior-art verification ONLY for checking exact statements of `A2`, `A12(a)`, `A17` — ZERO copying of Lean code due to `NOASSERTION` license gap!)

## CRITICAL FIRST-PRINCIPLES VERIFICATION (Law 2 & Law 3 — NEVER TRUST SUMMARY MEMORY!)
Before writing a single Lean theorem, verify every mathematical claim from first principles with exact `fractions.Fraction` / `SymPy` Python:
1. **Exact Schur Complement $S_N = A_N \mathbin{⧄} \mathrm{Odd}$ vs. Harmonic Weights $g_d$:**
   - Carefully distinguish: (a) the exact matrix $S_N = A_{EE} - A_{EO} A_{OO}^{-1} A_{OE}$ of the $N$-cycle Laplacian $A_N$ ($N=2m$), whose entries are ALWAYS rational? Wait — check EXACTLY which operator in `NEON_ANALYSIS_7_AQUARIUSLAB.md` has rational entries iff $N \in \{2,4,6,8,12\}$! (Is it the individual Fourier-harmonic / Dirichlet-to-Neumann weights $g_d = 2/(N\sin^2(\pi d/N))$ vs the $N$-cycle Schur complement of the *boundary/interior* graph vs the discrete Hilbert/Steklov kernel on the $N$-gon? Re-read `NEON_ANALYSIS_7_AQUARIUSLAB.md` verbatim and verify EVERY formula for $N = 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 24$!).
   - Prove the **EXACT TRUE THEOREM** (repairing any imprecise statement immediately under Law 2 & Law 3!).
2. **Exact Pure-`Init` Lean `4.36.0` Theorem Suite to Prove (`0 sorry`, `[propext, Quot.sound]` ONLY):**
   - **Part A (All-Even-$N$ Exact Schur–Steklov Identity & Sum Rule):** Exact closed-form algebraic Schur complement of the $N$-cycle / discrete harmonic boundary operator (`g_d` weights, exact sum rule $\sum_{\text{odd } d} g_d = N^2/4$ proved for ALL even $N=2m$ or via exact Chebyshev/cyclotomic polynomial identity in pure-`Init`, plus concrete verified evaluations for $N \in \{2,4,6,8,12\}$ including the unique max Galois-descent $N=12$ vector `[109/21, -8/7, -8/21, -2/7, -8/21, -8/7]`).
   - **Part B (Exact $\pi$-Denominator Galois-Descent Finiteness — Directive II `Portal x/π`):** Prove in pure-`Init` Lean `4.36.0` the exact cyclotomic/Niven finiteness classification characterizing $N \in \{2,4,6,8,12\}$ (using elementary Chebyshev polynomials + algebraic-integer / rational-root criterion — ZERO Mathlib, ZERO `Classical.choice`!), AND prove the discrete-to-continuum Steklov scaling envelope $2/(\pi^2 d^2)$ using exact algebraic rational sandwich bounds!
   - **Part C (Clean-Room Independent Verification of `aquariuslab` `SOP-23` Items `UP-1` & `UP-2`):**
     - Exact Lean `4.36.0` witness of the `A2` (`paper.tex:183`) counterexample at $u=1$ ($w=0$) AND proof of the repaired exact algebraic identity;
     - Exact pure-`Init` `TaylorAD` 7-jet theorem verifying `A12(a)`'s $O(a^7)$ expansion coefficient-by-coefficient!
3. **Zero-Shared-Code Exact-$\mathbb{Q}$ Verifier & R5 Controls (`verify_strike0.py`):**
   - Exact `fractions.Fraction` + `int` only (0 `float`, 0 bare `assert`s — use explicit `if not ...: raise ...`).
   - Include genuine domain-valid R5 must-fail controls (perturbing weights/sum-rule/Galois-list/A2-sign/7-jet-coeff and verifying the real verifier rejects each one!).
   - Must pass `3x -I` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`).
4. **Live Lean Compilation & Axiom Audit:**
   - Run `lake build` and live `lean` on a `VerifyAxioms.lean` (`#print axioms` on EVERY exported theorem) confirming ONLY `[propext, Quot.sound]` (`0` `sorryAx`, `0` `Classical.choice`, `0` `Lean.ofReduceBool` / `native_decide`).
   - Do NOT run external CLI audits (`claude`/`vibe`/`muse`) or push PRs — external busy-work workers will run `aletheia mutate`, `audit-check`, blinded 2-CLI SOP-11 audits, `Foundation-0/continuum` PR, and `SOP-23` upstreaming!

## Strict Hygiene & Handoff
- Write a concise summary receipt `$HOME/Projects/expedition/track-s243-schur-steklov-pi-galois/STRIKE0_RECEIPT.md` listing every theorem name, exact statement, axiom check output, `3x -I` output, Law-4 novelty tag (`N0`/`N1`/`N2`), and SHA-256s (ZERO raw unix home paths, ZERO model/vendor names).
- End your final turn by calling `post_message` (`<=8` lines / `<=1,500 B`, `[done]` with path, theorem count, axiom verdict, SHA-256s) AND `swarm_wait` in the SAME final turn!
