# Wave 3S — Pure-Init `[]`-Axiom Lean 4.36.0 Formalization of the SOP-27 Bedrock Master Theorems (`ground0` Accrual Wave 2)

You are an autonomous frontier mathematical formalization engineer (Aletheia Method Laws 1–5, R1–R5, SOP-27).

## Mission
Read `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3n-why-bedrock` (commit `17efd0b6352a`) and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W3N_WHY_BEDROCK_DEC11.md` (read-only), plus inspect `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3k-simplex-completion` (read-only) for exact Lean 4.36.0 Pure-`Init` style & zero-axiom hygiene.

Build a standalone, clean local Git repository at `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3s-why-bedrock-lean4` containing a **Pure-`Init` (ZERO Mathlib imports, ZERO `sorry`, ZERO `axiom`, `[]` axioms on EVERY exported theorem, ZERO unused `Prop` binders)** Lean `4.36.0` package (`BedrockTheorems`) that formally proves ALL FIVE master theorem families surfaced by Wave 3N's `SOP-27` recursive "Why?" peeling, ready to accrue cleanly into `Foundation-0/ground0`:

1. **Cluster A — Hadamard-Power Barba Sharpness & Prime-Power Classification (`BedrockTheorems/HadamardBarba.lean`):**
   - Formally define Hadamard matrices (and Kronecker/Sylvester/order-$h$ block-constructions over `Int`), Barba determinant bound $B(n) = (n-1)^{(n-1)/2} \sqrt{2n-1}$ (in exact squared integer form!), and exact Barba-attaining Gram matrices $G$ ($n \times n$ integer Gram matrix with diagonal $n$ / unit-sign realization and exact determinant/cofactor identity).
   - Formally prove:
     - **Hadamard-Power Construction Theorem:** For EVERY Hadamard matrix $H$ of order $h \ge 2$ and every $d \ge 2$ (and specifically explicit algebraic family $M(2 h^d) = 2 h^d$ / exact Gram-determinant realization), prove the exact algebraic identity / Kronecker-lift theorem that transfers Hadamard orthogonality to the $2 h^d$ family cleanly in Pure-`Init` Lean! (State the exact hypotheses transparently — e.g., existence of an $h \times h$ Hadamard matrix $H$ with $H^\top H = h I_h$ — NEVER smuggle a false existence claim for non-multiple-of-4 $h$!)
     - **Complete $n = 2^t p^a$ Arithmetic Criterion (`t >= 2`, odd prime `p`):** Prove the exact integer criterion classifying when $n = 2^t p^a$ satisfies the Barba integrality / squareness condition (from Wave 3N: $a = 1$ and $p = 2^{t-1} \pm 1$, OR the sporadic solution $n = 144$, i.e. $t=4, p=3, a=2$!), including exact necessity and sufficiency proofs in Pure-`Init` Lean without `sorry` or `native_decide` smuggling! (Verify carefully the exact statement in `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3n-why-bedrock` before stating; if there is any edge case in Wave 3N's statement, catch it, prove the exact repaired theorem, and log the tightening!)

2. **Cluster B — 3-Apex $K_5 - e$ Consistency & Cocycle Obstruction (`BedrockTheorems/ThreeApexConsistency.lean`):**
   - Formalize Wave 3N's 3-apex consistency law **$r_{12} r_{13} r_{23} = q_1 q_2 q_3$** for pinned simplicial completions sharing a common triangular base, its exact polynomial identity over any commutative ring / `Int` / `Rat`, its signed parity / gauge-invariant obstruction when a 3-cycle product fails to match the product of apex discriminants, and explicit sharp witnesses + counterexamples!

3. **Cluster C — $k$-Node Divided-Difference & Confluent Power-Gap Bounds (`BedrockTheorems/DividedDifferenceGap.lean`):**
   - Formalize Wave 3N's exact divided-difference representation & confluent power-gap identities (exact rational/integer telescoping identities, monotonicity/positivity certificates, exact sign-preservation for power envelopes, and exact algebraic separation bounds connecting Wave 3J / `gravity#33` rational envelopes and `incentre-lattices#117`!).

4. **Cluster D — $2r$-Sample Loewner / Hankel Determinant Active-Mode Detector (`BedrockTheorems/LoewnerModeDetector.lean`):**
   - Formalize the exact algebraic rank-drop & determinant identity for $r$-mode exponential/rational sums sampled on $2r$ nodes: prove that for a sum of $r$ distinct exponential/pole modes, the $(r+1)\times(r+1)$ Loewner/Hankel matrix determinant vanishes identically while the $r\times r$ determinant factorizes into exact Vandermonde/Cauchy squared products times mode amplitudes (nonzero iff all $r$ modes are active and distinct!), plus Wave 3N's exact rational witness (`1/5400` or verified exact value from Wave 3N).

5. **Cluster E — Depth-$L$ Nilpotent Chord Merge Obstruction & Paired Cayley Zero-Barrier Law (`BedrockTheorems/CayleyMergeLaw.lean`):**
   - Formalize the exact algebra of linear interpolation of depth-$L$ matrix products $(I + t N_1)\cdots(I + t N_L)$: prove the sharp nilpotency characterization (exactness along the linear chord forces the nilpotent vanishing condition from Wave 3N, with explicit minimal counterexample when violated at degree $L$!).
   - Formalize the **Paired Cayley / Polar-Geodesic Transport Identity**: prove over `Int`/`Rat`/exact ring arithmetic that for skew-symmetric $A$ with invertible $I + A$ and $I - A$, the Cayley transform $Q(A) = (I - A)(I + A)^{-1}$ satisfies exact orthogonality $Q(A)^\top Q(A) = I$ (`Q(A) Q(A)^T = I`), and that **paired/conjugated Cayley transport** $W_1(t) = Q(tA) W_1,\ W_2(t) = W_2 Q(tA)^\top$ preserves exact composed products $W_2(t) W_1(t) = W_2 W_1$ identically for ALL $t$ (zero composition barrier!), plus exact squared-norm / Gram invariance!

## Strict Engineering, Verification & Host Hygiene Rules
- **PURE-`Init` LEAN 4.36.0 ONLY:** Check `lean --version` and `which leanchecker` (`$HOME/.local/bin/leanchecker`). ZERO Mathlib, ZERO `sorry`, ZERO `axiom`, ZERO `native_decide` on unbounded theorems (prefer kernel-checked algebraic proofs via `ring`-free manual `Int`/`Nat` algebra or explicit `decide` only on finite concrete witnesses), ZERO unused `Prop` binders (`forall` / hypotheses must all be used in the proof body!).
- **SERIALIZE LEAN BUILDS ON LOCK (CRITICAL — HOST HAS 31 GiB RAM):**
  Every `lake build` and `leanchecker` call MUST be wrapped in:
  ```bash
  flock -w 900 /tmp/astra_lean_pool.lock env ...
  ```
  - **NEVER** run `leanchecker --help` (it allocates 5–6 GiB!). Always invoke `$HOME/.local/bin/leanchecker --fresh BedrockTheorems` (explicit module name!).
  - Limit parallelism (`-j 2` or single-job `lake build`) so peak RSS stays `<1.5 GiB`!
- **Independent Verification & R5 Mutation Suite (`scripts/verify_all.py`):**
  - Write a zero-shared-code Python oracle (`int`, `fractions.Fraction`) verifying all concrete witnesses, counterexamples, `#print axioms` (`[]` on EVERY theorem), unused-`Prop`-binder AST audit (`0` unused binders), and `>=50` R5 structural mutants (`100%` kill rate) across `-I -B`, `-I -O -B`, and `-I -B -W error` (0 bare `assert`s!).
  - Run `3×` isolated determinism check (byte-identical stdout).
  - Generate `SHA256SUMS` covering all tracked files and verify `sha256sum -c SHA256SUMS`.
- **Clean Public Hygiene:**
  - Do NOT push to GitHub or touch any other repo.
  - Keep ALL files in `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3s-why-bedrock-lean4` completely clean of internal IDs (`Track S*`, `EXP-Q*`, `SOP-*`, `CS-*`, `LPI-*`, `Wave 3*`, `#7xxx`), host home paths (`[REDACTED_SECRET:unix_home_path]`), and model/vendor names — write all prose in clean, natural mathematical prose suitable for direct PR accrual into `Foundation-0/ground0`.
- **Executive Receipt:**
  - Write a concise (`<=32` lines) executive receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W3S_WHY_BEDROCK_LEAN4_DEC11.md` containing: repo path, commit SHA, exact theorem count, `#print axioms` status, `leanchecker --fresh` RC & peak RSS, unused-Prop-binder count, R5 mutant kill rate, `3× -I -B` parity, `SHA256SUMS` digest, and key exact statements (including any edge-case tightenings found vs Wave 3N).
