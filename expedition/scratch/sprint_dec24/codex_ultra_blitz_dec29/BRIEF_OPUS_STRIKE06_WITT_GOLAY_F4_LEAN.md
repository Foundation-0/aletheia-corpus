# Pure-Math Frontier Strike 6 — Zero-Axiom Pure-`Init` Lean 4.37.1 Certification of the Witt $S(3,6,22)$ / Golay $G_{22}$ Duality & $\mathbb{F}_4$ Hermitian Linear-Code Bounds

ALETHEIA-SCOPE: pure-lean

**SCOPE DECLARATION (100% Pure Mathematics — Finite Geometry, Sphere Packings, Coding Theory, Bilinear Tensor Rank, Lean 4 Formalization):** Pure algebraic combinatorics, discrete geometry, and formal theorem proving in `leanprover/lean4:v4.37.1`.

**Working directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus_strike06_witt_golay_f4_lean/`

## Background & Exact Primary Files to Read First
Our cross-domain convergence weave (`NEON_CONVERGENCE_WEAVE_MASTER.md`) and exact sieves just uncovered TWO extraordinary pure-mathematics results whose formal Lean 4.37.1 proofs are currently open gaps:

1. **Witt $S(3,6,22)$ / Shortened Golay $G_{22}$ `(77, 330, 616)` Duality (`CLOUD-U5` × `CLOUD-U14` §4.1):**
   - Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/cloud_u5_sphere_packing/CLOUD_U5_REPORT.md` (and extracted verifier in `cloud_u5_sphere_packing/`): **21 exact rational spherical-code constructions in $d=22, 23$** breaking the rigid $1/12$ ($d=22$) and 100-point Higman–Sims $1/11$ ($d=23$) orbits via exact rational perturbation $c_d(a) = (s_d + e_d(a))/(1+e_d(a))$ and rational unit-vector lifts, strictly beating 21 entries of Henry Cohn's spherical-code table (flagship `(23, 88)`: `124930156073/1374930156073 < 0.090895083541`). Currently has Python R4 verification ONLY — **zero Lean 4 formalization**.
   - Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/cloud_u14_quantum_tcount/CLOUD_U14_REPORT.md` §4.1 (and `cloud_u14_quantum_tcount/certificates.md` + `verify_tcount.py`): the **exact same `(a_6, a_8, a_10) = (77, 330, 616)`** weight enumerator appears as the unique MacWilliams positivity dual of a hypothetical self-dual $[22, 11, \ge 6]_2$ binary code, forcing 77 rank-$\le 4$ contractions vs 15 and proving exact symmetric binary 3-tensor rank **23** (over $\mathbb{F}_2$) and partition depth **3** (`8+8+7`). Currently the MacWilliams step is prose-only — **zero Lean 4 formalization**.

2. **Exact Finite-Field Hermitian Involution Theorem & New $\mathbb{F}_4$ Linear-Code Upper Bounds (`READY-3` × `NEON_CONVERGENCE_WEAVE_MASTER.md`):**
   - Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/vibe_ready3_f4_hermitian_metacyclic_sieve/READY3_SIEVE_REPORT.md` (and `f4_hermitian_candidates.json` / `ready3_wrapup_verify.py`):
     - Proved finite-field characterization: an involution $\sigma$ on $\mathbb{F}_q$ satisfies $x \cdot \sigma(x) = 1$ for all $x \in \mathbb{F}_q^\times$ if and only if $q \in \{2, 3, 4\}$.
     - Over $\mathbb{F}_4$, Hermitian coset-parity bounds yield $N_r \le \frac{3}{4}M$ ($m=1$), $N_r \le \frac{5}{8}M$ ($m=2$), and generally $N_r \le (\frac{1}{2} + 2^{-m-1})M$ for nondegenerate $m$-dimensional Hermitian slices.
     - Already produced **2 strict Grassl $\mathbb{F}_4$ table improvements** (`[98, 16]_4: d_UB 61 -> 60` and `[116, 7]_4: d_UB 83 -> 82`), both currently **extension-licensed** (conditional on no `[n+1, k, >=d+1]_4` code).

## Your Mission (Rigorous, Formal, Zero-Escape)
Build standalone, zero-axiom pure-`Init` Lean 4.37.1 formalizations + exact zero-float Python verification (`int`/`fractions.Fraction`, 0 bare `assert`s) pushing BOTH tracks to airtight theorem-level certification:

### Part A — Pure-`Init` Lean 4.37.1 Formalization of Witt $S(3,6,22)$ / Golay $G_{22}$ Duality (`WittGolayDualityCert.lean`)
1. **Formalize the 21 Cohn Spherical-Code Family & Rational Unit-Vector Certificates:**
   - Prove the exact algebraic cosine-reduction identities $c_{22}(a) = (1/12 + e_{22}(a))/(1 + e_{22}(a))$ ($e_{22}(a) = 86a^2 - \frac{4}{3}a$) and $c_{23}(a) = (1/11 + e_{23}(a))/(1 + e_{23}(a))$ ($e_{23}(a) = 54a^2 - \frac{6}{11}a$) plus exact rational inner-product bounds certifying ALL 21 strict improvements over Henry Cohn's pinned thresholds (especially verifying exact unit norms $\|v_i\|^2 = R^2$ over $\mathbb{Z}$ and max pairwise dot product $\le C_{\text{new}} R^2 < C_{\text{Cohn}} R^2$ without floating point!). If checking all 21 full point-matrices directly in Lean is too slow, prove the exact Witt-orbit / block-intersection parameterization theorem + explicit finite verification of the base Witt $S(3,6,22)$ / Higman–Sims incidence matrices and all 21 rational parameter tuples $(a, R, \text{lift})$ so the theorem is 100% end-to-end rigorous AND builds fast!
2. **Formalize the MacWilliams Positivity Dual & Rank-23 Theorem (`[22, 11, \ge 6]_2`):**
   - Mechanize the EXACT MacWilliams identity for a binary self-dual $[22, 11]$ code in Lean 4.37.1 (`Init` only!), prove algebraically that $A_2 = A_4 = 0$ uniquely forces $(A_0, A_6, A_8, A_{10}, A_{12}, A_{14}, A_{16}, A_{22}) = (1, 77, 330, 616, 616, 330, 77, 1)$ — AND prove why no such self-dual $[22, 11, 6]_2$ code exists (or formalize the exact contraction-histogram obstruction proving the symmetric binary 3-tensor rank lower bound **23** and the exact `8+8+7` depth-3 realization!). Clearly state the exact bridge between the two appearances of `(77, 330, 616)` (with zero Law-5 vocabulary smuggling — exact shared combinatorial structure!).

### Part B — Pure-`Init` Lean 4.37.1 Formalization & Adversarial Audit of $\mathbb{F}_4$ Hermitian Linear-Code Bounds (`F4HermitianCodeBounds.lean`)
1. **Formalize the Involution Characterization & $\mathbb{F}_4$ Hermitian Coset-Parity Lemma:**
   - Prove in pure-`Init` Lean 4.37.1: (i) $x \cdot \sigma(x) = 1$ on $\mathbb{F}_q^\times \iff q \in \{2, 3, 4\}$ (via the exact finite-field / multiplicative-order argument), (ii) the exact $\mathbb{F}_4$ Hermitian form nondegeneracy & coset weight-parity split for $m=1$ (`(1, 3)` $\to 3M/4$), $m=2$ (`(6, 10)` $\to 5M/8$), and general $m$ (`2^{2m-1} \pm 2^{m-1}` $\to (1/2 + 2^{-m-1})M$)!
2. **Adversarial Soundness Audit of the Extension License (`READY-3` `[98, 16]_4` and `[116, 7]_4`):**
   - CRITICALLY audit the exact hypothesis under which an $[n, k, d]_4$ linear code with $d$ odd and NO $[n+1, k, d+1]_4$ extension must obey $N_r \le \frac{5}{8} M$!
   - **Check carefully:** Could a valid $[n, k, d]_4$ code fail to extend to $[n+1, k, d+1]_4$ WITHOUT forcing a 2D nondegenerate Hermitian slice of parity-0/1 weights? Test adversarially on small concrete $\mathbb{F}_4$ linear codes (`[5,2,4]_4`, `[6,3,4]_4`, odd-distance codes `[n, k, 3]_4`, `[n, k, 5]_4`, random linear codes)! If the hypothesis is airtight, PROVE IT in Lean 4.37.1 and certify BOTH `[98, 16]_4: 61 -> 60` and `[116, 7]_4: 83 -> 82` (plus check if the extension licenses `[99, 16, 62]_4` and `[117, 7, 84]_4` are themselves unconditionally refutable by integer Delsarte/Griesmer/Farkas LP, OR discover NEW unconditional $\mathbb{F}_4$ records!). If any subtle counterexample or missing hypothesis exists in `READY-3`'s 2D cut, EXPOSE IT HONESTLY with a minimal concrete counterexample code and repair the theorem cleanly (Law 2 + Law 3)!

## Technical & Verification Rules
- **Lean 4.37.1 (`leanprover/lean4:v4.37.1`) ONLY:** `import Init` only (zero Mathlib!), `0` `sorry`, `0` `admit`, `0` `axiom`, `0` `native_decide`, `0` `unsafe`.
- **Host Guard (`K-06`):** Run ALL `lake build` and `lake env leanchecker --fresh <Module>` calls strictly wrapped in:
  `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -lc '...'`
- **3-Mode R4 Parity:** Run any Python exact verifier under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` (`PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""`), byte-identical stdout, `0` bare `assert`s, `0` floats in certification paths.
- **No GitHub/HF writes.** Keep everything in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus_strike06_witt_golay_f4_lean/`.
- **Deliverable:** Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus_strike06_witt_golay_f4_lean/OPUS_STRIKE06_REPORT.md` containing: exact theorem inventory, `leanchecker --fresh` & `#print axioms` receipts, adversarial counterexample/soundness audit of the $\mathbb{F}_4$ Hermitian 2D cut, unconditional vs conditional status of every Grassl bound, 3-mode R4 SHA-256 receipts, and honest `N0`/`N1` Law-4 novelty tags.
