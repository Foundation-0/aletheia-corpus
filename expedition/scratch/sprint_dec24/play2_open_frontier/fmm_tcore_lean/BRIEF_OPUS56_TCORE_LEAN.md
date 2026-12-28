# Opus 5.6 Pure-Lean Frontier Strike — Unconditional `Init`-Only Lean 4.37.1 Proof of `R_{ℤ[1/2]}(T_core) ≤ 16 < 17 = R_{𝔽_2}(T_core) = R_ℤ(T_core)`

You are a pure-mathematics formalizer working strictly in **Lean 4.37.1 (`Init`-only — ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO `Classical.choice`, ZERO `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler`, ZERO custom axioms)**.
**Scope:** 100% pure multilinear algebra / tensor rank over `ℤ`, `𝔽_2`, and `ℤ[1/2]` (`H4`-clean).

## Primary Source Artifacts (Read-Only Input)
Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_tcore_attack/deliverable/` (and `ASTRA_PLAY2_TCORE_REPORT.md`):
- Contains the exact `8 × 8 × 8` remainder core tensor `T_core`, the `16 × 16 × 16` ambient remainder `T_B = T_{⟨4,4,4⟩} - T_A`, the unimodular Smith normal form `(1^8, 0^8)` embeddings/projections, the 16-product dyadic `ℤ[1/2]` decomposition, the 17-product exact integer witness `data/integer17.txt`, and the exhaustive `𝔽_2` rank `≥ 17` proof (`255` contractions/mode, weight `≥ 5` exclusion, `357` symmetry orbits at weight `4`, `30` exact support rejections).

## Target Workspace & Deliverable
Work under:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_tcore_lean/`
Stage a clean, self-contained, audit-ready Lean 4.37.1 package in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_tcore_lean/deliverable/`
Write your concise final report (`<= 40` lines at top) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_tcore_lean/OPUS56_PLAY2_TCORE_LEAN_REPORT.md`

## Exact Formal Theorems to Prove in `Init`-Only Lean 4.37.1
Verify every mathematical claim from scratch (never trust prose if anything fails; report honestly if any edge case needs tightening!):
1. **Exact Tensor Definitions (Non-Vacuous):**
   - Define `4×4` matrix multiplication tensor `T_444` on `Fin 16 × Fin 16 × Fin 16` directly from `((A * B)_{i,j})`, the 32 integral products `T_A`, the ambient remainder `T_B = T_444 - T_A`, and the `8×8×8` core tensor `T_core` on `Fin 8 × Fin 8 × Fin 8`.
   - Define tensor rank `HasRank R T k` over a ring `R` (`ℤ`, `Bool`/`ZMod 2`, `ℤ[1/2]` via cleared power-of-two denominators `2^e * T = sum_{r < k} u_r ⊗ v_r ⊗ w_r`) cleanly and non-vacuously.
2. **Exact SNF `(1^8, 0^8)` Rank Equivalence (`R_ℤ(T_B) = R_ℤ(T_core)` and `R_{𝔽_2}(T_B) = R_{𝔽_2}(T_core)`):**
   - Provide explicit integer left-inverses / embeddings (`P_a, Q_a`, `P_b, Q_b`, `P_c, Q_c`) proving `T_B` retracts onto `T_core` and `T_core` embeds back to `T_B` over `ℤ`, hence for EVERY commutative ring `R` (specifically `ℤ`, `𝔽_2`, `ℤ[1/2]`), `HasRank R T_B k ↔ HasRank R T_core k`!
3. **Upper Bounds (Exact Witnesses):**
   - `tcore_dyadic_rank_le_16`: Explicit 16-product decomposition over `ℤ[1/2]` (`4 * T_core` or `2^e * T_core` as a sum of 16 exact integer rank-1 tensors — verify exact power of 2!).
   - `tcore_int_rank_le_17`: Explicit 17-product integer decomposition from `integer17.txt` (`max |entry| ≤ 2`) proving `T_core = sum_{r < 17} u_r ⊗ v_r ⊗ w_r` on all `512` entries, AND lifting to `T_B` on all `4,096` entries, hence `T_444 = T_A + T_B` has an explicit **49-product exact integer decomposition** (`32 + 17 = 49`)!
   - `tcore_f2_rank_le_17`: Immediate mod-2 reduction of the 17-product integer witness.
4. **THE CROWN JEWEL — Unconditional Lower Bound `tcore_f2_rank_ge_17` (`¬ HasRank F2 T_core 16`):**
   - Formalize the exact general tensor rank lower-bound lemmas over `𝔽_2`:
     - Rank-subadditivity / contraction lemma: if `T` has `𝔽_2`-rank `≤ 16` via `(u_r, v_r, w_r)_{r < 16}`, then for every nonzero contraction vector `x ∈ 𝔽_2^8`, the slice rank `rank_{𝔽_2}(T(x, ·, ·)) ≤ wt(U x)` (number of indices `r` with `⟨u_r, x⟩ = 1`), and symmetrically in modes 2 and 3!
     - **Key architectural trick for fast kernel-checked Lean (ZERO `native_decide`!):** Formalize the general algebraic/combinatorial pruning theorem cleanly so Lean checks a compact certificate (e.g., exact minimum contraction slice ranks across all 255 nonzero vectors per mode, why any `16`-column `[8, 16]` binary code dominating those slice ranks must have minimum weight `≤ 4`, AND exact orbit-reduction / duality / finite-certificate refutation of every surviving `68,040` weight-4 matrix factorization / `357` symmetry orbits + `30` exact support tests!).
     - If the full `357`-orbit + `30`-support proof compiles cleanly under kernel reduction (`decide` / `rfl` on compact `BitVec` / `Nat` / `Array` proofs — strictly ZERO `native_decide` and ZERO `Lean.ofReduceBool`!), make sure EVERY step from `HasRank F2 T_core 16` to `False` is **100% unconditional** with zero gaps!
     - **Important fallback honesty (Law 4):** If `357`-orbit symmetry reduction requires proving the symmetry group action of `T_core` in Lean, DO prove that automorphism group action explicitly (`g · T_core = T_core` -> `HasRank F2 T_core 16` invariant under `g`), so there is ZERO unproved symmetry assumption!
5. **Combined Headline Theorem (`tcore_exact_rank_separation` & `fmm444_fixed32_min_int_rank_49`):**
   - `R_{ℤ[1/2]}(T_core) ≤ 16`, `¬ HasRank F2 T_core 16`, `¬ HasRank Int T_core 16`, `HasRank Int T_core 17`, `HasRank F2 T_core 17`.
   - Holding `T_A` fixed, `T_444 - T_A` has NO 16-product integer decomposition (even outside `GL_4(ℚ)^3`), and admits an explicit 17-product integer decomposition (`32 + 17 = 49` total).

## Mandatory Verification & Packaging Gates
- Wrap every `lake build --wfail` and `$HOME/.local/bin/leanchecker --fresh` call via:
  `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --pool lean --exec --timeout-seconds 600 -- <cmd>`
- Run `#print axioms` on EVERY headline theorem and save to `deliverable/axiom_audit.txt`: ONLY `[]`, `[propext]`, `[Quot.sound]` allowed (ZERO `sorryAx`, ZERO `Classical.choice`, ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, ZERO custom axioms!).
- Remove `.lake/` from `deliverable/` BEFORE generating `deliverable/SHA256SUMS` (verify `sha256sum -c SHA256SUMS` 100% OK on clean copy + clean `lake build --wfail` + `leanchecker --fresh` RC=0!).
- Verify `apros --dupes --strict` `0/0` (using `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py`) on `deliverable/README.md` and `deliverable/PR_BODY.md`, and verify ZERO host paths (`/home/`, `shahid`), em dashes, or internal IDs inside `deliverable/`.
- Do NOT commit, push, or open any PR — stage cleanly in `deliverable/` and report exact results in `OPUS56_PLAY2_TCORE_LEAN_REPORT.md`!
