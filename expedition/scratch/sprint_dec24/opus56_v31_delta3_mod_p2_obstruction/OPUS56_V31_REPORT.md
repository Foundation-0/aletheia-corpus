# OPUS56 V31 report: Δ = 3 mod-p² lifting, exact classification and obstruction

Deliverable: `deliverable/` (Lean library `lean/Delta3Lifting/`, Python `src/verify_delta3.py`, output `data/verify_output.txt`, `README.md`, `.gitignore`, `SHA256SUMS`).

## Answers

**1. Exact locus, any prime p, any dimensions (Lean-proved).**
L₃(p) = σ₃ ∪ (Tan + σ₁) ∪ C₁ ∪ C₂ ∪ C₃, where C₃ = { u⊗v⊗z + (a₁⊗v + u⊗b₁)⊗w₁ + (a₂⊗v + u⊗b₂)⊗w₂ } and C₁, C₂ are the same shape with the free mode moved.
- Branch A (all three ≡ 0 mod p) gives σ₃.
- Branch B (exactly one ≡ 0 mod p) gives Tan + σ₁. Lean reduces it to the earlier Δ = 2 theorem.
- Branch C (none ≡ 0 mod p): the rigidity lemma makes two modes collinear. Write u_s = l_s·u + p·a_s and v_s = m_s·v + p·b_s. The mode-3 vector Σ l_s m_s w_s is ≡ 0, which eliminates w₃ mod p. The residue is then L-shaped: zero on the block i ≥ 1, j ≥ 1 in an adapted basis, with the off-corner part in a ≤ 2-dimensional W.

**Branch C verdict: it gives genuinely new residues, for p = 2 and p = 3.** It is not contained in Branch A ∪ B.
- Witness: ALG = e₀₀₀ + e₁₀₁ + e₀₁₁ + e₂₀₂ + e₀₂₂, the structure tensor of F[x,y]/(x,y)². Its rank is 5 by Alder–Strassen.
- ALG ∈ C₃ and is reachable for every p. This is Lean-proved (`ALG_reach3`).
- ALG ∉ σ₃ and ALG ∉ Tan + σ₁ for every prime p. This is Lean-proved (`ALG_not_sigma3`, `ALG_not_tanP1`, `branchC_genuinely_new`) and also checked in Python over F₂ and F₃.
- Lean proof: write the mode-1 slices I, E₀₁, E₀₂ as combinations of P, Q, R with rank P, R ≤ 1 and rank Q ≤ 2. The adjugate of the coefficient matrix gives c₀₀² ≡ c₂₀² ≡ c₁₀³ ≡ 0, so det ≡ 0 and then every adjugate entry ≡ 0. The slice minor 1 then expands into adjugate entries and would be ≡ 0.
- Census counts of C ∖ (σ₃ ∪ B): 7,056 tensors at 2×3×3 over F₂ and 296,352 at 3×3×3 over F₂.

**2. Obstruction (Lean-proved): Strassen's adjugate commutator.** K(E) = T₁·adj(T₀)·T₂ − T₂·adj(T₀)·T₁ on the mode-3 slices.
- K ≡ 0 mod p on all of Reach3 (`delta3_obstruction_sound`).
- Proof: each family factors as Tₖ = A·Nₖ·B. Here N₁·adj(N₀)·N₂ is symmetric in 1 ↔ 2: the Nₖ are diagonal, a commuting block family, or symmetric L-shaped. Then adj(XY) = adj(Y)·adj(X) and X·adj(X) = det(X)·I finish it.

**Explicit obstructed witness, every prime p (Lean-proved).** STR has mode-3 slices I, E₀₁ and E₁₀.
- Each flattening has a 3×3 minor equal to 1, so μ = (3,3,3) over every F_p.
- K(STR) = E₀₀ − E₁₁.
- So STR ∉ L₃(p) and Δ ≥ 4 for all p, including mod 4 and mod 9.
- Python confirms this independently for p = 2, 3: STR is not in σ₃, B, C₁, C₂ or C₃.

**Smallest size (Python census).**
- 2×2×2 and 2×2×3 are fully reachable over F₂ and F₃.
- Over F₂, 2×3×3 is the first size with excluded tensors: 57,456 of 262,144, all with μ ≤ (2,3,3). Strassen cannot detect these. They are rank phenomena of the small field.
- For 3×3×3 over F₂, |L₃| = 5,897,984 of 2²⁷. Of the excluded tensors, 127,113,168 have μ exactly (3,3,3).
- Not run: the 2×3×3 census over F₃.

**FMM seeds.** The seeds directory holds 4×4×4 and 4×4×5 flip-graph schemes (`*.fac`). They were not opened or tested; the Strassen witness above is 3×3×3. Not done.

## Lean (`Init` only, v4.37.1, `packages = []`)

| Theorem | Content |
|---|---|
| `rank1_sum3_zero_implies_two_modes_collinear` | rigidity lemma mod any prime, any index types |
| `delta3_mod_p2_iff_branch_classification` | Reach3 p E ⟺ Sigma3 ∨ TanP1 ∨ CFam1 ∨ CFam2 ∨ CFam3 |
| `L3_of_reach3`, `reach3_of_L3`, `branchAB`, `branchC`, `cfam3_of_collinear` | the two directions and the branch reductions |
| `strassenK_factor`, `strassenK_L3`, `delta3_obstruction_sound` | the obstruction and its soundness on all of Reach3 |
| `strassenK_STR`, `STR_flattening_minors`, `STR_not_reach3`, `STR_not_reach3_mod4`, `STR_not_reach3_mod9` | the witness |
| `ALG_reach3`, `ALG_not_three_slices`, `ALG_not_sigma3`, `ALG_not_tanP1`, `branchC_genuinely_new` | Branch C witness reachable for every p and outside σ₃ ∪ (Tan + σ₁) |
| `delta2_mod_p2_iff_secant_or_tangent` | Δ = 2 base, copied from V29 and renamed |

**Axioms** (from `PrintAxioms.lean`):
- Every headline theorem depends on `[propext, Classical.choice, Quot.sound]`.
- `strassenK_STR` and `STR_flattening_minors` depend on `[propext]` only. That is a subset of the allowed set, but literally neither `[]` nor the full triple.
- There is no `sorry`, `admit`, `axiom`, `native_decide` or `unsafe` (grep-clean).

**Build and checker:**
- `lake build --wfail` exits 0.
- `lake env leanchecker --fresh -v Delta3Lifting` exits 0, about 46 s.
- Both were re-run from an empty `.lake` on a copy that is identical to `deliverable/lean` (`diff -r` clean).

**Not formalised in Lean:** the census counts (Python only).

## Python

`src/verify_delta3.py` (stdlib only, no shared code with Lean, no bare `assert`):
- Exits 0 with `SUMMARY: 0 check(s) failed`.
- Stdout is byte-identical under `-I -B`, `-I -O -B` and `-I -B -W error`; all three exit 0.
- Rigidity: 0 violations over 2×2×2 and 2×2×3 (F₂, F₃) and 3×3×3 (F₂).
- Random lifts: 1,500 per branch at p = 2 and 400 per branch at p = 3. All land in L₃.

## Packaging

- `deliverable/` has no `.lake/`, `__pycache__/` or binaries, and `.gitignore` covers both.
- README passes `verify_apros_gate.py --dupes --strict` with 0 failures and 0 warnings.
- `sha256sum -c SHA256SUMS`: 19/19 OK.
- SHA-256 of `SHA256SUMS`: `787b6a4dc9fdfef27b6190064fea394bea45741a344f6db349d2ebbebdae0445`.
