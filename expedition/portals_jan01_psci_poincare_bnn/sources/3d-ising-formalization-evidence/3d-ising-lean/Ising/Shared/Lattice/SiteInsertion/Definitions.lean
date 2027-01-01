import Ising.Shared.Pressure.Convergence.PressureBetaDeriv
import Ising.Shared.Foundations.BoxSplit
import Ising.Shared.Lattice.Graphs.LatticeGibbsBridge

/-!
# The zero-field site-insertion identity: definitions (claim SSI-v1 of the upstream package)

Module `siteIns_` (prefix of every declaration). Let `P` be the set of sites lexicographically
below the origin, `P_R = P ∩ [-R, R]³`, and let `a = -e₀`, `b = -e₁`, `c = -e₂` be the three
predecessor neighbours of the origin. With `S_R` the sum of the three pair correlations of
`a, b, c` in the free Ising model on `P_R` and `S = lim S_R`, the module proves

* `ψ(K) = log 2 + 3 log cosh K + log(1 + tanh² K · S(K))` for every `K ≥ 0`
  (`siteIns_identity`, file `SiteInsMain.lean`);
* `φ_R ≤ ψ(K) ≤ φ_R + 3K/(R+1)` with `φ_R = log 2 + 3 log cosh K + log(1 + tanh² K · S_R)`
  (`siteIns_enclosure`);
* the marginal law of the three marked spins is `(1 + r₁₂ s₁s₂ + r₂₃ s₂s₃ + r₃₁ s₃s₁)/8`
  (`siteIns_triple_law`, file `SiteInsLaw.lean`).

This file holds the definitions of the skeleton, the site factor
`q(Γ, y) = 2 cosh^{|N|} K (1 + tanh² K Σ ⟨σσ⟩_Γ)` of the one-site trace, and the elementary
facts about the lexicographic order, the marks and the predecessor regions.
-/

open Filter Topology

namespace Ising3D

noncomputable section

/-- The strict lexicographic order on sites, `x <_lex y`. -/
def siteIns_lexLt (x y : Site) : Prop :=
  x 0 < y 0 ∨ (x 0 = y 0 ∧ (x 1 < y 1 ∨ (x 1 = y 1 ∧ x 2 < y 2)))

/-- The lexicographic order on sites is decidable. -/
instance siteIns_lexLt_decidable (x y : Site) : Decidable (siteIns_lexLt x y) := by
  unfold siteIns_lexLt; infer_instance

/-- The marked predecessor neighbour `-e_i` of the origin. -/
def siteIns_mark (i : Fin 3) : Site := -unitVec i

/-- The finite predecessor region `P_R = {x ∈ [-R, R]³ : x <_lex 0}`. -/
def siteIns_pred (R : ℕ) : Finset Site := (cube R).filter fun x ↦ siteIns_lexLt x 0

/-- The free zero-field pair correlation `⟨σ_{-e_i} σ_{-e_j}⟩` in the region `P_R`. -/
def siteIns_pairCorr (R : ℕ) (K : ℝ) (i j : Fin 3) : ℝ :=
  gibbs (siteIns_pred R) (fun _ ↦ K) 0
    (fun S ↦ ∏ x ∈ ({siteIns_mark i, siteIns_mark j} : Finset Site), spin S x)

/-- `S_R(K) = r₁₂ + r₂₃ + r₃₁`, the sum of the three marked pair correlations in `P_R`. -/
def siteIns_S (R : ℕ) (K : ℝ) : ℝ :=
  siteIns_pairCorr R K 0 1 + siteIns_pairCorr R K 1 2 + siteIns_pairCorr R K 2 0

/-- The limiting pair correlation `r_{ij} = lim_R r_{ij,R}`. -/
def siteIns_pairLim (K : ℝ) (i j : Fin 3) : ℝ :=
  limUnder atTop fun R : ℕ ↦ siteIns_pairCorr R K i j

/-- `S(K) = lim_R S_R(K)`. -/
def siteIns_Sinf (K : ℝ) : ℝ := limUnder atTop fun R : ℕ ↦ siteIns_S R K

/-- The finite-radius site value `φ_R = log 2 + 3 log cosh K + log(1 + tanh² K · S_R)`. -/
def siteIns_phi (R : ℕ) (K : ℝ) : ℝ :=
  Real.log 2 + 3 * Real.log (Real.cosh K) + Real.log (1 + Real.tanh K ^ 2 * siteIns_S R K)

/-- The directions `d` whose predecessor neighbour `y - e_d` of the site `y` lies in `Γ`. -/
def siteIns_nbrs (Γ : Finset Site) (y : Site) : Finset (Fin 3) :=
  Finset.univ.filter fun d : Fin 3 ↦ y - unitVec d ∈ Γ

/-- The site factor of the one-site trace: `q(Γ, y) = 2 cosh^{|N|} K (1 + tanh² K Σ ⟨σσ⟩_Γ)`,
the sum over the unordered pairs of predecessor neighbours of `y` present in `Γ`. It is the
ratio `Z_{Γ ∪ {y}} / Z_Γ` when no successor of `y` lies in `Γ` (`siteIns_insert_ratio`). -/
def siteIns_q (Γ : Finset Site) (y : Site) (K : ℝ) : ℝ :=
  2 * Real.cosh K ^ (siteIns_nbrs Γ y).card *
    (1 + Real.tanh K ^ 2 *
      ∑ p ∈ (siteIns_nbrs Γ y).powersetCard 2,
        gibbs Γ (fun _ ↦ K) 0 (fun S ↦ ∏ x ∈ p.image (fun d ↦ y - unitVec d), spin S x))

/-- The full site factor `Q(s) = 2 cosh³ K (1 + tanh² K · s)` as a function of the correlation
sum `s`; `log Q(S_R) = φ_R`. -/
def siteIns_Q (K s : ℝ) : ℝ := 2 * Real.cosh K ^ 3 * (1 + Real.tanh K ^ 2 * s)

/-- The free zero-field correlation in `Λ` of the marked spins with directions in `p`:
`⟨∏_{d ∈ p} σ_{-e_d}⟩_Λ`. -/
def siteIns_corr (Λ : Finset Site) (K : ℝ) (p : Finset (Fin 3)) : ℝ :=
  gibbs Λ (fun _ ↦ K) 0 (fun S ↦ ∏ x ∈ p.image siteIns_mark, spin S x)

/-- A spin is `1` or `-1`. -/
theorem siteIns_spin_eq_one_or_neg_one (S : Finset Site) (x : Site) :
    spin S x = 1 ∨ spin S x = -1 := by
  unfold spin
  split_ifs <;> simp

/-! ### The lexicographic order -/

/-- The lexicographic order is irreflexive. -/
theorem siteIns_lexLt_irrefl (x : Site) : ¬ siteIns_lexLt x x := by
  unfold siteIns_lexLt
  omega

/-- The lexicographic order is asymmetric. -/
theorem siteIns_lexLt_asymm {x y : Site} (h : siteIns_lexLt x y) : ¬ siteIns_lexLt y x := by
  unfold siteIns_lexLt at *
  omega

/-- The lexicographic order is transitive. -/
theorem siteIns_lexLt_trans {x y z : Site} (h : siteIns_lexLt x y) (h' : siteIns_lexLt y z) :
    siteIns_lexLt x z := by
  unfold siteIns_lexLt at *
  omega

/-- The lexicographic order is total: two distinct sites are comparable. -/
theorem siteIns_lexLt_trichotomy (x y : Site) :
    siteIns_lexLt x y ∨ x = y ∨ siteIns_lexLt y x := by
  by_cases h : x = y
  · exact Or.inr (Or.inl h)
  have hne : x 0 ≠ y 0 ∨ x 1 ≠ y 1 ∨ x 2 ≠ y 2 := by
    by_contra hc
    push Not at hc
    refine h (funext fun i ↦ ?_)
    fin_cases i
    exacts [hc.1, hc.2.1, hc.2.2]
  unfold siteIns_lexLt
  omega

/-- The lexicographic order is translation invariant. -/
theorem siteIns_lexLt_add_right (x y a : Site) :
    siteIns_lexLt (x + a) (y + a) ↔ siteIns_lexLt x y := by
  simp only [siteIns_lexLt, Pi.add_apply]
  omega

/-- `x - y <_lex 0` if and only if `x <_lex y`. -/
theorem siteIns_lexLt_sub_zero (x y : Site) :
    siteIns_lexLt (x - y) 0 ↔ siteIns_lexLt x y := by
  simp only [siteIns_lexLt, Pi.sub_apply, Pi.zero_apply]
  omega

/-- `x <_lex 0` if and only if `x + y <_lex y`. -/
theorem siteIns_lexLt_add_self (x y : Site) :
    siteIns_lexLt (x + y) y ↔ siteIns_lexLt x 0 := by
  simp only [siteIns_lexLt, Pi.add_apply, Pi.zero_apply]
  omega

/-- A successor `y + e_d` lies lexicographically above `y`. -/
theorem siteIns_lexLt_add_unitVec (y : Site) (d : Fin 3) :
    siteIns_lexLt y (y + unitVec d) := by
  fin_cases d <;> simp [siteIns_lexLt, unitVec]

/-- A predecessor `y - e_d` lies lexicographically below `y`. -/
theorem siteIns_lexLt_sub_unitVec (y : Site) (d : Fin 3) :
    siteIns_lexLt (y - unitVec d) y := by
  fin_cases d <;> simp [siteIns_lexLt, unitVec]

/-! ### The marks and the predecessor regions -/

/-- The coordinates of a mark: `(-e_i)_d = -1` if `d = i` and `0` otherwise. -/
theorem siteIns_mark_apply (i d : Fin 3) : siteIns_mark i d = if d = i then -1 else 0 := by
  simp only [siteIns_mark, unitVec, Pi.neg_apply, Pi.single_apply]
  split_ifs <;> simp

/-- `-e_d + y = y - e_d`. -/
theorem siteIns_mark_add (d : Fin 3) (y : Site) : siteIns_mark d + y = y - unitVec d := by
  rw [siteIns_mark, neg_add_eq_sub]

/-- The three marks are distinct. -/
theorem siteIns_mark_injective : Function.Injective siteIns_mark := by
  intro i j h
  have h' := congrFun h i
  rw [siteIns_mark_apply, siteIns_mark_apply] at h'
  by_contra hij
  simp [hij] at h'

/-- Every mark lies lexicographically below the origin. -/
theorem siteIns_mark_lexLt (i : Fin 3) : siteIns_lexLt (siteIns_mark i) 0 := by
  have h := siteIns_lexLt_sub_unitVec 0 i
  rwa [zero_sub] at h

/-- Membership in the predecessor region `P_R`. -/
theorem siteIns_mem_pred {R : ℕ} {x : Site} :
    x ∈ siteIns_pred R ↔ x ∈ cube R ∧ siteIns_lexLt x 0 := by
  simp [siteIns_pred]

/-- For `R ≥ 1` the three marks lie in `P_R`. -/
theorem siteIns_mark_mem_pred {R : ℕ} (hR : 1 ≤ R) (i : Fin 3) :
    siteIns_mark i ∈ siteIns_pred R := by
  refine siteIns_mem_pred.2 ⟨mem_cube_iff_abs_le.2 fun d ↦ ?_, siteIns_mark_lexLt i⟩
  rw [siteIns_mark_apply]
  split_ifs
  · simpa using hR
  · simp

/-- For `R ≥ 1` every set of marks lies in `P_R`. -/
theorem siteIns_image_mark_subset_pred {R : ℕ} (hR : 1 ≤ R) (p : Finset (Fin 3)) :
    p.image siteIns_mark ⊆ siteIns_pred R :=
  Finset.image_subset_iff.2 fun i _ ↦ siteIns_mark_mem_pred hR i

/-- The predecessor regions increase with the radius. -/
theorem siteIns_pred_mono {R R' : ℕ} (h : R ≤ R') : siteIns_pred R ⊆ siteIns_pred R' :=
  Finset.filter_subset_filter _ (cube_subset_cube h)

/-- Every finite set of sites lexicographically below the origin lies in some `P_R`, `R ≥ 1`. -/
theorem siteIns_exists_subset_pred (A : Finset Site) (hA : ∀ x ∈ A, siteIns_lexLt x 0) :
    ∃ R : ℕ, 1 ≤ R ∧ A ⊆ siteIns_pred R := by
  obtain ⟨n, hn⟩ := exists_subset_cube A
  exact ⟨n + 1, Nat.le_add_left 1 n, fun x hx ↦
    siteIns_mem_pred.2 ⟨cube_subset_cube (Nat.le_succ n) (hn hx), hA x hx⟩⟩

/-! ### Correlations of the marks -/

/-- A marked pair correlation is the marked correlation of the pair of directions. -/
theorem siteIns_pairCorr_eq_corr (R : ℕ) (K : ℝ) (i j : Fin 3) :
    siteIns_pairCorr R K i j = siteIns_corr (siteIns_pred R) K {i, j} := by
  simp [siteIns_pairCorr, siteIns_corr, Finset.image_insert]

/-- The two-element sets of directions. -/
theorem siteIns_powersetCard_two_univ :
    (Finset.univ : Finset (Fin 3)).powersetCard 2 = {{0, 1}, {1, 2}, {2, 0}} := by
  decide

/-- A sum over the two-element sets of directions has three terms. -/
theorem siteIns_sum_pairs (f : Finset (Fin 3) → ℝ) :
    ∑ p ∈ (Finset.univ : Finset (Fin 3)).powersetCard 2, f p =
      f {0, 1} + f {1, 2} + f {2, 0} := by
  rw [siteIns_powersetCard_two_univ, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- `S_R` is the sum of the marked correlations over the two-element sets of directions. -/
theorem siteIns_S_eq_sum (R : ℕ) (K : ℝ) :
    siteIns_S R K =
      ∑ p ∈ (Finset.univ : Finset (Fin 3)).powersetCard 2, siteIns_corr (siteIns_pred R) K p := by
  rw [siteIns_sum_pairs, siteIns_S, siteIns_pairCorr_eq_corr, siteIns_pairCorr_eq_corr,
    siteIns_pairCorr_eq_corr]

/-- The correlation of the predecessor neighbours of `y` with directions in `p`, in the region
`Γ`, is the marked correlation in the translated region `Γ - y`. -/
theorem siteIns_gibbs_image_eq_corr (Γ : Finset Site) (y : Site) (K : ℝ) (p : Finset (Fin 3)) :
    gibbs Γ (fun _ ↦ K) 0 (fun S ↦ ∏ x ∈ p.image (fun d ↦ y - unitVec d), spin S x) =
      siteIns_corr (Γ.image (· - y)) K p := by
  have h1 : p.image (fun d ↦ y - unitVec d) = (p.image siteIns_mark).image (· + y) := by
    rw [Finset.image_image]
    refine Finset.image_congr fun d _ ↦ ?_
    simp only [Function.comp_apply, siteIns_mark_add]
  have h2 : (Γ.image (· - y)).image (· + y) = Γ := by
    rw [Finset.image_image]
    convert Finset.image_id (s := Γ)
    funext x
    simp
  rw [siteIns_corr, ← gibbs_image_add (Γ.image (· - y)) K (p.image siteIns_mark) y, h1, h2]

/-- The site factor in terms of marked correlations of the translated region. -/
theorem siteIns_q_eq (Γ : Finset Site) (y : Site) (K : ℝ) :
    siteIns_q Γ y K = 2 * Real.cosh K ^ (siteIns_nbrs Γ y).card *
      (1 + Real.tanh K ^ 2 *
        ∑ p ∈ (siteIns_nbrs Γ y).powersetCard 2, siteIns_corr (Γ.image (· - y)) K p) := by
  simp only [siteIns_q, siteIns_gibbs_image_eq_corr]

end

end Ising3D
