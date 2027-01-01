import Ising.Shared.Criticality.MeanField.Ghost
import Ising.Shared.Criticality.MeanField.Claims

/-!
# Mean-field bound for the magnetization: the finite-volume differential inequality

The Duminil-Copin–Tassion differential inequality (their Lemma 2.6) for the free state of a
finite region `Λ ⊆ ℤ³` at coupling `b > 0` in a field `h ≥ 0`, in the form with one number
`U ≥ max_y ⟨σ_y⟩` (notes `IsingNonDFinite_data/evidence/c34_plan/mf_lt/NOTES_mf_lt.txt`, MF1):
if `φ_o(S) = b Σ_{x ∈ S} Σ_{y ∼ x, y ∉ S} ⟨σ_o σ_x⟩_{S,b,0} ≥ 1` for every `S ⊆ Λ` containing
`o`, then

`(1 / b) (1 - ⟨σ_o⟩²) - Σ_x n_ext(x) (⟨σ_o σ_x⟩ - ⟨σ_o⟩ ⟨σ_x⟩)
  ≤ U · Σ_{bonds e} (⟨σ_o σ_e⟩ - ⟨σ_o⟩ ⟨σ_e⟩)`,

where `n_ext(x) = adcsNExt Λ x` is the number of neighbours of `x` outside `Λ` and the sum on
the right is `∂_b ⟨σ_o⟩` (`magMF_hasDerivAt_gibbs_coupling`).

The proof works in the field ghost graph (`MagMFGhost`) with the double-current statements of
`MagMFClaims`: `magMF_sum_R_le` (derivative term and Claim 1) and `magMF_sum_R_ge` (Claim 2,
the hypothesis on `φ`, and the three sums over the cluster of the ghost).
-/

open Finset

namespace Ising3D

/-- **Bonds and ordered neighbour pairs.** Summing `f x y + f y x` over the bonds `{x, y}` of
`Λ` is summing `f x y` over the ordered pairs of neighbouring sites of `Λ`. -/
theorem magMF_sum_bonds_eq_sum_nbrs (Λ : Finset Site) (f : Site → Site → ℝ) :
    ∑ e ∈ bonds Λ, (f e.1 (e.1 + unitVec e.2) + f (e.1 + unitVec e.2) e.1) =
      ∑ x ∈ Λ, ∑ y ∈ bubbleNbrs x ∩ Λ, f x y := by
  have hL : ∀ g : Site → Fin 3 → ℝ, ∑ e ∈ bonds Λ, g e.1 e.2 =
      ∑ d : Fin 3, ∑ x ∈ Λ, if x + unitVec d ∈ Λ then g x d else 0 := by
    intro g
    rw [bonds, Finset.sum_filter, Finset.sum_product_right]
  have hsubinj : ∀ x : Site, Function.Injective fun d : Fin 3 ↦ x - unitVec d := by
    intro x d d' hdd
    have h1 : unitVec d = unitVec d' := sub_right_injective hdd
    exact siteField_add_unitVec_injective x (congrArg (fun v : Site ↦ x + v) h1)
  have hdisj : ∀ x : Site, Disjoint (Finset.univ.image fun d : Fin 3 ↦ x + unitVec d)
      (Finset.univ.image fun d : Fin 3 ↦ x - unitVec d) := by
    intro x
    rw [Finset.disjoint_left]
    intro y hy hy'
    obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨d', -, hd'⟩ := Finset.mem_image.1 hy'
    have h1 : unitVec d + unitVec d' = (0 : Site) := by
      have h2 : x - unitVec d' + unitVec d' = x + unitVec d + unitVec d' := by rw [hd']
      rw [sub_add_cancel, add_assoc] at h2
      exact (left_eq_add.mp h2)
    have h3 := congrFun h1 d
    by_cases hdd : d = d'
    · subst hdd
      simp [unitVec] at h3
    · simp [unitVec, hdd] at h3
  have hR : ∀ x : Site, ∑ y ∈ bubbleNbrs x ∩ Λ, f x y =
      ∑ d : Fin 3, (if x + unitVec d ∈ Λ then f x (x + unitVec d) else 0) +
        ∑ d : Fin 3, (if x - unitVec d ∈ Λ then f x (x - unitVec d) else 0) := by
    intro x
    rw [← Finset.sum_ite_mem, bubbleNbrs, Finset.sum_union (hdisj x),
      Finset.sum_image fun d _ d' _ hdd ↦ siteField_add_unitVec_injective x hdd,
      Finset.sum_image fun d _ d' _ hdd ↦ hsubinj x hdd]
  have hback : ∀ d : Fin 3, ∑ x ∈ Λ, (if x + unitVec d ∈ Λ then f (x + unitVec d) x else 0) =
      ∑ x ∈ Λ, (if x - unitVec d ∈ Λ then f x (x - unitVec d) else 0) := by
    intro d
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_nbij' (fun x ↦ x + unitVec d) (fun y ↦ y - unitVec d) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.2, by rw [add_sub_cancel_right]; exact hx.1⟩
    · intro y hy
      rw [Finset.mem_filter] at hy ⊢
      exact ⟨hy.2, by rw [sub_add_cancel]; exact hy.1⟩
    · intro x _
      exact add_sub_cancel_right x (unitVec d)
    · intro y _
      exact sub_add_cancel y (unitVec d)
    · intro x _
      rw [add_sub_cancel_right]
  rw [Finset.sum_add_distrib, hL fun x d ↦ f x (x + unitVec d),
    hL fun x d ↦ f (x + unitVec d) x, Finset.sum_congr rfl fun x _ ↦ hR x,
    Finset.sum_add_distrib, Finset.sum_comm (s := Λ), Finset.sum_comm (s := Λ),
    Finset.sum_congr rfl fun d _ ↦ hback d]

/-- For `S ⊆ Λ`, the neighbours of `x` outside `S` are those inside `Λ` and outside `S`, and
the `adcsNExt Λ x` neighbours outside `Λ`. -/
theorem magMF_card_nbrs_sdiff {Λ S : Finset Site} (hS : S ⊆ Λ) (x : Site) :
    ((bubbleNbrs x \ S).card : ℝ) =
      (((bubbleNbrs x ∩ Λ) \ S).card : ℝ) + (adcsNExt Λ x : ℝ) := by
  have hunion : bubbleNbrs x \ S = ((bubbleNbrs x ∩ Λ) \ S) ∪ (bubbleNbrs x \ Λ) := by
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hy : y ∈ Λ
      · exact Or.inl ⟨⟨h1, hy⟩, h2⟩
      · exact Or.inr ⟨h1, hy⟩
    · rintro (⟨⟨h1, -⟩, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2⟩
      · exact ⟨h1, fun h ↦ h2 (hS h)⟩
  have hdisj : Disjoint ((bubbleNbrs x ∩ Λ) \ S) (bubbleNbrs x \ Λ) := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    exact (Finset.mem_sdiff.1 hy').2 (Finset.mem_inter.1 (Finset.mem_sdiff.1 hy).1).2
  rw [hunion, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
  rfl

/-- The normalisation step of the differential inequality: dividing
`(1 / b) (Z₀² - Z_o²) - Σ_x n_x c_x ≤ U Σ_e d_e` by `Z₀² > 0`. -/
theorem magMF_dct_algebra {ι κ : Type*} (s : Finset ι) (t : Finset κ) {b U Z₀ Zo : ℝ}
    (hZ : 0 < Z₀) (n c : ι → ℝ) (d : κ → ℝ)
    (h : 1 / b * (Z₀ * Z₀ - Zo * Zo) - ∑ x ∈ s, n x * c x ≤ U * ∑ e ∈ t, d e) :
    1 / b * (1 - (Zo / Z₀) ^ 2) - ∑ x ∈ s, n x * (c x / (Z₀ * Z₀)) ≤
      U * ∑ e ∈ t, d e / (Z₀ * Z₀) := by
  have hD : 0 < Z₀ * Z₀ := mul_pos hZ hZ
  have e1 : ∑ x ∈ s, n x * (c x / (Z₀ * Z₀)) = (∑ x ∈ s, n x * c x) / (Z₀ * Z₀) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ ↦ (mul_div_assoc _ _ _).symm
  have e2 : 1 / b * (1 - (Zo / Z₀) ^ 2) = (1 / b * (Z₀ * Z₀ - Zo * Zo)) / (Z₀ * Z₀) := by
    field_simp
  rw [e1, e2, ← Finset.sum_div, ← mul_div_assoc, ← sub_div]
  exact div_le_div_of_nonneg_right h hD.le

/-- **Upper bound for the sum of the `R(x, y)`** (derivative term and Claim 1). In the field
ghost graph of `Λ`, with `U ≥ ⟨σ_y⟩_{Λ,b,h}` for all `y ∈ Λ`,
`Σ_{x ∈ Λ} Σ_{y ∼ x, y ∈ Λ} R(x, y) ≤ U · Σ_{bonds {x,y}} (Z_{{o,g} Δ {x,y}} Z_∅ - Z_{o,g} Z_{x,y})`
(a sum over the bonds of `Λ`);
each bond term is at least `T(x, y) + T(y, x)` (`magMF_deriv_term_ge`), and
`R(x, y) ≤ ⟨σ_y⟩ T(x, y) ≤ U T(x, y)` (`magMF_claim_one`, `magMF_gibbs_spin_eq`). -/
theorem magMF_sum_R_le {Λ : Finset Site} {g o : Site} (hg : g ∉ Λ) (ho : o ∈ Λ) {b h U : ℝ}
    (hb : 0 ≤ b) (hh : 0 ≤ h)
    (hU : ∀ y ∈ Λ, gibbs Λ (fun _ ↦ b) h (fun S ↦ spin S y) ≤ U) :
    ∑ x ∈ Λ, ∑ y ∈ bubbleNbrs x ∩ Λ,
        magMFR (magMFGhostEdges Λ g) (magMFGhostJ b h g) o g x y ≤
      U * ∑ e ∈ bonds Λ,
        (currentSum (magMFGhostEdges Λ g) (magMFGhostJ b h g)
            (symmDiff ({o, g} : Set Site) {e.1, e.1 + unitVec e.2}) *
          currentSum (magMFGhostEdges Λ g) (magMFGhostJ b h g) ∅ -
        currentSum (magMFGhostEdges Λ g) (magMFGhostJ b h g) {o, g} *
          currentSum (magMFGhostEdges Λ g) (magMFGhostJ b h g) {e.1, e.1 + unitVec e.2}) := by
  have hE := magMFGhostEdges_valid hg
  have hJ : ∀ e ∈ magMFGhostEdges Λ g, 0 ≤ magMFGhostJ b h g e :=
    fun e _ ↦ magMFGhostJ_nonneg hb hh g e
  have hU0 : 0 ≤ U := (magMF_gibbs_spin_nonneg hb hh Λ ho).trans (hU o ho)
  have hZ := currentSum_empty_pos (magMFGhostEdges Λ g) (magMFGhostJ b h g) hJ
  have hne : ∀ x ∈ Λ, x ≠ g := fun x hx hxg ↦ hg (hxg ▸ hx)
  have hpair : ∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y →
      magMFR (magMFGhostEdges Λ g) (magMFGhostJ b h g) o g x y ≤
        U * magMFT (magMFGhostEdges Λ g) (magMFGhostJ b h g) o g x y := by
    intro x hx y hy hxy
    have hc := magMF_claim_one (insert g Λ) (magMFGhostEdges Λ g) hE (magMFGhostJ b h g) hJ
      (Finset.mem_insert_of_mem ho) (Finset.mem_insert_self g Λ) (Finset.mem_insert_of_mem hx)
      (Finset.mem_insert_of_mem hy) (hne o ho) hxy (hne y hy)
    have hT := magMFT_nonneg (magMFGhostEdges Λ g) (magMFGhostJ b h g) hJ o g x y
    have hUy := hU y hy
    rw [magMF_gibbs_spin_eq hg hb hh hy, div_le_iff₀ hZ] at hUy
    have hmul := mul_le_mul_of_nonneg_right hUy hT
    refine le_of_mul_le_mul_right ?_ hZ
    linarith
  rw [← magMF_sum_bonds_eq_sum_nbrs Λ
    (fun x y ↦ magMFR (magMFGhostEdges Λ g) (magMFGhostJ b h g) o g x y), Finset.mul_sum]
  refine Finset.sum_le_sum fun e he ↦ ?_
  obtain ⟨hx, hy⟩ := mem_bonds_iff.1 he
  have hxy : e.1 ≠ e.1 + unitVec e.2 := by
    intro hxy
    have h' := congrFun (left_eq_add.mp hxy) e.2
    simp [unitVec] at h'
  have h1 := hpair e.1 hx _ hy hxy
  have h2 := hpair _ hy e.1 hx hxy.symm
  have h3 := mul_le_mul_of_nonneg_left
    (magMF_deriv_term_ge (magMFGhostEdges Λ g) (fun e he ↦ (hE e he).1) (magMFGhostJ b h g) hJ
      o g e.1 (e.1 + unitVec e.2) hxy) hU0
  linarith

/-- **Lower bound for the sum of the `R(x, y)`** (Claim 2 and the hypothesis `φ ≥ 1`). In the
field ghost graph of `Λ`, if `φ_o(S) ≥ 1` for every `S ⊆ Λ` containing `o`, then
`(1 / b) (Z_∅² - Z_{o,g}²) - Σ_x n_ext(x) (Z_{{o} Δ {x}} Z_∅ - Z_{x,g} Z_{o,g})` is at most
`Σ_{x ∈ Λ} Σ_{y ∼ x, y ∈ Λ} R(x, y)`: bound each `R(x, y)` from below by `magMF_sum_le_R`,
exchange the sums (for fixed `S ∋ o` the sum over `x ∈ S` and the neighbours `y ∈ Λ \ S` of
`x` is `φ_o(S) / b` minus the boundary term, by `magMF_card_nbrs_sdiff` and
`magMF_graphGibbs_induced_eq`), and conclude with `magMF_le_sum_clusterWeight` and
`magMF_sum_corr_le`. -/
theorem magMF_sum_R_ge {Λ : Finset Site} {g o : Site} (hg : g ∉ Λ) (ho : o ∈ Λ) {b h : ℝ}
    (hb : 0 < b) (hh : 0 ≤ h)
    (hφ : ∀ S ⊆ Λ, o ∈ S → 1 ≤ b * ∑ x ∈ S, ∑ _y ∈ bubbleNbrs x \ S,
      gibbs S (fun _ ↦ b) 0 (fun T ↦ spin T o * spin T x)) :
    1 / b * (currentSum (magMFGhostEdges Λ g) (magMFGhostJ b h g) ∅ *
            currentSum (magMFGhostEdges Λ g) (magMFGhostJ b h g) ∅ -
          currentSum (magMFGhostEdges Λ g) (magMFGhostJ b h g) {o, g} *
            currentSum (magMFGhostEdges Λ g) (magMFGhostJ b h g) {o, g}) -
        ∑ x ∈ Λ, (adcsNExt Λ x : ℝ) *
          (currentSum (magMFGhostEdges Λ g) (magMFGhostJ b h g) (symmDiff ({o} : Set Site) {x}) *
              currentSum (magMFGhostEdges Λ g) (magMFGhostJ b h g) ∅ -
            currentSum (magMFGhostEdges Λ g) (magMFGhostJ b h g) {x, g} *
              currentSum (magMFGhostEdges Λ g) (magMFGhostJ b h g) {o, g}) ≤
      ∑ x ∈ Λ, ∑ y ∈ bubbleNbrs x ∩ Λ,
        magMFR (magMFGhostEdges Λ g) (magMFGhostJ b h g) o g x y := by
  have hE := magMFGhostEdges_valid hg
  have hJ : ∀ e ∈ magMFGhostEdges Λ g, 0 ≤ magMFGhostJ b h g e :=
    fun e _ ↦ magMFGhostJ_nonneg hb.le hh g e
  have hne : ∀ x ∈ Λ, x ≠ g := fun x hx hxg ↦ hg (hxg ▸ hx)
  have hΛV : Λ ⊆ insert g Λ := Finset.subset_insert g Λ
  obtain ⟨c, hc⟩ : ∃ c : Finset Site → Site → ℝ, c = fun S x ↦
      graphGibbs S (bubbleInduced (magMFGhostEdges Λ g) S) (magMFGhostJ b h g)
        (fun T ↦ spin T o * spin T x) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Finset Site → ℝ, w = fun S ↦
      magMFClusterWeight (insert g Λ) (magMFGhostEdges Λ g) (magMFGhostJ b h g) g S := ⟨_, rfl⟩
  have hw0 : ∀ S, 0 ≤ w S := fun S ↦ by
    rw [hw]
    exact magMFClusterWeight_nonneg _ _ _ hJ g S
  have h1 : ∀ x ∈ Λ, ∀ y ∈ Λ,
      ∑ S ∈ Λ.powerset with (o ∈ S ∧ x ∈ S ∧ y ∉ S), c S x * w S ≤
        magMFR (magMFGhostEdges Λ g) (magMFGhostJ b h g) o g x y := by
    intro x _ y hy
    rw [hc, hw]
    exact magMF_sum_le_R (insert g Λ) _ hE _ hJ Λ hΛV hg (Finset.mem_insert_of_mem hy)
  have h2 : ∀ x ∈ Λ, ∑ S ∈ Λ.powerset with (o ∈ S ∧ x ∈ S), c S x * w S ≤
      currentSum (magMFGhostEdges Λ g) (magMFGhostJ b h g) (symmDiff ({o} : Set Site) {x}) *
          currentSum (magMFGhostEdges Λ g) (magMFGhostJ b h g) ∅ -
        currentSum (magMFGhostEdges Λ g) (magMFGhostJ b h g) {x, g} *
          currentSum (magMFGhostEdges Λ g) (magMFGhostJ b h g) {o, g} := by
    intro x hx
    rw [hc, hw]
    exact magMF_sum_corr_le (insert g Λ) _ hE _ hJ Λ hΛV hg (hne o ho) (hne x hx)
  have h3 : currentSum (magMFGhostEdges Λ g) (magMFGhostJ b h g) ∅ *
        currentSum (magMFGhostEdges Λ g) (magMFGhostJ b h g) ∅ -
      currentSum (magMFGhostEdges Λ g) (magMFGhostJ b h g) {o, g} *
        currentSum (magMFGhostEdges Λ g) (magMFGhostJ b h g) {o, g} ≤
      ∑ S ∈ Λ.powerset with o ∈ S, w S := by
    rw [hw]
    exact magMF_le_sum_clusterWeight (insert g Λ) _ hE _ hJ Λ hΛV subset_rfl
      (Finset.mem_insert_of_mem ho) (hne o ho)
  -- the contribution of one value `S` of the cluster
  have hS : ∀ S ∈ Λ.powerset,
      (if o ∈ S then 1 / b * w S else 0) -
          ∑ x ∈ Λ, (adcsNExt Λ x : ℝ) * (if o ∈ S ∧ x ∈ S then c S x * w S else 0) ≤
        ∑ x ∈ Λ, ∑ y ∈ bubbleNbrs x ∩ Λ,
          (if o ∈ S ∧ x ∈ S ∧ y ∉ S then c S x * w S else 0) := by
    intro S hSp
    have hSΛ := Finset.mem_powerset.1 hSp
    by_cases hoS : o ∈ S
    · have hin : ∀ x ∈ Λ, ∑ y ∈ bubbleNbrs x ∩ Λ, (if x ∈ S ∧ y ∉ S then c S x * w S else 0) =
          (if x ∈ S then
            (((bubbleNbrs x \ S).card : ℝ) - (adcsNExt Λ x : ℝ)) * (c S x * w S) else 0) := by
        intro x _
        by_cases hxS : x ∈ S
        · simp only [hxS, true_and, ↓reduceIte]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Finset.sdiff_eq_filter,
            magMF_card_nbrs_sdiff hSΛ x]
          ring
        · simp only [hxS, false_and, ↓reduceIte, Finset.sum_const_zero]
      have hphi := hφ S hSΛ hoS
      have hphi' : 1 / b ≤ ∑ x ∈ S, ((bubbleNbrs x \ S).card : ℝ) * c S x := by
        have e : ∑ x ∈ S, ∑ _y ∈ bubbleNbrs x \ S,
            gibbs S (fun _ ↦ b) 0 (fun T ↦ spin T o * spin T x) =
            ∑ x ∈ S, ((bubbleNbrs x \ S).card : ℝ) * c S x := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_const, nsmul_eq_mul, hc]
          exact congrArg _ (magMF_graphGibbs_induced_eq hg hSΛ b h _).symm
        rw [e] at hphi
        rw [div_le_iff₀ hb]
        linarith
      have hsplit : ∑ x ∈ Λ, (if x ∈ S then
            (((bubbleNbrs x \ S).card : ℝ) - (adcsNExt Λ x : ℝ)) * (c S x * w S) else 0) =
          w S * ∑ x ∈ S, ((bubbleNbrs x \ S).card : ℝ) * c S x -
            ∑ x ∈ Λ, (adcsNExt Λ x : ℝ) * (if x ∈ S then c S x * w S else 0) := by
        have e1 : w S * ∑ x ∈ S, ((bubbleNbrs x \ S).card : ℝ) * c S x =
            ∑ x ∈ Λ, if x ∈ S then w S * (((bubbleNbrs x \ S).card : ℝ) * c S x) else 0 := by
          rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hSΛ, Finset.mul_sum]
        rw [e1, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hxS : x ∈ S
        · simp only [hxS, ↓reduceIte]
          ring
        · simp only [hxS, ↓reduceIte]
          ring
      have key : 1 / b * w S -
          ∑ x ∈ Λ, (adcsNExt Λ x : ℝ) * (if x ∈ S then c S x * w S else 0) ≤
          ∑ x ∈ Λ, ∑ y ∈ bubbleNbrs x ∩ Λ, (if x ∈ S ∧ y ∉ S then c S x * w S else 0) := by
        rw [Finset.sum_congr rfl hin, hsplit]
        have hmul := mul_le_mul_of_nonneg_left hphi' (hw0 S)
        linarith
      simpa only [hoS, true_and, ↓reduceIte] using key
    · simp [hoS]
  have hsumS := Finset.sum_le_sum hS
  have hR : ∑ S ∈ Λ.powerset, ∑ x ∈ Λ, ∑ y ∈ bubbleNbrs x ∩ Λ,
        (if o ∈ S ∧ x ∈ S ∧ y ∉ S then c S x * w S else 0) ≤
      ∑ x ∈ Λ, ∑ y ∈ bubbleNbrs x ∩ Λ,
        magMFR (magMFGhostEdges Λ g) (magMFGhostJ b h g) o g x y := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun y hy ↦ ?_
    rw [← Finset.sum_filter]
    exact h1 x hx y (Finset.mem_inter.1 hy).2
  have hLs : ∑ S ∈ Λ.powerset, ((if o ∈ S then 1 / b * w S else 0) -
        ∑ x ∈ Λ, (adcsNExt Λ x : ℝ) * (if o ∈ S ∧ x ∈ S then c S x * w S else 0)) =
      1 / b * ∑ S ∈ Λ.powerset with o ∈ S, w S -
        ∑ x ∈ Λ, (adcsNExt Λ x : ℝ) *
          ∑ S ∈ Λ.powerset with (o ∈ S ∧ x ∈ S), c S x * w S := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.mul_sum, Finset.sum_comm]
    refine congrArg (fun r : ℝ ↦ 1 / b * ∑ S ∈ Λ.powerset with o ∈ S, w S - r)
      (Finset.sum_congr rfl fun x _ ↦ ?_)
    rw [← Finset.mul_sum, Finset.sum_filter]
  rw [hLs] at hsumS
  have hb' : (0 : ℝ) ≤ 1 / b := by positivity
  have hA := mul_le_mul_of_nonneg_left h3 hb'
  have hB : ∑ x ∈ Λ, (adcsNExt Λ x : ℝ) *
        ∑ S ∈ Λ.powerset with (o ∈ S ∧ x ∈ S), c S x * w S ≤
      ∑ x ∈ Λ, (adcsNExt Λ x : ℝ) *
        (currentSum (magMFGhostEdges Λ g) (magMFGhostJ b h g) (symmDiff ({o} : Set Site) {x}) *
            currentSum (magMFGhostEdges Λ g) (magMFGhostJ b h g) ∅ -
          currentSum (magMFGhostEdges Λ g) (magMFGhostJ b h g) {x, g} *
            currentSum (magMFGhostEdges Λ g) (magMFGhostJ b h g) {o, g}) :=
    Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left (h2 x hx) (Nat.cast_nonneg _)
  linarith [hsumS.trans hR]

/-- **The finite-volume differential inequality** (Duminil-Copin–Tassion, with one number
`U ≥ max_y ⟨σ_y⟩`). Let `o ∈ Λ`, `b > 0`, `h ≥ 0`, `U ≥ ⟨σ_y⟩_{Λ,b,h}` for all `y ∈ Λ`, and
`φ_o(S) ≥ 1` for every `S ⊆ Λ` containing `o`. Then
`(1 / b) (1 - ⟨σ_o⟩²) - Σ_x n_ext(x) (⟨σ_o σ_x⟩ - ⟨σ_o⟩ ⟨σ_x⟩) ≤ U Σ_e (⟨σ_o σ_e⟩ - ⟨σ_o⟩ ⟨σ_e⟩)`,
the last sum over the bonds of `Λ` being the derivative of `⟨σ_o⟩` in the coupling. -/
theorem magMF_dct_finite {Λ : Finset Site} {o : Site} (ho : o ∈ Λ) {b h U : ℝ} (hb : 0 < b)
    (hh : 0 ≤ h)
    (hU : ∀ y ∈ Λ, gibbs Λ (fun _ ↦ b) h (fun S ↦ spin S y) ≤ U)
    (hφ : ∀ S ⊆ Λ, o ∈ S → 1 ≤ b * ∑ x ∈ S, ∑ _y ∈ bubbleNbrs x \ S,
      gibbs S (fun _ ↦ b) 0 (fun T ↦ spin T o * spin T x)) :
    1 / b * (1 - gibbs Λ (fun _ ↦ b) h (fun S ↦ spin S o) ^ 2) -
        ∑ x ∈ Λ, (adcsNExt Λ x : ℝ) * (gibbs Λ (fun _ ↦ b) h (fun S ↦ spin S o * spin S x) -
          gibbs Λ (fun _ ↦ b) h (fun S ↦ spin S o) * gibbs Λ (fun _ ↦ b) h (fun S ↦ spin S x)) ≤
      U * ∑ e ∈ bonds Λ, (gibbs Λ (fun _ ↦ b) h (fun S ↦ spin S o * bondSpin e S) -
        gibbs Λ (fun _ ↦ b) h (fun S ↦ spin S o) * gibbs Λ (fun _ ↦ b) h (bondSpin e)) := by
  obtain ⟨g, hg⟩ := Infinite.exists_notMem_finset Λ
  have hJ : ∀ e ∈ magMFGhostEdges Λ g, 0 ≤ magMFGhostJ b h g e :=
    fun e _ ↦ magMFGhostJ_nonneg hb.le hh g e
  have hZ := currentSum_empty_pos (magMFGhostEdges Λ g) (magMFGhostJ b h g) hJ
  have hchain := (magMF_sum_R_ge hg ho hb hh hφ).trans (magMF_sum_R_le hg ho hb.le hh hU)
  have e1 := magMF_gibbs_spin_eq hg hb.le hh ho
  have e2 : ∀ x ∈ Λ, (adcsNExt Λ x : ℝ) *
      (gibbs Λ (fun _ ↦ b) h (fun S ↦ spin S o * spin S x) -
        gibbs Λ (fun _ ↦ b) h (fun S ↦ spin S o) * gibbs Λ (fun _ ↦ b) h (fun S ↦ spin S x)) =
      (adcsNExt Λ x : ℝ) *
        ((currentSum (magMFGhostEdges Λ g) (magMFGhostJ b h g) (symmDiff ({o} : Set Site) {x}) *
            currentSum (magMFGhostEdges Λ g) (magMFGhostJ b h g) ∅ -
          currentSum (magMFGhostEdges Λ g) (magMFGhostJ b h g) {x, g} *
            currentSum (magMFGhostEdges Λ g) (magMFGhostJ b h g) {o, g}) /
          (currentSum (magMFGhostEdges Λ g) (magMFGhostJ b h g) ∅ *
            currentSum (magMFGhostEdges Λ g) (magMFGhostJ b h g) ∅)) := by
    intro x hx
    rw [magMF_gibbs_pair_eq hg hb.le hh ho hx, e1, magMF_gibbs_spin_eq hg hb.le hh hx]
    field_simp
  have e3 : ∀ e ∈ bonds Λ, gibbs Λ (fun _ ↦ b) h (fun S ↦ spin S o * bondSpin e S) -
      gibbs Λ (fun _ ↦ b) h (fun S ↦ spin S o) * gibbs Λ (fun _ ↦ b) h (bondSpin e) =
      (currentSum (magMFGhostEdges Λ g) (magMFGhostJ b h g)
            (symmDiff ({o, g} : Set Site) {e.1, e.1 + unitVec e.2}) *
          currentSum (magMFGhostEdges Λ g) (magMFGhostJ b h g) ∅ -
        currentSum (magMFGhostEdges Λ g) (magMFGhostJ b h g) {o, g} *
          currentSum (magMFGhostEdges Λ g) (magMFGhostJ b h g) {e.1, e.1 + unitVec e.2}) /
        (currentSum (magMFGhostEdges Λ g) (magMFGhostJ b h g) ∅ *
          currentSum (magMFGhostEdges Λ g) (magMFGhostJ b h g) ∅) := by
    intro e he
    obtain ⟨hx, hy⟩ := mem_bonds_iff.1 he
    have hxy : e.1 ≠ e.1 + unitVec e.2 := by
      intro hxy
      have h' := congrFun (left_eq_add.mp hxy) e.2
      simp [unitVec] at h'
    have h3 := magMF_gibbs_triple_eq hg hb.le hh ho hx hy hxy
    have h4 := magMF_gibbs_bond_eq hg hb.le hh hx hy hxy
    have h5 : gibbs Λ (fun _ ↦ b) h (fun S ↦ spin S o * bondSpin e S) =
        gibbs Λ (fun _ ↦ b) h (fun S ↦ spin S o * (spin S e.1 * spin S (e.1 + unitVec e.2))) :=
      rfl
    have h6 : gibbs Λ (fun _ ↦ b) h (bondSpin e) =
        gibbs Λ (fun _ ↦ b) h (fun S ↦ spin S e.1 * spin S (e.1 + unitVec e.2)) := rfl
    rw [h5, h6, h3, h4, e1]
    field_simp
  rw [Finset.sum_congr rfl e2, Finset.sum_congr rfl e3, e1]
  exact magMF_dct_algebra Λ (bonds Λ) hZ _ _ _ hchain

end Ising3D
