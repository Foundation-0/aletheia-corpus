import Ising.Shared.Lattice.Currents.SwitchingLemma

/-!
# The switching identities: statements C68 and C69 of `Challenge_full.lean`
-/

open Filter Topology

namespace Ising3D

namespace SwitchingAux

open Finset

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
/-- The six distinctness facts encoded by `[a, b, c, d].Nodup`. -/
theorem ne_of_nodup {a b c d : V} (hdist : [a, b, c, d].Nodup) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil] at hdist
  tauto

/-- A double-current weight vanishes as soon as `Z_A Z_B = 0`. -/
theorem weight_eq_zero (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hJ : ∀ e ∈ E, 0 ≤ J e)
    (A B : Set V) (P : SimpleGraph V → Prop) (h : currentSum E J A * currentSum E J B = 0) :
    doubleCurrentWeight E J A B P = 0 := by
  have hnn : ∀ q : (E → ℕ) × (E → ℕ), 0 ≤ currentWeight E J q.1 * currentWeight E J q.2 :=
    fun q ↦ mul_nonneg (currentWeight_nonneg E J hJ q.1) (currentWeight_nonneg E J hJ q.2)
  have hle : doubleCurrentWeight E J A B P ≤ doubleCurrentWeight E J A B fun _ ↦ True := by
    unfold doubleCurrentWeight
    refine Summable.tsum_le_tsum (fun p ↦ ?_) (summable_doubleCurrent E J hJ _)
      (summable_doubleCurrent E J hJ _)
    exact Set.indicator_le_indicator_of_subset (fun q hq ↦ by exact ⟨hq.1, hq.2.1, trivial⟩) hnn p
  rw [doubleCurrentWeight_true E J hJ, h] at hle
  exact le_antisymm hle (tsum_nonneg fun p ↦ Set.indicator_nonneg (fun q _ ↦ hnn q) p)

/-- Additivity of the double-current weight in the event, when `P` splits into two mutually
exclusive alternatives on every pair of currents with the prescribed sources. -/
theorem weight_add (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hJ : ∀ e ∈ E, 0 ≤ J e)
    (A B : Set V) (P P₁ P₂ : SimpleGraph V → Prop)
    (h : ∀ n₁ n₂ : E → ℕ, currentSources E n₁ = A → currentSources E n₂ = B →
      (P (currentGraph E (n₁ + n₂)) ↔
        P₁ (currentGraph E (n₁ + n₂)) ∨ P₂ (currentGraph E (n₁ + n₂))) ∧
      ¬ (P₁ (currentGraph E (n₁ + n₂)) ∧ P₂ (currentGraph E (n₁ + n₂)))) :
    doubleCurrentWeight E J A B P =
      doubleCurrentWeight E J A B P₁ + doubleCurrentWeight E J A B P₂ := by
  unfold doubleCurrentWeight
  rw [← (summable_doubleCurrent E J hJ _).tsum_add (summable_doubleCurrent E J hJ _)]
  refine tsum_congr fun p ↦ ?_
  classical
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  by_cases hA : currentSources E p.1 = A
  · by_cases hB : currentSources E p.2 = B
    · obtain ⟨h1, h2⟩ := h p.1 p.2 hA hB
      by_cases hP₁ : P₁ (currentGraph E (p.1 + p.2)) <;>
        by_cases hP₂ : P₂ (currentGraph E (p.1 + p.2)) <;> simp_all
    · simp [hB]
  · simp [hA]

/-- The number of points of a four-point finset satisfying a predicate, as a sum of
indicators. -/
theorem card_filter_four (p : V → Prop) [DecidablePred p] {a b c d : V}
    (hdist : [a, b, c, d].Nodup) :
    #{v ∈ ({a, b, c, d} : Finset V) | p v} =
      (if p a then 1 else 0) + (if p b then 1 else 0) + (if p c then 1 else 0) +
        (if p d then 1 else 0) := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := ne_of_nodup hdist
  rw [card_filter, sum_insert (by simp [hab, hac, had]), sum_insert (by simp [hbc, hbd]),
    sum_insert (by simp [hcd]), sum_singleton]
  ring

open Classical in
/-- The four-point parity argument: if every component of `G` contains an even number of the
points `a, b, c, d`, then `c ↮ d` holds exactly when `a ↮ b` and `b` is joined to `d` or to `c`,
and these two alternatives exclude each other. -/
theorem reach_four (G : SimpleGraph V) {a b c d : V} (hdist : [a, b, c, d].Nodup)
    (h : ∀ x, Even #{v ∈ ({a, b, c, d} : Finset V) | G.Reachable x v}) :
    (¬ G.Reachable c d ↔ (¬ G.Reachable a b ∧ G.Reachable b d) ∨
        (¬ G.Reachable a b ∧ G.Reachable b c)) ∧
      ¬ ((¬ G.Reachable a b ∧ G.Reachable b d) ∧ (¬ G.Reachable a b ∧ G.Reachable b c)) := by
  have hb := h b
  have hc := h c
  have hd := h d
  rw [card_filter_four _ hdist, Nat.even_iff] at hb hc hd
  refine ⟨⟨fun hcd ↦ ?_, ?_⟩, ?_⟩
  · by_cases hca : G.Reachable c a
    · have hcb : ¬ G.Reachable c b := by
        intro hcb
        simp [hca, hcb, hcd] at hc
      refine Or.inl ⟨fun hab ↦ hcb (hca.trans hab), ?_⟩
      by_contra hbd
      have hda : ¬ G.Reachable d a := fun hda ↦ hcd (hca.trans hda.symm)
      have hdb : ¬ G.Reachable d b := fun hdb ↦ hbd hdb.symm
      have hdc : ¬ G.Reachable d c := fun hdc ↦ hcd hdc.symm
      simp [hda, hdb, hdc] at hd
    · have hcb : G.Reachable c b := by
        by_contra hcb
        simp [hca, hcb, hcd] at hc
      exact Or.inr ⟨fun hab ↦ hca (hcb.trans hab.symm), hcb.symm⟩
  · rintro (⟨hab, hbd⟩ | ⟨hab, hbc⟩) hcd
    · have hba : ¬ G.Reachable b a := fun hba ↦ hab hba.symm
      have hbc : G.Reachable b c := hbd.trans hcd.symm
      simp [hba, hbc, hbd] at hb
    · have hba : ¬ G.Reachable b a := fun hba ↦ hab hba.symm
      have hbd : G.Reachable b d := hbc.trans hcd
      simp [hba, hbc, hbd] at hb
  · rintro ⟨⟨hab, hbd⟩, -, hbc⟩
    have hba : ¬ G.Reachable b a := fun hba ↦ hab hba.symm
    simp [hba, hbc, hbd] at hb

/-- `⟨σ_x σ_y⟩ = Z_{xy} / Z_∅` for two distinct vertices. -/
theorem gibbs_two (Vs : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (hJ : ∀ e ∈ E, 0 ≤ J e) {x y : V}
    (hxy : x ≠ y) (hx : x ∈ Vs) (hy : y ∈ Vs) :
    graphGibbs Vs E J (fun S ↦ spin S x * spin S y) =
      currentSum E J {x, y} / currentSum E J ∅ := by
  have hf : (fun S ↦ spin S x * spin S y) = fun S ↦ ∏ v ∈ ({x, y} : Finset V), spin S v := by
    funext S
    rw [prod_insert (by simpa using hxy), prod_singleton]
  rw [hf, graphGibbs_prod_spin_eq Vs E J hE hJ _ (by simp [insert_subset_iff, hx, hy])]
  simp only [coe_insert, coe_singleton]

/-- `⟨σ_a σ_b σ_c σ_d⟩ = Z_{abcd} / Z_∅` for four distinct vertices. -/
theorem gibbs_four (Vs : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (hJ : ∀ e ∈ E, 0 ≤ J e) {a b c d : V}
    (hdist : [a, b, c, d].Nodup) (ha : a ∈ Vs) (hb : b ∈ Vs) (hc : c ∈ Vs) (hd : d ∈ Vs) :
    graphGibbs Vs E J (fun S ↦ spin S a * spin S b * (spin S c * spin S d)) =
      currentSum E J {a, b, c, d} / currentSum E J ∅ := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := ne_of_nodup hdist
  have hf : (fun S ↦ spin S a * spin S b * (spin S c * spin S d)) =
      fun S ↦ ∏ v ∈ ({a, b, c, d} : Finset V), spin S v := by
    funext S
    rw [prod_insert (by simp [hab, hac, had]), prod_insert (by simp [hbc, hbd]),
      prod_insert (by simp [hcd]), prod_singleton]
    ring
  rw [hf, graphGibbs_prod_spin_eq Vs E J hE hJ _
    (by simp [insert_subset_iff, ha, hb, hc, hd])]
  simp only [coe_insert, coe_singleton]

/-- The covariance `C(ab, cd)` equals `Σ_{∂n₁ = abcd, ∂n₂ = ∅} w(n₁) w(n₂) 1[c ↮ d] / Z_∅²`. -/
theorem covariance_eq (Vs : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (hJ : ∀ e ∈ E, 0 ≤ J e)
    {a b c d : V} (hab : s(a, b) ∈ E) (hcd : s(c, d) ∈ E) (hdist : [a, b, c, d].Nodup) :
    graphGibbs Vs E J (fun S ↦ spin S a * spin S b * (spin S c * spin S d)) -
        graphGibbs Vs E J (fun S ↦ spin S a * spin S b) *
          graphGibbs Vs E J (fun S ↦ spin S c * spin S d) =
      doubleCurrentWeight E J {a, b, c, d} ∅ (fun G ↦ ¬ G.Reachable c d) /
        (currentSum E J ∅ * currentSum E J ∅) := by
  obtain ⟨hab', hac, had, hbc, hbd, hcd'⟩ := ne_of_nodup hdist
  have hE' : ∀ e ∈ E, ¬ e.IsDiag := fun e he ↦ (hE e he).1
  have ha := (hE _ hab).2 a (Sym2.mem_mk_left a b)
  have hb := (hE _ hab).2 b (Sym2.mem_mk_right a b)
  have hc := (hE _ hcd).2 c (Sym2.mem_mk_left c d)
  have hd := (hE _ hcd).2 d (Sym2.mem_mk_right c d)
  have hQ : symmDiff ({a, b} : Set V) {c, d} = {a, b, c, d} := by
    ext v
    simp only [Set.mem_symmDiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    aesop
  have hsw := doubleCurrentWeight_switch E J hE' hJ {a, b} c d hcd' fun _ ↦ True
  rw [doubleCurrentWeight_true E J hJ, hQ] at hsw
  have hsplit := weight_add E J hJ {a, b, c, d} ∅ (fun _ ↦ True)
    (fun G ↦ True ∧ G.Reachable c d) (fun G ↦ ¬ G.Reachable c d)
    (fun _ _ _ _ ↦ ⟨by tauto, by tauto⟩)
  rw [doubleCurrentWeight_true E J hJ, ← hsw] at hsplit
  rw [gibbs_four Vs E J hE hJ hdist ha hb hc hd, gibbs_two Vs E J hE hJ hab' ha hb,
    gibbs_two Vs E J hE hJ hcd' hc hd]
  have h0 := (currentSum_empty_pos E J hJ).ne'
  field_simp
  linear_combination hsplit

/-- `(X / Z) (Y / Z) (M / (X Y)) = M / Z²`, provided `M` vanishes whenever `X Y` does. -/
theorem mul_div_aux (X Y M Z : ℝ) (hZ : Z ≠ 0) (hM : X * Y = 0 → M = 0) :
    X / Z * (Y / Z) * (M / (X * Y)) = M / (Z * Z) := by
  rcases eq_or_ne (X * Y) 0 with h | h
  · rw [hM h, h]
    simp
  · field_simp
    exact mul_div_cancel_left₀ M h

end SwitchingAux

open SwitchingAux

/-- **C68** (switching identity, form (I)): on a finite graph with couplings `J ≥ 0`, for two
bonds `ab` and `cd` with four distinct ends, the covariance
`C(ab, cd) = ⟨σ_a σ_b σ_c σ_d⟩ - ⟨σ_a σ_b⟩⟨σ_c σ_d⟩` equals
`⟨σ_a σ_b σ_c σ_d⟩ · P^{abcd,∅}[c ↮ d]`. -/
theorem switching_identity_I {V : Type*} [DecidableEq V] (Vs : Finset V)
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (hJ : ∀ e ∈ E, 0 ≤ J e)
    (a b c d : V) (hab : s(a, b) ∈ E) (hcd : s(c, d) ∈ E) (hdist : [a, b, c, d].Nodup) :
    graphGibbs Vs E J (fun S ↦ spin S a * spin S b * (spin S c * spin S d)) -
        graphGibbs Vs E J (fun S ↦ spin S a * spin S b) *
          graphGibbs Vs E J (fun S ↦ spin S c * spin S d) =
      graphGibbs Vs E J (fun S ↦ spin S a * spin S b * (spin S c * spin S d)) *
        doubleCurrentProb E J {a, b, c, d} ∅ (fun G ↦ ¬ G.Reachable c d) := by
  have ha := (hE _ hab).2 a (Sym2.mem_mk_left a b)
  have hb := (hE _ hab).2 b (Sym2.mem_mk_right a b)
  have hc := (hE _ hcd).2 c (Sym2.mem_mk_left c d)
  have hd := (hE _ hcd).2 d (Sym2.mem_mk_right c d)
  rw [covariance_eq Vs E J hE hJ hab hcd hdist, gibbs_four Vs E J hE hJ hdist ha hb hc hd,
    doubleCurrentProb, doubleCurrentWeight_true E J hJ]
  have h0 := (currentSum_empty_pos E J hJ).ne'
  rcases eq_or_ne (currentSum E J {a, b, c, d}) 0 with hQ | hQ
  · rw [weight_eq_zero E J hJ _ _ _ (by rw [hQ, zero_mul])]
    simp
  · field_simp

/-- **C69** (switching identity, form (II)): in the same setting, with `G(x, y) = ⟨σ_x σ_y⟩`,
`C(ab, cd) = G(a,c) G(b,d) P^{ac,bd}[a ↮ b] + G(a,d) G(b,c) P^{ad,bc}[a ↮ b]`. -/
theorem switching_identity_II {V : Type*} [DecidableEq V] (Vs : Finset V)
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (hJ : ∀ e ∈ E, 0 ≤ J e)
    (a b c d : V) (hab : s(a, b) ∈ E) (hcd : s(c, d) ∈ E) (hdist : [a, b, c, d].Nodup) :
    graphGibbs Vs E J (fun S ↦ spin S a * spin S b * (spin S c * spin S d)) -
        graphGibbs Vs E J (fun S ↦ spin S a * spin S b) *
          graphGibbs Vs E J (fun S ↦ spin S c * spin S d) =
      graphGibbs Vs E J (fun S ↦ spin S a * spin S c) *
          graphGibbs Vs E J (fun S ↦ spin S b * spin S d) *
          doubleCurrentProb E J {a, c} {b, d} (fun G ↦ ¬ G.Reachable a b) +
        graphGibbs Vs E J (fun S ↦ spin S a * spin S d) *
          graphGibbs Vs E J (fun S ↦ spin S b * spin S c) *
          doubleCurrentProb E J {a, d} {b, c} (fun G ↦ ¬ G.Reachable a b) := by
  obtain ⟨hab', hac, had, hbc, hbd, hcd'⟩ := ne_of_nodup hdist
  have hE' : ∀ e ∈ E, ¬ e.IsDiag := fun e he ↦ (hE e he).1
  have ha := (hE _ hab).2 a (Sym2.mem_mk_left a b)
  have hb := (hE _ hab).2 b (Sym2.mem_mk_right a b)
  have hc := (hE _ hcd).2 c (Sym2.mem_mk_left c d)
  have hd := (hE _ hcd).2 d (Sym2.mem_mk_right c d)
  have h0 := (currentSum_empty_pos E J hJ).ne'
  have hQ₁ : symmDiff ({a, c} : Set V) {b, d} = {a, b, c, d} := by
    ext v
    simp only [Set.mem_symmDiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    aesop
  have hQ₂ : symmDiff ({a, d} : Set V) {b, c} = {a, b, c, d} := by
    ext v
    simp only [Set.mem_symmDiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    aesop
  have hM₁ := doubleCurrentWeight_switch E J hE' hJ {a, c} b d hbd fun G ↦ ¬ G.Reachable a b
  have hM₂ := doubleCurrentWeight_switch E J hE' hJ {a, d} b c hbc fun G ↦ ¬ G.Reachable a b
  rw [hQ₁] at hM₁
  rw [hQ₂] at hM₂
  have hsplit := weight_add E J hJ {a, b, c, d} ∅ (fun G ↦ ¬ G.Reachable c d)
    (fun G ↦ ¬ G.Reachable a b ∧ G.Reachable b d) (fun G ↦ ¬ G.Reachable a b ∧ G.Reachable b c)
    fun n₁ n₂ h₁ h₂ ↦ reach_four _ hdist fun x ↦
      even_card_sources_reachable E hE' (n₁ + n₂) {a, b, c, d}
        (by simp [currentSources_add, h₁, h₂]) x
  rw [covariance_eq Vs E J hE hJ hab hcd hdist, gibbs_two Vs E J hE hJ hac ha hc,
    gibbs_two Vs E J hE hJ hbd hb hd, gibbs_two Vs E J hE hJ had ha hd,
    gibbs_two Vs E J hE hJ hbc hb hc, doubleCurrentProb, doubleCurrentProb,
    doubleCurrentWeight_true E J hJ, doubleCurrentWeight_true E J hJ,
    mul_div_aux _ _ _ _ h0 fun h ↦ weight_eq_zero E J hJ _ _ _ h,
    mul_div_aux _ _ _ _ h0 fun h ↦ weight_eq_zero E J hJ _ _ _ h, ← add_div, hM₁, hM₂, hsplit]

end Ising3D
