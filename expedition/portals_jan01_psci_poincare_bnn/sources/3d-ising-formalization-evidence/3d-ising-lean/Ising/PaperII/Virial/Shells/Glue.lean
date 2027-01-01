import Ising.PaperII.Virial.Shells.ActLocal

set_option autoImplicit false

/-!
# The virial shell identity and the central-inversion join, part 4 of 9: `VirSGlue`

Statements designed on 17 December 2026 for the order-34 pipeline of the hand-off repository
(lemmas L1 and L6 of the research note `report/supporting/numerics_2026_12_17`); the plan is in the
evidence folder `paper2_2026_12_17/design_virial`. Conventions (from the first part):
see `VirSFix`.
-/

open Polynomial

namespace Ising3D

noncomputable section

/-! ### Gluing (L1.8, L1.9) and activity locality (L1.r) -/

section glue

variable {W : Type*} [DecidableEq W] {R : Type*} [CommRing R] [Algebra ℚ R]

omit [DecidableEq W] in
/-- `log (f g) = log f + log g` for power series with constant term one. -/
private theorem virS_aux_glue_logOf_mul (f g : PowerSeries R)
    (hf : PowerSeries.constantCoeff f = 1) (hg : PowerSeries.constantCoeff g = 1) :
    PowerSeries.logOf (f * g) = PowerSeries.logOf f + PowerSeries.logOf g := by
  simpa only [PowerSeries.logOf_eq] using p2J_log_mul (σ := Unit) f g hf hg

omit [DecidableEq W] [Algebra ℚ R] in
/-- Cancellation of a factor with constant term one. -/
private theorem virS_aux_glue_cancel (a b c : PowerSeries R)
    (hc : PowerSeries.constantCoeff c = 1) (h : a * c = b * c) : a = b := by
  have hc' : PowerSeries.constantCoeff c = ((1 : Rˣ) : R) := by rw [hc, Units.val_one]
  have h1 := congrArg (· * PowerSeries.invOfUnit c 1) h
  simp only [mul_assoc, PowerSeries.mul_invOfUnit c 1 hc', mul_one] at h1
  exact h1

omit [Algebra ℚ R] in
/-- A sum over the subsets of a disjoint union, as an iterated sum. -/
private theorem virS_aux_glue_sum_powerset_union {M : Type*} [AddCommMonoid M]
    (X Y : Finset W) (hd : Disjoint X Y) (f : Finset W → M) :
    ∑ H ∈ (X ∪ Y).powerset, f H = ∑ S ∈ X.powerset, ∑ T ∈ Y.powerset, f (S ∪ T) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p ↦ p.1 ∪ p.2) (fun H ↦ (H ∩ X, H ∩ Y)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_powerset] at hp ⊢
    exact Finset.union_subset_union hp.1 hp.2
  · intro H _
    simp only [Finset.mem_product, Finset.mem_powerset]
    exact ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_powerset] at hp
    have e₁ : (p.1 ∪ p.2) ∩ X = p.1 := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp.1,
        Finset.disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left hp.2), Finset.union_empty]
    have e₂ : (p.1 ∪ p.2) ∩ Y = p.2 := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp.2,
        Finset.disjoint_iff_inter_eq_empty.mp (hd.mono_left hp.1), Finset.empty_union]
    simp [e₁, e₂]
  · intro H hH
    simp only [Finset.mem_powerset] at hH
    simp only
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hH]
  · intro _ _
    rfl

omit [Algebra ℚ R] in
/-- **Product rule.** If the weight factorises across a disjoint union, so does `Q`. -/
private theorem virS_aux_glue_Q_union {A : Type*} [CommRing A] [Algebra R A]
    (ω ω₁ ω₂ : Finset W → R) (B₁ B₂ : Finset W) (hd : Disjoint B₁ B₂)
    (h : ∀ S ⊆ B₁ ∪ B₂, ω S = ω₁ (S ∩ B₁) * ω₂ (S ∩ B₂)) (z : W → A) :
    virS_Q ω (B₁ ∪ B₂) z = virS_Q ω₁ B₁ z * virS_Q ω₂ B₂ z := by
  unfold virS_Q
  rw [virS_aux_glue_sum_powerset_union B₁ B₂ hd, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ Finset.sum_congr rfl fun T hT ↦ ?_
  rw [Finset.mem_powerset] at hS hT
  have e₁ : (S ∪ T) ∩ B₁ = S := by
    rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hS,
      Finset.disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left hT), Finset.union_empty]
  have e₂ : (S ∪ T) ∩ B₂ = T := by
    rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hT,
      Finset.disjoint_iff_inter_eq_empty.mp (hd.mono_left hS), Finset.empty_union]
  rw [h _ (Finset.union_subset_union hS hT), e₁, e₂, map_mul,
    Finset.prod_union (hd.mono hS hT)]
  ring

omit [Algebra ℚ R] in
/-- `Q` is affine in each activity: `Q_{B ∪ {v}} = Q_B + z_v R_v`. -/
private theorem virS_aux_glue_Q_insert {A : Type*} [CommRing A] [Algebra R A]
    (ω : Finset W → R) (B : Finset W) (v : W) (hv : v ∉ B) (z : W → A) :
    virS_Q ω (insert v B) z = virS_Q ω B z + z v * virS_Qd ω (insert v B) z v := by
  unfold virS_Q virS_Qd
  rw [Finset.sum_powerset_insert hv, Finset.erase_insert hv, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hvT : v ∉ T := fun h ↦ hv (Finset.mem_powerset.mp hT h)
  rw [Finset.prod_insert hvT]
  ring

omit [DecidableEq W] [Algebra ℚ R] in
/-- `Q_B` only depends on the activities on `B`. -/
private theorem virS_aux_glue_Q_congr {A : Type*} [CommRing A] [Algebra R A]
    (ω : Finset W → R) (B : Finset W) (z z' : W → A) (h : ∀ j ∈ B, z j = z' j) :
    virS_Q ω B z = virS_Q ω B z' := by
  unfold virS_Q
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [Finset.prod_congr rfl fun j hj ↦ h j (Finset.mem_powerset.mp hS hj)]

omit [Algebra ℚ R] in
/-- `R_i` as a `Q` of the weight `T ↦ ω (T ∪ {i})`. -/
private theorem virS_aux_glue_Qd_eq {A : Type*} [CommRing A] [Algebra R A]
    (ω : Finset W → R) (Λ : Finset W) (z : W → A) (i : W) :
    virS_Qd ω Λ z i = virS_Q (fun T ↦ ω (insert i T)) (Λ.erase i) z := rfl

omit [DecidableEq W] [Algebra ℚ R] in
/-- `Q_Λ(ρ τ u)` has constant term `ω ∅`. -/
private theorem virS_aux_glue_constantCoeff_Q (ω : Finset W → R) (τ : W → R) (Λ : Finset W)
    (u : W → PowerSeries R) :
    PowerSeries.constantCoeff (virS_Q ω Λ (virS_z τ u)) = ω ∅ := by
  simp only [virS_Q, map_sum, map_mul, map_prod, virS_z, PowerSeries.constantCoeff_X,
    zero_mul]
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro S _ hS
    obtain ⟨k, hk⟩ := Finset.nonempty_of_ne_empty hS
    rw [Finset.prod_eq_zero hk rfl, mul_zero]
  · simp

omit [Algebra ℚ R] in
/-- The activities of `A₁` are those of `A₁ ∪ A₂` when the weight factorises across the
disjoint union. -/
private theorem virS_aux_glue_isAct_union (ω : Finset W → R) (τ : W → R) (A₁ A₂ : Finset W)
    (hd : Disjoint A₁ A₂) (hmul : ∀ S ⊆ A₁ ∪ A₂, ω S = ω (S ∩ A₁) * ω (S ∩ A₂))
    (hω0 : ω ∅ = 1) (u : W → PowerSeries R) (hu : virS_IsAct ω τ (A₁ ∪ A₂) u) :
    virS_IsAct ω τ A₁ fun i ↦ if i ∈ A₁ then u i else 1 := by
  obtain ⟨h0, -, heq⟩ := hu
  have hz : ∀ j ∈ A₁, virS_z τ u j = virS_z τ (fun i ↦ if i ∈ A₁ then u i else 1) j := by
    intro j hj
    simp only [virS_z, hj, ↓reduceIte]
  refine ⟨fun i ↦ ?_, fun i hi ↦ by simp only [hi, ↓reduceIte], fun i hi ↦ ?_⟩
  · dsimp only
    split_ifs
    · exact h0 i
    · exact map_one _
  have hi₂ : i ∉ A₂ := Finset.disjoint_left.mp hd hi
  simp only [hi, ↓reduceIte]
  rw [← virS_aux_glue_Q_congr ω A₁ _ _ hz, virS_aux_glue_Qd_eq,
    ← virS_aux_glue_Q_congr _ _ _ _ fun j hj ↦ hz j (Finset.mem_of_mem_erase hj),
    ← virS_aux_glue_Qd_eq]
  have hQ := virS_aux_glue_Q_union ω ω ω A₁ A₂ hd hmul (virS_z τ u)
  have hQd : virS_Qd ω (A₁ ∪ A₂) (virS_z τ u) i =
      virS_Qd ω A₁ (virS_z τ u) i * virS_Q ω A₂ (virS_z τ u) := by
    rw [virS_aux_glue_Qd_eq, virS_aux_glue_Qd_eq, Finset.erase_union_distrib,
      Finset.erase_eq_of_notMem hi₂]
    refine virS_aux_glue_Q_union _ _ ω _ _ (hd.mono_left (Finset.erase_subset _ _))
      (fun S hS ↦ ?_) _
    have hS' : insert i S ⊆ A₁ ∪ A₂ := Finset.insert_subset (Finset.mem_union_left _ hi)
      (hS.trans (Finset.union_subset_union (Finset.erase_subset _ _) le_rfl))
    rw [hmul _ hS']
    congr 2
    · ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact Or.inl h
        · by_cases hx : x = i
          · exact Or.inl hx
          · exact Or.inr ⟨h, hx, h'⟩
      · rintro (h | ⟨h, -, h'⟩)
        · exact ⟨Or.inl h, h ▸ hi⟩
        · exact ⟨Or.inr h, h'⟩
    · ext x
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact absurd (h ▸ h') hi₂
        · exact ⟨h, h'⟩
      · rintro ⟨h, h'⟩
        exact ⟨Or.inr h, h'⟩
  have hc : PowerSeries.constantCoeff (virS_Q ω A₂ (virS_z τ u)) = 1 := by
    rw [virS_aux_glue_constantCoeff_Q, hω0]
  apply virS_aux_glue_cancel _ _ _ hc
  rw [← hQ, mul_assoc, ← hQd]
  exact heq i (Finset.mem_union_left _ hi)

/-- **L1.8, disjoint union.** If the weight factorises across `A₁ ⊔ A₂`
(`ω(S) = ω(S ∩ A₁) ω(S ∩ A₂)`), then `F_{A₁ ∪ A₂} = F_{A₁} + F_{A₂}` (the activities restrict,
`log` of a product). -/
theorem virS_F_union (ω : Finset W → R) (hω0 : ω ∅ = 1) (hω1 : ∀ i, ω {i} = 1)
    (τ : W → R) (A₁ A₂ : Finset W) (hd : Disjoint A₁ A₂)
    (hmul : ∀ S ⊆ A₁ ∪ A₂, ω S = ω (S ∩ A₁) * ω (S ∩ A₂)) :
    virS_F ω τ (A₁ ∪ A₂) = virS_F ω τ A₁ + virS_F ω τ A₂ := by
  set u := virS_act ω τ (A₁ ∪ A₂) with hu_def
  have hu := virS_act_spec ω hω0 hω1 τ (A₁ ∪ A₂)
  have hmul' : ∀ S ⊆ A₂ ∪ A₁, ω S = ω (S ∩ A₂) * ω (S ∩ A₁) := fun S hS ↦ by
    rw [hmul S (Finset.union_comm A₂ A₁ ▸ hS), mul_comm]
  have hu' : virS_IsAct ω τ (A₂ ∪ A₁) u := Finset.union_comm A₁ A₂ ▸ hu
  have h₁ := virS_act_eq ω hω0 hω1 τ A₁ _
    (virS_aux_glue_isAct_union ω τ A₁ A₂ hd hmul hω0 u hu)
  have h₂ := virS_act_eq ω hω0 hω1 τ A₂ _
    (virS_aux_glue_isAct_union ω τ A₂ A₁ hd.symm hmul' hω0 u hu')
  have hz : ∀ (B : Finset W), ∀ j ∈ B,
      virS_z τ u j = virS_z τ (fun i ↦ if i ∈ B then u i else 1) j := by
    intro B j hj
    simp only [virS_z, hj, ↓reduceIte]
  have hc : ∀ B : Finset W, PowerSeries.constantCoeff (virS_Q ω B (virS_z τ u)) = 1 :=
    fun B ↦ by rw [virS_aux_glue_constantCoeff_Q, hω0]
  rw [virS_F, virS_F, virS_F, h₁, h₂, ← hu_def, virS_Fat, virS_Fat, virS_Fat,
    ← virS_aux_glue_Q_congr ω A₁ _ _ (hz A₁), ← virS_aux_glue_Q_congr ω A₂ _ _ (hz A₂),
    virS_aux_glue_Q_union ω ω ω A₁ A₂ hd hmul, virS_aux_glue_logOf_mul _ _ (hc A₁) (hc A₂),
    Finset.sum_union hd]
  have e₁ : ∀ B : Finset W, ∑ i ∈ B, PowerSeries.X * PowerSeries.C (τ i) *
      PowerSeries.logOf (if i ∈ B then u i else 1) =
      ∑ i ∈ B, PowerSeries.X * PowerSeries.C (τ i) * PowerSeries.logOf (u i) :=
    fun B ↦ Finset.sum_congr rfl fun i hi ↦ by simp only [hi, ↓reduceIte]
  rw [e₁, e₁]
  ring

omit [Algebra ℚ R] in
/-- `Q` at a cut vertex: `Q_{B₁ ∪ B₂ ∪ {v}} = Q_{B₁} Q_{B₂} + z_v R_v¹ R_v²` when the weight
factorises across `B₁ ∪ {v}` and `B₂ ∪ {v}`. -/
private theorem virS_aux_glue_Q_cut {A : Type*} [CommRing A] [Algebra R A]
    (ω a b : Finset W → R) (B₁ B₂ : Finset W) (v : W) (hd : Disjoint B₁ B₂) (hv₁ : v ∉ B₁)
    (hv₂ : v ∉ B₂)
    (h : ∀ S ⊆ insert v (B₁ ∪ B₂), ω S = a (S ∩ insert v B₁) * b (S ∩ insert v B₂))
    (z : W → A) :
    virS_Q ω (insert v (B₁ ∪ B₂)) z = virS_Q a B₁ z * virS_Q b B₂ z +
      z v * (virS_Qd a (insert v B₁) z v * virS_Qd b (insert v B₂) z v) := by
  have hv : v ∉ B₁ ∪ B₂ := by simp [hv₁, hv₂]
  have e₁ : virS_Q ω (B₁ ∪ B₂) z = virS_Q a B₁ z * virS_Q b B₂ z := by
    refine virS_aux_glue_Q_union ω a b B₁ B₂ hd (fun S hS ↦ ?_) z
    have hvS : v ∉ S := fun h' ↦ hv (hS h')
    rw [h S (hS.trans (Finset.subset_insert _ _)), Finset.inter_insert_of_notMem hvS,
      Finset.inter_insert_of_notMem hvS]
  have e₂ : virS_Qd ω (insert v (B₁ ∪ B₂)) z v =
      virS_Qd a (insert v B₁) z v * virS_Qd b (insert v B₂) z v := by
    rw [virS_aux_glue_Qd_eq, virS_aux_glue_Qd_eq, virS_aux_glue_Qd_eq, Finset.erase_insert hv,
      Finset.erase_insert hv₁, Finset.erase_insert hv₂]
    refine virS_aux_glue_Q_union _ _ _ B₁ B₂ hd (fun S hS ↦ ?_) z
    rw [h _ (Finset.insert_subset_insert v hS), ← Finset.insert_inter_distrib,
      ← Finset.insert_inter_distrib]
  rw [virS_aux_glue_Q_insert ω _ v hv, e₁, e₂]

omit [Algebra ℚ R] in
/-- Bookkeeping at a cut vertex: `A₁ ∪ A₂ = {v} ∪ (A₁ ∖ v) ∪ (A₂ ∖ v)`. -/
private theorem virS_aux_glue_union_eq (A₁ A₂ : Finset W) (v : W) (hv₁ : v ∈ A₁)
    (hv₂ : v ∈ A₂) : A₁ ∪ A₂ = insert v (A₁.erase v ∪ A₂.erase v) := by
  ext x
  by_cases hx : x = v <;> simp [hx, hv₁, hv₂]

omit [Algebra ℚ R] in
/-- Bookkeeping at a cut vertex, with a site `i ≠ v` of `A₁` removed. -/
private theorem virS_aux_glue_union_erase_eq (A₁ A₂ : Finset W) (v i : W) (hv₁ : v ∈ A₁)
    (hv₂ : v ∈ A₂) (hiv : i ≠ v) (hi₂ : i ∉ A₂) :
    (A₁ ∪ A₂).erase i = insert v ((A₁.erase v).erase i ∪ A₂.erase v) := by
  ext x
  by_cases hx : x = v
  · subst hx
    simp [hv₁, Ne.symm hiv]
  · by_cases hxi : x = i
    · subst hxi
      simp [hi₂, hiv]
    · simp [hx, hxi]

omit [Algebra ℚ R] in
/-- `({v} ∪ S) ∩ A = {v} ∪ (S ∩ (A ∖ v))` for `v ∈ A`. -/
private theorem virS_aux_glue_insert_inter (A S : Finset W) (v : W) (hv : v ∈ A) :
    insert v S ∩ A = insert v (S ∩ A.erase v) := by
  ext x
  by_cases hx : x = v
  · subst hx
    simp [hv]
  · simp [hx]

omit [Algebra ℚ R] in
/-- `({i} ∪ S) ∩ A₁ = {i} ∪ (S ∩ ({v} ∪ A₁ ∖ {v, i}))` for `i, v ∈ A₁`. -/
private theorem virS_aux_glue_insert_inter' (A₁ S : Finset W) (v i : W) (hv₁ : v ∈ A₁)
    (hi : i ∈ A₁) : insert i S ∩ A₁ = insert i (S ∩ insert v ((A₁.erase v).erase i)) := by
  ext x
  by_cases hxi : x = i
  · subst hxi
    simp [hi]
  · by_cases hx : x = v
    · subst hx
      simp [hv₁]
    · simp [hx, hxi]

omit [Algebra ℚ R] in
/-- `R_v` at a cut vertex: `R_v^{A₁ ∪ A₂} = R_v^{A₁} R_v^{A₂}`. -/
private theorem virS_aux_glue_Qd_cut {A : Type*} [CommRing A] [Algebra R A]
    (ω : Finset W → R) (A₁ A₂ : Finset W) (v : W) (hI : A₁ ∩ A₂ = {v})
    (hmul : ∀ S ⊆ A₁ ∪ A₂, ω S = ω (S ∩ A₁) * ω (S ∩ A₂)) (z : W → A) :
    virS_Qd ω (A₁ ∪ A₂) z v = virS_Qd ω A₁ z v * virS_Qd ω A₂ z v := by
  have hv : v ∈ A₁ ∩ A₂ := hI ▸ Finset.mem_singleton_self v
  have hv₁ : v ∈ A₁ := (Finset.mem_inter.mp hv).1
  have hv₂ : v ∈ A₂ := (Finset.mem_inter.mp hv).2
  have hd : Disjoint (A₁.erase v) (A₂.erase v) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have hx : x ∈ A₁ ∩ A₂ :=
      Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hx₁, Finset.mem_of_mem_erase hx₂⟩
    rw [hI, Finset.mem_singleton] at hx
    exact (Finset.mem_erase.mp hx₁).1 hx
  rw [virS_aux_glue_Qd_eq, virS_aux_glue_Qd_eq, virS_aux_glue_Qd_eq,
    Finset.erase_union_distrib]
  refine virS_aux_glue_Q_union _ _ _ _ _ hd (fun S hS ↦ ?_) z
  have hS' : insert v S ⊆ A₁ ∪ A₂ := Finset.insert_subset (Finset.mem_union_left _ hv₁)
    (hS.trans (Finset.union_subset_union (Finset.erase_subset _ _) (Finset.erase_subset _ _)))
  rw [hmul _ hS', virS_aux_glue_insert_inter _ _ _ hv₁, virS_aux_glue_insert_inter _ _ _ hv₂]

/-- The activities of `A₁` built from those of `A₁ ∪ A₂` and the message
`R_v^{(2)} / Q_0^{(2)}` of `A₂` at the cut vertex `v`. -/
private def virS_aux_glue_msg (ω : Finset W → R) (τ : W → R) (A₁ A₂ : Finset W) (v : W)
    (u : W → PowerSeries R) : W → PowerSeries R :=
  fun i ↦ if i ∈ A₁ then
    (if i = v then u v * virS_Qd ω A₂ (virS_z τ u) v *
      PowerSeries.invOfUnit (virS_Q ω (A₂.erase v) (virS_z τ u)) 1 else u i) else 1

omit [Algebra ℚ R] in
/-- **The message of `A₂`.** At a cut vertex `v` (`A₁ ∩ A₂ = {v}`), the activities of
`A₁ ∪ A₂` on `A₁ ∖ v`, with `u_v` replaced by `u_v R_v^{(2)} / Q_0^{(2)}`, solve the equations
of `A₁`. -/
private theorem virS_aux_glue_isAct_cut (ω : Finset W → R) (hω0 : ω ∅ = 1)
    (hω1 : ∀ i, ω {i} = 1) (τ : W → R) (A₁ A₂ : Finset W) (v : W) (hI : A₁ ∩ A₂ = {v})
    (hmul : ∀ S ⊆ A₁ ∪ A₂, ω S = ω (S ∩ A₁) * ω (S ∩ A₂)) (u : W → PowerSeries R)
    (hu : virS_IsAct ω τ (A₁ ∪ A₂) u) :
    virS_IsAct ω τ A₁ (virS_aux_glue_msg ω τ A₁ A₂ v u) ∧
      virS_Q ω A₁ (virS_z τ (virS_aux_glue_msg ω τ A₁ A₂ v u)) *
        virS_Q ω (A₂.erase v) (virS_z τ u) = virS_Q ω (A₁ ∪ A₂) (virS_z τ u) := by
  obtain ⟨h0, -, heq⟩ := hu
  have hv : v ∈ A₁ ∩ A₂ := hI ▸ Finset.mem_singleton_self v
  have hv₁ : v ∈ A₁ := (Finset.mem_inter.mp hv).1
  have hv₂ : v ∈ A₂ := (Finset.mem_inter.mp hv).2
  have hmem : ∀ x, x ∈ A₁ → x ∈ A₂ → x = v := fun x h₁ h₂ ↦
    Finset.mem_singleton.mp (hI ▸ Finset.mem_inter.mpr ⟨h₁, h₂⟩)
  set z := virS_z τ u with hz_def
  set Q₂ := virS_Q ω (A₂.erase v) z with hQ₂_def
  set R₂ := virS_Qd ω A₂ z v with hR₂_def
  set ι := PowerSeries.invOfUnit Q₂ 1 with hι_def
  set u' : W → PowerSeries R := virS_aux_glue_msg ω τ A₁ A₂ v u with hu'_def
  have hc₂ : PowerSeries.constantCoeff Q₂ = 1 := by
    rw [hQ₂_def, virS_aux_glue_constantCoeff_Q, hω0]
  have hι : Q₂ * ι = 1 := PowerSeries.mul_invOfUnit _ _ (by rw [hc₂, Units.val_one])
  have hR₂ : PowerSeries.constantCoeff R₂ = 1 := by
    rw [hR₂_def, virS_aux_glue_Qd_eq, virS_aux_glue_constantCoeff_Q]
    simp [hω1]
  have hzz : ∀ j ∈ A₁.erase v, z j = virS_z τ u' j := by
    intro j hj
    obtain ⟨hjv, hj⟩ := Finset.mem_erase.mp hj
    simp only [hz_def, hu'_def, virS_aux_glue_msg, virS_z, hj, hjv, ↓reduceIte]
  have hzv : virS_z τ u' v = z v * (R₂ * ι) := by
    simp only [hz_def, hu'_def, virS_aux_glue_msg, virS_z, hv₁, ↓reduceIte]
    ring
  have hd : Disjoint (A₁.erase v) (A₂.erase v) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact (Finset.mem_erase.mp hx₁).1 (hmem x (Finset.mem_of_mem_erase hx₁)
      (Finset.mem_of_mem_erase hx₂))
  have hQ : virS_Q ω (A₁ ∪ A₂) z =
      virS_Q ω (A₁.erase v) z * Q₂ + z v * (virS_Qd ω A₁ z v * R₂) := by
    rw [virS_aux_glue_union_eq A₁ A₂ v hv₁ hv₂, virS_aux_glue_Q_cut ω ω ω _ _ v hd
      (Finset.notMem_erase v A₁) (Finset.notMem_erase v A₂) ?_ z,
      Finset.insert_erase hv₁, Finset.insert_erase hv₂]
    intro S hS
    rw [Finset.insert_erase hv₁, Finset.insert_erase hv₂]
    exact hmul S (virS_aux_glue_union_eq A₁ A₂ v hv₁ hv₂ ▸ hS)
  have hQd₁ : virS_Qd ω A₁ (virS_z τ u') v = virS_Qd ω A₁ z v := by
    rw [virS_aux_glue_Qd_eq, virS_aux_glue_Qd_eq]
    exact (virS_aux_glue_Q_congr _ _ _ _ hzz).symm
  have hQ₁ : virS_Q ω A₁ (virS_z τ u') * Q₂ = virS_Q ω (A₁ ∪ A₂) z := by
    conv_lhs => rw [← Finset.insert_erase hv₁]
    rw [virS_aux_glue_Q_insert ω _ v (Finset.notMem_erase v A₁), Finset.insert_erase hv₁,
      hQd₁, hzv, ← virS_aux_glue_Q_congr _ _ _ _ hzz, hQ]
    linear_combination (z v * R₂ * virS_Qd ω A₁ z v) * hι
  refine ⟨⟨fun i ↦ ?_, fun i hi ↦ by simp only [hu'_def, virS_aux_glue_msg, hi, ↓reduceIte],
    fun i hi ↦ ?_⟩, hQ₁⟩
  · simp only [hu'_def, virS_aux_glue_msg]
    split_ifs
    · rw [map_mul, map_mul, h0, hR₂, PowerSeries.constantCoeff_invOfUnit, inv_one,
        Units.val_one, one_mul, one_mul]
    · exact h0 i
    · exact map_one _
  refine virS_aux_glue_cancel _ _ Q₂ hc₂ ?_
  rw [hQ₁]
  by_cases hiv : i = v
  · subst hiv
    have hc := virS_aux_glue_Qd_cut ω A₁ A₂ i hI hmul z
    have h := heq i (Finset.mem_union_left _ hi)
    rw [hc] at h
    have hu'i : u' i = u i * R₂ * ι := by
      simp only [hu'_def, virS_aux_glue_msg, hi, ↓reduceIte]
      rfl
    rw [hu'i, hQd₁, ← h]
    linear_combination (u i * R₂ * virS_Qd ω A₁ z i) * hι
  · have hi₂ : i ∉ A₂ := fun h ↦ hiv (hmem i hi h)
    have hB : v ∉ (A₁.erase v).erase i := by simp
    have hd' : Disjoint ((A₁.erase v).erase i) (A₂.erase v) :=
      hd.mono_left (Finset.erase_subset _ _)
    have hA₁i : A₁.erase i = insert v ((A₁.erase v).erase i) := by
      rw [Finset.erase_right_comm,
        Finset.insert_erase (Finset.mem_erase.mpr ⟨Ne.symm hiv, hv₁⟩)]
    have hzz' : ∀ j ∈ (A₁.erase v).erase i, z j = virS_z τ u' j :=
      fun j hj ↦ hzz j (Finset.mem_of_mem_erase hj)
    have h1 : virS_Qd ω (A₁ ∪ A₂) z i =
        virS_Q (fun T ↦ ω (insert i T)) ((A₁.erase v).erase i) z * Q₂ + z v *
          (virS_Qd (fun T ↦ ω (insert i T)) (insert v ((A₁.erase v).erase i)) z v * R₂) := by
      rw [virS_aux_glue_Qd_eq, virS_aux_glue_union_erase_eq A₁ A₂ v i hv₁ hv₂ hiv hi₂,
        virS_aux_glue_Q_cut _ (fun T ↦ ω (insert i T)) ω _ _ v hd' hB
          (Finset.notMem_erase v A₂) ?_ z, Finset.insert_erase hv₂]
      intro S hS
      have hS' : insert i S ⊆ A₁ ∪ A₂ := by
        rw [← Finset.insert_erase (Finset.mem_union_left A₂ hi),
          virS_aux_glue_union_erase_eq A₁ A₂ v i hv₁ hv₂ hiv hi₂]
        exact Finset.insert_subset_insert i hS
      rw [hmul _ hS', Finset.insert_erase hv₂, virS_aux_glue_insert_inter' _ _ _ _ hv₁ hi,
        Finset.insert_inter_of_notMem hi₂]
    have h2 : virS_Qd ω A₁ (virS_z τ u') i =
        virS_Q (fun T ↦ ω (insert i T)) ((A₁.erase v).erase i) z + z v * (R₂ * ι) *
          virS_Qd (fun T ↦ ω (insert i T)) (insert v ((A₁.erase v).erase i)) z v := by
      rw [virS_aux_glue_Qd_eq, hA₁i, virS_aux_glue_Q_insert _ _ v hB,
        ← virS_aux_glue_Q_congr _ _ _ _ hzz', hzv, virS_aux_glue_Qd_eq, virS_aux_glue_Qd_eq,
        Finset.erase_insert hB, ← virS_aux_glue_Q_congr _ _ _ _ hzz']
    have he : virS_Qd ω (A₁ ∪ A₂) z i = Q₂ * virS_Qd ω A₁ (virS_z τ u') i := by
      rw [h1, h2]
      linear_combination (-(z v * R₂ * virS_Qd (fun T ↦ ω (insert i T))
        (insert v ((A₁.erase v).erase i)) z v)) * hι
    have h := heq i (Finset.mem_union_left _ hi)
    rw [he] at h
    have hu'i : u' i = u i := by
      simp only [hu'_def, virS_aux_glue_msg, hi, hiv, ↓reduceIte]
    rw [hu'i, ← h]
    ring

/-- **L1.9, gluing at a cut vertex (2-sum).** If `A₁ ∩ A₂ = {v}` and the weight factorises,
`ω(S) = ω(S ∩ A₁) ω(S ∩ A₂)`, then `F_{A₁ ∪ A₂} = F_{A₁} + F_{A₂} - F_{{v}}`. Proof: the
activities of `A₁ ∪ A₂` restricted to `A₁ \ {v}`, with `u_v` replaced by `u_v R_v^{(2)}/Q_0^{(2)}`
(the message from `A₂`), solve the equations of `A₁`; then the logarithms cancel using
`x = ρ τ_v (1 + x)`, `1 + x = Q_{A₁ ∪ A₂}/(Q_0^{(1)} Q_0^{(2)})`. -/
theorem virS_F_glue (ω : Finset W → R) (hω0 : ω ∅ = 1) (hω1 : ∀ i, ω {i} = 1)
    (τ : W → R) (A₁ A₂ : Finset W) (v : W) (hI : A₁ ∩ A₂ = {v})
    (hmul : ∀ S ⊆ A₁ ∪ A₂, ω S = ω (S ∩ A₁) * ω (S ∩ A₂)) :
    virS_F ω τ (A₁ ∪ A₂) = virS_F ω τ A₁ + virS_F ω τ A₂ - virS_F ω τ {v} := by
  have hv : v ∈ A₁ ∩ A₂ := hI ▸ Finset.mem_singleton_self v
  have hv₁ : v ∈ A₁ := (Finset.mem_inter.mp hv).1
  have hv₂ : v ∈ A₂ := (Finset.mem_inter.mp hv).2
  have hI' : A₂ ∩ A₁ = {v} := by rw [Finset.inter_comm, hI]
  have hmul' : ∀ S ⊆ A₂ ∪ A₁, ω S = ω (S ∩ A₂) * ω (S ∩ A₁) := fun S hS ↦ by
    rw [hmul S (Finset.union_comm A₂ A₁ ▸ hS), mul_comm]
  set u := virS_act ω τ (A₁ ∪ A₂) with hu_def
  have hu := virS_act_spec ω hω0 hω1 τ (A₁ ∪ A₂)
  have hu' : virS_IsAct ω τ (A₂ ∪ A₁) u := Finset.union_comm A₁ A₂ ▸ hu
  obtain ⟨hact₁, hQ₁⟩ := virS_aux_glue_isAct_cut ω hω0 hω1 τ A₁ A₂ v hI hmul u hu
  obtain ⟨hact₂, hQ₂⟩ := virS_aux_glue_isAct_cut ω hω0 hω1 τ A₂ A₁ v hI' hmul' u hu'
  rw [Finset.union_comm A₂ A₁] at hQ₂
  set z := virS_z τ u with hz_def
  set Q := virS_Q ω (A₁ ∪ A₂) z with hQ_def
  set Q₁ := virS_Q ω (A₁.erase v) z with hQ₁_def
  set Q₂ := virS_Q ω (A₂.erase v) z with hQ₂_def
  set R₁ := virS_Qd ω A₁ z v with hR₁_def
  set R₂ := virS_Qd ω A₂ z v with hR₂_def
  set ι₁ := PowerSeries.invOfUnit Q₁ 1 with hι₁_def
  set ι₂ := PowerSeries.invOfUnit Q₂ 1 with hι₂_def
  have hcQ : ∀ B : Finset W, PowerSeries.constantCoeff (virS_Q ω B z) = 1 :=
    fun B ↦ by rw [hz_def, virS_aux_glue_constantCoeff_Q, hω0]
  have hcR : ∀ B : Finset W, PowerSeries.constantCoeff (virS_Qd ω B z v) = 1 := fun B ↦ by
    rw [hz_def, virS_aux_glue_Qd_eq, virS_aux_glue_constantCoeff_Q]
    simp [hω1]
  have hcι : ∀ f : PowerSeries R, PowerSeries.constantCoeff (PowerSeries.invOfUnit f 1) = 1 :=
    fun f ↦ by rw [PowerSeries.constantCoeff_invOfUnit, inv_one, Units.val_one]
  have hcm : ∀ f g : PowerSeries R, PowerSeries.constantCoeff f = 1 →
      PowerSeries.constantCoeff g = 1 → PowerSeries.constantCoeff (f * g) = 1 :=
    fun f g hf hg ↦ by rw [map_mul, hf, hg, one_mul]
  have hι₁ : Q₁ * ι₁ = 1 :=
    PowerSeries.mul_invOfUnit _ _ (by rw [hcQ, Units.val_one])
  have hι₂ : Q₂ * ι₂ = 1 :=
    PowerSeries.mul_invOfUnit _ _ (by rw [hcQ, Units.val_one])
  have hcu : PowerSeries.constantCoeff (u v) = 1 := hu.1 v
  -- the activity of `{v}`
  set w : W → PowerSeries R := fun i ↦ if i = v then u v * R₁ * ι₁ * R₂ * ι₂ else 1 with hw_def
  have hQv : u v * (R₁ * R₂) = Q := by
    rw [← virS_aux_glue_Qd_cut ω A₁ A₂ v hI hmul z]
    exact hu.2.2 v (Finset.mem_union_left _ hv₁)
  have hQsplit : Q = Q₁ * Q₂ + z v * (R₁ * R₂) := by
    rw [hQ_def, virS_aux_glue_union_eq A₁ A₂ v hv₁ hv₂, virS_aux_glue_Q_cut ω ω ω _ _ v ?_
      (Finset.notMem_erase v A₁) (Finset.notMem_erase v A₂) ?_ z,
      Finset.insert_erase hv₁, Finset.insert_erase hv₂]
    · rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      have hx : x ∈ A₁ ∩ A₂ :=
        Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hx₁, Finset.mem_of_mem_erase hx₂⟩
      rw [hI, Finset.mem_singleton] at hx
      exact (Finset.mem_erase.mp hx₁).1 hx
    · intro S hS
      rw [Finset.insert_erase hv₁, Finset.insert_erase hv₂]
      exact hmul S (virS_aux_glue_union_eq A₁ A₂ v hv₁ hv₂ ▸ hS)
  have hzv : z v = PowerSeries.X * PowerSeries.C (τ v) * u v := rfl
  have hactv : virS_IsAct ω τ {v} w := by
    refine ⟨fun i ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · simp only [hw_def]
      split_ifs
      · exact hcm _ _ (hcm _ _ (hcm _ _ (hcm _ _ hcu (hcR A₁)) (hcι _)) (hcR A₂)) (hcι _)
      · exact map_one _
    · simp only [hw_def, Finset.mem_singleton.not.mp hi, ↓reduceIte]
    · rw [Finset.mem_singleton] at hi
      subst hi
      have e : ({i} : Finset W) = insert i ∅ := rfl
      rw [e, virS_aux_glue_Q_insert ω ∅ i (Finset.notMem_empty i)]
      simp only [virS_Q, virS_Qd, Finset.erase_singleton, Finset.powerset_empty,
        Finset.sum_singleton, Finset.prod_empty, Finset.insert_empty, hω0, hω1, map_one, mul_one]
      have hwi : w i = u i * R₁ * ι₁ * R₂ * ι₂ := by simp only [hw_def, ↓reduceIte]
      rw [show virS_z τ w i = PowerSeries.X * PowerSeries.C (τ i) * w i from rfl, hwi]
      linear_combination (ι₁ * ι₂) * (hQv.trans hQsplit) + (ι₁ * ι₂ * R₁ * R₂) * hzv +
        (ι₂ * Q₂) * hι₁ + hι₂
  have hw := virS_act_eq ω hω0 hω1 τ {v} w hactv
  have h₁ := virS_act_eq ω hω0 hω1 τ A₁ _ hact₁
  have h₂ := virS_act_eq ω hω0 hω1 τ A₂ _ hact₂
  set m₁ := virS_aux_glue_msg ω τ A₁ A₂ v u with hm₁_def
  set m₂ := virS_aux_glue_msg ω τ A₂ A₁ v u with hm₂_def
  have hm₁v : m₁ v = u v * R₂ * ι₂ := by
    simp only [hm₁_def, virS_aux_glue_msg, hv₁, ↓reduceIte]
    rfl
  have hm₂v : m₂ v = u v * R₁ * ι₁ := by
    simp only [hm₂_def, virS_aux_glue_msg, hv₂, ↓reduceIte]
    rfl
  have hm₁ : ∀ i ∈ A₁.erase v, m₁ i = u i := fun i hi ↦ by
    simp only [hm₁_def, virS_aux_glue_msg, Finset.mem_of_mem_erase hi,
      (Finset.mem_erase.mp hi).1, ↓reduceIte]
  have hm₂ : ∀ i ∈ A₂.erase v, m₂ i = u i := fun i hi ↦ by
    simp only [hm₂_def, virS_aux_glue_msg, Finset.mem_of_mem_erase hi,
      (Finset.mem_erase.mp hi).1, ↓reduceIte]
  have hQm₁ : virS_Q ω A₁ (virS_z τ m₁) = Q * ι₂ := by
    linear_combination ι₂ * hQ₁ - virS_Q ω A₁ (virS_z τ m₁) * hι₂
  have hQm₂ : virS_Q ω A₂ (virS_z τ m₂) = Q * ι₁ := by
    linear_combination ι₁ * hQ₂ - virS_Q ω A₂ (virS_z τ m₂) * hι₁
  have hQw : virS_Q ω {v} (virS_z τ w) = w v := by
    rw [← hactv.2.2 v (Finset.mem_singleton_self v)]
    simp only [virS_Qd, Finset.erase_singleton, Finset.powerset_empty, Finset.sum_singleton,
      Finset.prod_empty, Finset.insert_empty, hω1, map_one, mul_one]
  have hwv : w v = u v * R₁ * ι₁ * R₂ * ι₂ := by simp only [hw_def, ↓reduceIte]
  have hcuR₁ := hcm _ _ hcu (hcR A₁)
  have hcuR₂ := hcm _ _ hcu (hcR A₂)
  have hl₁ : PowerSeries.logOf (m₁ v) = PowerSeries.logOf (u v) + PowerSeries.logOf R₂ +
      PowerSeries.logOf ι₂ := by
    rw [hm₁v, virS_aux_glue_logOf_mul _ _ hcuR₂ (hcι _), virS_aux_glue_logOf_mul _ _ hcu (hcR _)]
  have hl₂ : PowerSeries.logOf (m₂ v) = PowerSeries.logOf (u v) + PowerSeries.logOf R₁ +
      PowerSeries.logOf ι₁ := by
    rw [hm₂v, virS_aux_glue_logOf_mul _ _ hcuR₁ (hcι _), virS_aux_glue_logOf_mul _ _ hcu (hcR _)]
  have hlw : PowerSeries.logOf (w v) = PowerSeries.logOf (u v) + PowerSeries.logOf R₁ +
      PowerSeries.logOf ι₁ + PowerSeries.logOf R₂ + PowerSeries.logOf ι₂ := by
    have c₁ := hcm _ _ hcuR₁ (hcι Q₁)
    have c₂ := hcm _ _ c₁ (hcR A₂)
    rw [hwv, virS_aux_glue_logOf_mul _ _ c₂ (hcι _), virS_aux_glue_logOf_mul _ _ c₁ (hcR _),
      virS_aux_glue_logOf_mul _ _ hcuR₁ (hcι _), virS_aux_glue_logOf_mul _ _ hcu (hcR _)]
  have hlQ : PowerSeries.logOf Q = PowerSeries.logOf (u v) + PowerSeries.logOf R₁ +
      PowerSeries.logOf R₂ := by
    rw [← hQv, virS_aux_glue_logOf_mul _ _ hcu (hcm _ _ (hcR _) (hcR _)),
      virS_aux_glue_logOf_mul _ _ (hcR _) (hcR _), add_assoc]
  have hd : Disjoint (A₁.erase v) (A₂.erase v) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have hx : x ∈ A₁ ∩ A₂ :=
      Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hx₁, Finset.mem_of_mem_erase hx₂⟩
    rw [hI, Finset.mem_singleton] at hx
    exact (Finset.mem_erase.mp hx₁).1 hx
  have hvB : v ∉ A₁.erase v ∪ A₂.erase v := by simp
  have hs₁ : ∑ i ∈ A₁.erase v, PowerSeries.X * PowerSeries.C (τ i) * PowerSeries.logOf (m₁ i) =
      ∑ i ∈ A₁.erase v, PowerSeries.X * PowerSeries.C (τ i) * PowerSeries.logOf (u i) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hm₁ i hi]
  have hs₂ : ∑ i ∈ A₂.erase v, PowerSeries.X * PowerSeries.C (τ i) * PowerSeries.logOf (m₂ i) =
      ∑ i ∈ A₂.erase v, PowerSeries.X * PowerSeries.C (τ i) * PowerSeries.logOf (u i) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hm₂ i hi]
  have hsA : ∑ i ∈ A₁ ∪ A₂, PowerSeries.X * PowerSeries.C (τ i) * PowerSeries.logOf (u i) =
      PowerSeries.X * PowerSeries.C (τ v) * PowerSeries.logOf (u v) +
        (∑ i ∈ A₁.erase v, PowerSeries.X * PowerSeries.C (τ i) * PowerSeries.logOf (u i) +
          ∑ i ∈ A₂.erase v, PowerSeries.X * PowerSeries.C (τ i) * PowerSeries.logOf (u i)) := by
    rw [virS_aux_glue_union_eq A₁ A₂ v hv₁ hv₂, Finset.sum_insert hvB, Finset.sum_union hd]
  rw [virS_F, virS_F, virS_F, virS_F, h₁, h₂, hw, ← hu_def, virS_Fat, virS_Fat, virS_Fat,
    virS_Fat, ← hz_def, ← hQ_def, hQm₁, hQm₂, hQw, virS_aux_glue_logOf_mul _ _ (hcQ _) (hcι _),
    virS_aux_glue_logOf_mul _ _ (hcQ _) (hcι _), Finset.sum_singleton, hsA,
    ← Finset.add_sum_erase _ _ hv₁, ← Finset.add_sum_erase _ _ hv₂, hs₁, hs₂, hl₁, hl₂, hlw, hlQ,
    ← hι₁_def, ← hι₂_def]
  ring

/-- **L1.r (a), activity cluster expansion.** `log u_i^Λ = Σ_{i ∈ A ⊆ Λ} ℓ_i(A)`. -/
theorem virS_logAct_eq_sum_ell (ω : Finset W → R) (τ : W → R) (Λ : Finset W) (i : W)
    (hi : i ∈ Λ) :
    PowerSeries.logOf (virS_act ω τ Λ i) =
      ∑ A ∈ Λ.powerset.filter (fun A ↦ i ∈ A), virS_ell ω τ i A := by
  set g : Finset W → PowerSeries R :=
    fun B ↦ if i ∈ B then PowerSeries.logOf (virS_act ω τ B i) else 0 with hg_def
  have h := p2J_moebius g Λ
  simp only [hg_def, hi, ↓reduceIte] at h
  rw [← h, Finset.sum_filter]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  split_ifs with hA
  · rw [virS_ell, Finset.sum_filter]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    split_ifs <;> simp
  · refine Finset.sum_eq_zero fun B hB ↦ ?_
    have hB' : i ∉ B := fun h' ↦ hA (Finset.mem_powerset.mp hB h')
    simp [hB']

omit [DecidableEq W] in
/-- The formal logarithm commutes with ring maps (series with constant term one). -/
private theorem virS_aux_glue_map_logOf {A B : Type*} [CommRing A] [Algebra ℚ A] [CommRing B]
    [Algebra ℚ B] (h : A →+* B) (f : PowerSeries A) (hf : PowerSeries.constantCoeff f = 1) :
    PowerSeries.map h (PowerSeries.logOf f) = PowerSeries.logOf (PowerSeries.map h f) := by
  have hs : PowerSeries.HasSubst (f - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by rw [map_sub, hf, map_one, sub_self])
  have h1 := PowerSeries.map_subst (h := h) hs (PowerSeries.log A)
  rw [PowerSeries.map_log, map_sub, map_one] at h1
  rw [PowerSeries.logOf_eq, PowerSeries.logOf_eq]
  exact h1

/-- **Restriction of the activity coefficients** with independent site variables: for
`i ∈ D ⊆ B`, the monomial `t^e` of `[ρ^j] log u_i^D` is that of `[ρ^j] log u_i^B` if `t^e` only
involves sites of `D`, and zero otherwise. -/
private theorem virS_aux_glue_coeff_restr (ω : Finset W → R) (hω0 : ω ∅ = 1)
    (hω1 : ∀ i, ω {i} = 1) (i : W) {D B : Finset W} (hDB : D ⊆ B) (hi : i ∈ D) (j : ℕ)
    (e : W →₀ ℕ) :
    (PowerSeries.coeff j (PowerSeries.logOf (virS_act (fun S ↦ MvPolynomial.C (ω S))
      (fun k ↦ (MvPolynomial.X k : MvPolynomial W R)) D i))).coeff e =
      if e.support ⊆ D then (PowerSeries.coeff j (PowerSeries.logOf
        (virS_act (fun S ↦ MvPolynomial.C (ω S))
          (fun k ↦ (MvPolynomial.X k : MvPolynomial W R)) B i))).coeff e else 0 := by
  have hC0 : MvPolynomial.C (ω ∅) = (1 : MvPolynomial W R) := by rw [hω0, map_one]
  have hC1 : ∀ i, MvPolynomial.C (ω {i}) = (1 : MvPolynomial W R) := fun i ↦ by
    rw [hω1, map_one]
  have ha := (virS_act_spec (fun S ↦ MvPolynomial.C (ω S)) hC0 hC1
    (fun k ↦ (MvPolynomial.X k : MvPolynomial W R)) B).1 i
  have hw : (fun S ↦ p2J_restr R D (MvPolynomial.C (ω S))) =
      fun S ↦ (MvPolynomial.C (ω S) : MvPolynomial W R) := by
    funext S
    simp [p2J_restr]
  have hact : PowerSeries.map (p2J_restr R D) (virS_act (fun S ↦ MvPolynomial.C (ω S))
      (fun k ↦ (MvPolynomial.X k : MvPolynomial W R)) B i) =
      virS_act (fun S ↦ MvPolynomial.C (ω S))
        (fun k ↦ (MvPolynomial.X k : MvPolynomial W R)) D i := by
    rw [virS_act_map _ (fun S ↦ MvPolynomial.C (ω S)) hC0 hC1, hw]
    exact virS_act_restrict _ hC0 hC1 _ _ hDB (fun k hk ↦ by simp [p2J_restr, hk])
      (fun k _ hk ↦ by simp [p2J_restr, hk]) i hi
  rw [← hact, ← virS_aux_glue_map_logOf _ _ ha, PowerSeries.coeff_map, p2J_coeff_restr]

/-- **L1.r (b), support of the activity clusters.** `[ρ^j] ℓ_i(A) = 0` for `j + 1 < |A|`. -/
theorem virS_ell_coeff_of_lt_card (ω : Finset W → R) (hω0 : ω ∅ = 1) (hω1 : ∀ i, ω {i} = 1)
    (τ : W → R) (i : W) (A : Finset W) (j : ℕ) (hj : j + 1 < A.card) :
    PowerSeries.coeff j (virS_ell ω τ i A) = 0 := by
  have hC0 : MvPolynomial.C (ω ∅) = (1 : MvPolynomial W R) := by rw [hω0, map_one]
  have hC1 : ∀ i, MvPolynomial.C (ω {i}) = (1 : MvPolynomial W R) := fun i ↦ by
    rw [hω1, map_one]
  have hmap : PowerSeries.map (MvPolynomial.eval τ) (virS_ell (fun S ↦ MvPolynomial.C (ω S))
      (fun k ↦ (MvPolynomial.X k : MvPolynomial W R)) i A) = virS_ell ω τ i A := by
    rw [virS_ell, virS_ell, map_sum]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    rw [map_zsmul, virS_aux_glue_map_logOf _ _ ((virS_act_spec (fun S ↦ MvPolynomial.C (ω S))
      hC0 hC1 (fun k ↦ (MvPolynomial.X k : MvPolynomial W R)) B).1 i),
      virS_act_map _ (fun S ↦ MvPolynomial.C (ω S)) hC0 hC1]
    simp only [MvPolynomial.eval_C, MvPolynomial.eval_X]
  suffices h : PowerSeries.coeff j (virS_ell (fun S ↦ MvPolynomial.C (ω S))
      (fun k ↦ (MvPolynomial.X k : MvPolynomial W R)) i A) = 0 by
    rw [← hmap, PowerSeries.coeff_map, h, map_zero]
  ext e
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  set c : Finset W → R := fun B ↦ (PowerSeries.coeff j (PowerSeries.logOf
    (virS_act (fun S ↦ MvPolynomial.C (ω S))
      (fun k ↦ (MvPolynomial.X k : MvPolynomial W R)) B i))).coeff e with hc_def
  have hsum : (PowerSeries.coeff j (virS_ell (fun S ↦ MvPolynomial.C (ω S))
      (fun k ↦ (MvPolynomial.X k : MvPolynomial W R)) i A)).coeff e =
      ∑ B ∈ A.powerset, if i ∈ B then (-1 : ℤ) ^ (A \ B).card • c B else 0 := by
    rw [virS_ell, map_sum, MvPolynomial.coeff_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    split_ifs
    · rw [map_zsmul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply]
    · rfl
  rw [hsum]
  by_cases hdeg : e.degree = j
  · obtain ⟨k, hkA, hki, hke⟩ : ∃ k ∈ A, k ≠ i ∧ k ∉ e.support := by
      by_contra hcon
      push Not at hcon
      have hsub : A.erase i ⊆ e.support := fun k hk ↦
        hcon k (Finset.mem_of_mem_erase hk) (Finset.mem_erase.mp hk).1
      have h1 := Finset.card_le_card hsub
      have h2 : e.support.card ≤ e.degree := by
        rw [Finsupp.degree_apply, Finset.card_eq_sum_ones]
        exact Finset.sum_le_sum fun v hv ↦
          Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hv)
      have h4 : (A.erase i).card + 1 ≥ A.card := by
        rw [← Finset.card_insert_of_notMem (Finset.notMem_erase i A)]
        exact Finset.card_le_card fun x hx ↦ by
          by_cases hxi : x = i
          · exact hxi ▸ Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxi, hx⟩)
      omega
    rw [show A.powerset = (insert k (A.erase k)).powerset by rw [Finset.insert_erase hkA],
      Finset.sum_powerset_insert (Finset.notMem_erase k A), ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun B hB ↦ ?_
    rw [Finset.mem_powerset] at hB
    have hkB : k ∉ B := fun h ↦ (Finset.mem_erase.mp (hB h)).1 rfl
    by_cases hiB : i ∈ B
    · have hiB' : i ∈ insert k B := Finset.mem_insert_of_mem hiB
      have hcB : c B = c (insert k B) := by
        simp only [hc_def]
        rw [virS_aux_glue_coeff_restr ω hω0 hω1 i (Finset.subset_insert k B) hiB j e]
        split_ifs with hs
        · rfl
        · rw [virS_aux_glue_coeff_restr ω hω0 hω1 i (le_refl (insert k B)) hiB' j e]
          split_ifs with hs'
          · exact absurd ((Finset.subset_insert_iff_of_notMem hke).mp hs') hs
          · rfl
      have hcard : (A \ B).card = (A \ insert k B).card + 1 := by
        have hk : k ∈ A \ B := Finset.mem_sdiff.mpr ⟨hkA, hkB⟩
        rw [Finset.sdiff_insert, Finset.card_erase_of_mem hk]
        have := Finset.card_pos.mpr ⟨k, hk⟩
        omega
      simp only [hiB, hiB', ↓reduceIte]
      rw [hcB, hcard, pow_succ, mul_neg_one, neg_smul, neg_add_cancel]
    · have hiB' : i ∉ insert k B := by
        rw [Finset.mem_insert, not_or]
        exact ⟨Ne.symm hki, hiB⟩
      simp only [hiB, hiB', ↓reduceIte, add_zero]
  · refine Finset.sum_eq_zero fun B _ ↦ ?_
    split_ifs
    · rw [hc_def]
      dsimp only
      rw [(virS_logAct_homogeneous ω hω0 hω1 B i j).coeff_eq_zero hdeg, smul_zero]
    · rfl

omit [Algebra ℚ R] in
/-- **Activities restrict across a disjoint union**: if the weight factorises across
`A₁ ⊔ A₂`, the activities of `A₁ ∪ A₂` on `A₁` are those of `A₁`. -/
theorem virS_act_union (ω : Finset W → R) (hω0 : ω ∅ = 1) (hω1 : ∀ i, ω {i} = 1) (τ : W → R)
    (A₁ A₂ : Finset W) (hd : Disjoint A₁ A₂)
    (hmul : ∀ S ⊆ A₁ ∪ A₂, ω S = ω (S ∩ A₁) * ω (S ∩ A₂)) (i : W) (hi : i ∈ A₁) :
    virS_act ω τ (A₁ ∪ A₂) i = virS_act ω τ A₁ i := by
  have h := virS_act_eq ω hω0 hω1 τ A₁ _ (virS_aux_glue_isAct_union ω τ A₁ A₂ hd hmul hω0 _
    (virS_act_spec ω hω0 hω1 τ (A₁ ∪ A₂)))
  rw [h]
  simp only [hi, ↓reduceIte]

omit [Algebra ℚ R] in
/-- **Activities at a cut vertex**: if `A₁ ∩ A₂ = {v}` and the weight factorises, the activities
of `A₁ ∪ A₂` at the sites `i ≠ v` of `A₁` are those of `A₁`. -/
theorem virS_act_glue (ω : Finset W → R) (hω0 : ω ∅ = 1) (hω1 : ∀ i, ω {i} = 1) (τ : W → R)
    (A₁ A₂ : Finset W) (v : W) (hI : A₁ ∩ A₂ = {v})
    (hmul : ∀ S ⊆ A₁ ∪ A₂, ω S = ω (S ∩ A₁) * ω (S ∩ A₂)) (i : W) (hi : i ∈ A₁)
    (hiv : i ≠ v) :
    virS_act ω τ (A₁ ∪ A₂) i = virS_act ω τ A₁ i := by
  have h := virS_act_eq ω hω0 hω1 τ A₁ _ (virS_aux_glue_isAct_cut ω hω0 hω1 τ A₁ A₂ v hI hmul _
    (virS_act_spec ω hω0 hω1 τ (A₁ ∪ A₂))).1
  rw [h]
  simp only [virS_aux_glue_msg, hi, hiv, ↓reduceIte]

omit [Algebra ℚ R] in
/-- The activity of the single site `{v}` at a cut vertex: `u_v R_v^{(1)} R_v^{(2)} /
(Q_0^{(1)} Q_0^{(2)})`, with `u` the activities of `A₁ ∪ A₂`. -/
private theorem virS_aux_glue_act_single (ω : Finset W → R) (hω0 : ω ∅ = 1)
    (hω1 : ∀ i, ω {i} = 1) (τ : W → R) (A₁ A₂ : Finset W) (v : W) (hI : A₁ ∩ A₂ = {v})
    (hmul : ∀ S ⊆ A₁ ∪ A₂, ω S = ω (S ∩ A₁) * ω (S ∩ A₂)) :
    virS_act ω τ {v} v = virS_act ω τ (A₁ ∪ A₂) v *
      virS_Qd ω A₁ (virS_z τ (virS_act ω τ (A₁ ∪ A₂))) v *
      PowerSeries.invOfUnit (virS_Q ω (A₁.erase v) (virS_z τ (virS_act ω τ (A₁ ∪ A₂)))) 1 *
      virS_Qd ω A₂ (virS_z τ (virS_act ω τ (A₁ ∪ A₂))) v *
      PowerSeries.invOfUnit (virS_Q ω (A₂.erase v) (virS_z τ (virS_act ω τ (A₁ ∪ A₂)))) 1 := by
  have hv : v ∈ A₁ ∩ A₂ := hI ▸ Finset.mem_singleton_self v
  have hv₁ : v ∈ A₁ := (Finset.mem_inter.mp hv).1
  have hv₂ : v ∈ A₂ := (Finset.mem_inter.mp hv).2
  set u := virS_act ω τ (A₁ ∪ A₂) with hu_def
  have hu := virS_act_spec ω hω0 hω1 τ (A₁ ∪ A₂)
  set z := virS_z τ u with hz_def
  set Q₁ := virS_Q ω (A₁.erase v) z with hQ₁_def
  set Q₂ := virS_Q ω (A₂.erase v) z with hQ₂_def
  set R₁ := virS_Qd ω A₁ z v with hR₁_def
  set R₂ := virS_Qd ω A₂ z v with hR₂_def
  set ι₁ := PowerSeries.invOfUnit Q₁ 1 with hι₁_def
  set ι₂ := PowerSeries.invOfUnit Q₂ 1 with hι₂_def
  have hcQ : ∀ B : Finset W, PowerSeries.constantCoeff (virS_Q ω B z) = 1 :=
    fun B ↦ by rw [hz_def, virS_aux_glue_constantCoeff_Q, hω0]
  have hcR : ∀ B : Finset W, PowerSeries.constantCoeff (virS_Qd ω B z v) = 1 := fun B ↦ by
    rw [hz_def, virS_aux_glue_Qd_eq, virS_aux_glue_constantCoeff_Q]
    simp [hω1]
  have hcι : ∀ f : PowerSeries R, PowerSeries.constantCoeff (PowerSeries.invOfUnit f 1) = 1 :=
    fun f ↦ by rw [PowerSeries.constantCoeff_invOfUnit, inv_one, Units.val_one]
  have hcm : ∀ f g : PowerSeries R, PowerSeries.constantCoeff f = 1 →
      PowerSeries.constantCoeff g = 1 → PowerSeries.constantCoeff (f * g) = 1 :=
    fun f g hf hg ↦ by rw [map_mul, hf, hg, one_mul]
  have hι₁ : Q₁ * ι₁ = 1 :=
    PowerSeries.mul_invOfUnit _ _ (by rw [hcQ, Units.val_one])
  have hι₂ : Q₂ * ι₂ = 1 :=
    PowerSeries.mul_invOfUnit _ _ (by rw [hcQ, Units.val_one])
  have hcu : PowerSeries.constantCoeff (u v) = 1 := hu.1 v
  set w : W → PowerSeries R := fun i ↦ if i = v then u v * R₁ * ι₁ * R₂ * ι₂ else 1 with hw_def
  have hQv : u v * (R₁ * R₂) = virS_Q ω (A₁ ∪ A₂) z := by
    rw [← virS_aux_glue_Qd_cut ω A₁ A₂ v hI hmul z]
    exact hu.2.2 v (Finset.mem_union_left _ hv₁)
  have hQsplit : virS_Q ω (A₁ ∪ A₂) z = Q₁ * Q₂ + z v * (R₁ * R₂) := by
    rw [virS_aux_glue_union_eq A₁ A₂ v hv₁ hv₂, virS_aux_glue_Q_cut ω ω ω _ _ v ?_
      (Finset.notMem_erase v A₁) (Finset.notMem_erase v A₂) ?_ z,
      Finset.insert_erase hv₁, Finset.insert_erase hv₂]
    · rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      have hx : x ∈ A₁ ∩ A₂ :=
        Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hx₁, Finset.mem_of_mem_erase hx₂⟩
      rw [hI, Finset.mem_singleton] at hx
      exact (Finset.mem_erase.mp hx₁).1 hx
    · intro S hS
      rw [Finset.insert_erase hv₁, Finset.insert_erase hv₂]
      exact hmul S (virS_aux_glue_union_eq A₁ A₂ v hv₁ hv₂ ▸ hS)
  have hzv : z v = PowerSeries.X * PowerSeries.C (τ v) * u v := rfl
  have hactv : virS_IsAct ω τ {v} w := by
    refine ⟨fun i ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · simp only [hw_def]
      split_ifs
      · exact hcm _ _ (hcm _ _ (hcm _ _ (hcm _ _ hcu (hcR A₁)) (hcι _)) (hcR A₂)) (hcι _)
      · exact map_one _
    · simp only [hw_def, Finset.mem_singleton.not.mp hi, ↓reduceIte]
    · rw [Finset.mem_singleton] at hi
      subst hi
      have e : ({i} : Finset W) = insert i ∅ := rfl
      rw [e, virS_aux_glue_Q_insert ω ∅ i (Finset.notMem_empty i)]
      simp only [virS_Q, virS_Qd, Finset.erase_singleton, Finset.powerset_empty,
        Finset.sum_singleton, Finset.prod_empty, Finset.insert_empty, hω0, hω1, map_one, mul_one]
      have hwi : w i = u i * R₁ * ι₁ * R₂ * ι₂ := by simp only [hw_def, ↓reduceIte]
      rw [show virS_z τ w i = PowerSeries.X * PowerSeries.C (τ i) * w i from rfl, hwi]
      linear_combination (ι₁ * ι₂) * (hQv.trans hQsplit) + (ι₁ * ι₂ * R₁ * R₂) * hzv +
        (ι₂ * Q₂) * hι₁ + hι₂
  rw [virS_act_eq ω hω0 hω1 τ {v} w hactv]
  simp only [hw_def, ↓reduceIte]

/-- **Logarithmic activities at a cut vertex**: if `A₁ ∩ A₂ = {v}` and the weight factorises,
`log u_v^{A₁ ∪ A₂} = log u_v^{A₁} + log u_v^{A₂} - log u_v^{{v}}`. -/
theorem virS_logAct_glue (ω : Finset W → R) (hω0 : ω ∅ = 1) (hω1 : ∀ i, ω {i} = 1)
    (τ : W → R) (A₁ A₂ : Finset W) (v : W) (hI : A₁ ∩ A₂ = {v})
    (hmul : ∀ S ⊆ A₁ ∪ A₂, ω S = ω (S ∩ A₁) * ω (S ∩ A₂)) :
    PowerSeries.logOf (virS_act ω τ (A₁ ∪ A₂) v) =
      PowerSeries.logOf (virS_act ω τ A₁ v) + PowerSeries.logOf (virS_act ω τ A₂ v) -
        PowerSeries.logOf (virS_act ω τ {v} v) := by
  have hv : v ∈ A₁ ∩ A₂ := hI ▸ Finset.mem_singleton_self v
  have hv₁ : v ∈ A₁ := (Finset.mem_inter.mp hv).1
  have hv₂ : v ∈ A₂ := (Finset.mem_inter.mp hv).2
  have hI' : A₂ ∩ A₁ = {v} := by rw [Finset.inter_comm, hI]
  have hmul' : ∀ S ⊆ A₂ ∪ A₁, ω S = ω (S ∩ A₂) * ω (S ∩ A₁) := fun S hS ↦ by
    rw [hmul S (Finset.union_comm A₂ A₁ ▸ hS), mul_comm]
  have hsingle := virS_aux_glue_act_single ω hω0 hω1 τ A₁ A₂ v hI hmul
  set u := virS_act ω τ (A₁ ∪ A₂) with hu_def
  have hu := virS_act_spec ω hω0 hω1 τ (A₁ ∪ A₂)
  have hu' : virS_IsAct ω τ (A₂ ∪ A₁) u := Finset.union_comm A₁ A₂ ▸ hu
  have h₁ := virS_act_eq ω hω0 hω1 τ A₁ _
    (virS_aux_glue_isAct_cut ω hω0 hω1 τ A₁ A₂ v hI hmul u hu).1
  have h₂ := virS_act_eq ω hω0 hω1 τ A₂ _
    (virS_aux_glue_isAct_cut ω hω0 hω1 τ A₂ A₁ v hI' hmul' u hu').1
  set z := virS_z τ u with hz_def
  set R₁ := virS_Qd ω A₁ z v with hR₁_def
  set R₂ := virS_Qd ω A₂ z v with hR₂_def
  set ι₁ := PowerSeries.invOfUnit (virS_Q ω (A₁.erase v) z) 1 with hι₁_def
  set ι₂ := PowerSeries.invOfUnit (virS_Q ω (A₂.erase v) z) 1 with hι₂_def
  have hm₁ : virS_act ω τ A₁ v = u v * R₂ * ι₂ := by
    rw [h₁]
    simp only [virS_aux_glue_msg, hv₁, ↓reduceIte]
    rfl
  have hm₂ : virS_act ω τ A₂ v = u v * R₁ * ι₁ := by
    rw [h₂]
    simp only [virS_aux_glue_msg, hv₂, ↓reduceIte]
    rfl
  have hcR : ∀ B : Finset W, PowerSeries.constantCoeff (virS_Qd ω B z v) = 1 := fun B ↦ by
    rw [hz_def, virS_aux_glue_Qd_eq, virS_aux_glue_constantCoeff_Q]
    simp [hω1]
  have hcι : ∀ f : PowerSeries R, PowerSeries.constantCoeff (PowerSeries.invOfUnit f 1) = 1 :=
    fun f ↦ by rw [PowerSeries.constantCoeff_invOfUnit, inv_one, Units.val_one]
  have hcm : ∀ f g : PowerSeries R, PowerSeries.constantCoeff f = 1 →
      PowerSeries.constantCoeff g = 1 → PowerSeries.constantCoeff (f * g) = 1 :=
    fun f g hf hg ↦ by rw [map_mul, hf, hg, one_mul]
  have hcu : PowerSeries.constantCoeff (u v) = 1 := hu.1 v
  have hcuR₁ := hcm _ _ hcu (hcR A₁)
  have hcuR₂ := hcm _ _ hcu (hcR A₂)
  have c₁ := hcm _ _ hcuR₁ (hcι (virS_Q ω (A₁.erase v) z))
  have c₂ := hcm _ _ c₁ (hcR A₂)
  rw [hm₁, hm₂, hsingle, virS_aux_glue_logOf_mul _ _ hcuR₂ (hcι _),
    virS_aux_glue_logOf_mul _ _ hcu (hcR _), virS_aux_glue_logOf_mul _ _ hcuR₁ (hcι _),
    virS_aux_glue_logOf_mul _ _ hcu (hcR _), virS_aux_glue_logOf_mul _ _ c₂ (hcι _),
    virS_aux_glue_logOf_mul _ _ c₁ (hcR _), virS_aux_glue_logOf_mul _ _ hcuR₁ (hcι _),
    virS_aux_glue_logOf_mul _ _ hcu (hcR _)]
  ring

end glue

end

end Ising3D
