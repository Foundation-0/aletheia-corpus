import Ising.PaperII.Virial.Shells.Legendre

set_option autoImplicit false

/-!
# The virial shell identity and the central-inversion join, part 3 of 9: `VirSMap`

Statements designed on 17 December 2026 for the order-34 pipeline of the hand-off repository
(lemmas L1 and L6 of the research note `report/supporting/numerics_2026_12_17`); the plan is in the
evidence folder `paper2_2026_12_17/design_virial`. Conventions (from the first part):
see `VirSFix`.
-/

open Polynomial

namespace Ising3D

noncomputable section

/-! ### Functoriality, restriction, homogeneity, support (L1.2 - L1.7) -/

section structure_

variable {W : Type*} [DecidableEq W] {R : Type*} [CommRing R] [Algebra ℚ R]

omit [DecidableEq W] [Algebra ℚ R] in
/-- `Q_Λ(ρ τ u)` has constant term `ω ∅`. -/
private theorem virS_aux_map_constantCoeff_Q (ω : Finset W → R) (τ : W → R) (Λ : Finset W)
    (u : W → PowerSeries R) :
    PowerSeries.constantCoeff (virS_Q ω Λ (virS_z τ u)) = ω ∅ := by
  simp only [virS_Q, map_sum, map_mul, map_prod, virS_z, mul_assoc, PowerSeries.constantCoeff_X,
    zero_mul]
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro S _ hS
    obtain ⟨k, hk⟩ := Finset.nonempty_of_ne_empty hS
    rw [Finset.prod_eq_zero hk rfl, mul_zero]
  · simp

omit [DecidableEq W] [Algebra ℚ R] in
/-- A ring map `Ψ` of power series that acts on constants by `φ` and sends `ρ` to `c ρ` carries
`Q_Λ(ρ τ u)` to `Q_Λ` of the image weight at the activities `ρ (c φ(τ)) Ψ(u)`. -/
private theorem virS_aux_map_Q_hom {R' : Type*} [CommRing R']
    (Ψ : PowerSeries R →+* PowerSeries R') (φ : R →+* R') (c : R')
    (hC : ∀ a, Ψ (PowerSeries.C a) = PowerSeries.C (φ a))
    (hX : Ψ PowerSeries.X = PowerSeries.C c * PowerSeries.X)
    (ω : Finset W → R) (τ : W → R) (Λ : Finset W) (u : W → PowerSeries R) :
    Ψ (virS_Q ω Λ (virS_z τ u)) =
      virS_Q (fun S ↦ φ (ω S)) Λ (virS_z (fun i ↦ c * φ (τ i)) fun i ↦ Ψ (u i)) := by
  unfold virS_Q virS_z
  rw [map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [map_mul, map_prod, PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply, hC]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_mul, hX, hC, map_mul]
  ring

omit [Algebra ℚ R] in
/-- The same for `R_i`. -/
private theorem virS_aux_map_Qd_hom {R' : Type*} [CommRing R']
    (Ψ : PowerSeries R →+* PowerSeries R') (φ : R →+* R') (c : R')
    (hC : ∀ a, Ψ (PowerSeries.C a) = PowerSeries.C (φ a))
    (hX : Ψ PowerSeries.X = PowerSeries.C c * PowerSeries.X)
    (ω : Finset W → R) (τ : W → R) (Λ : Finset W) (u : W → PowerSeries R) (i : W) :
    Ψ (virS_Qd ω Λ (virS_z τ u) i) =
      virS_Qd (fun S ↦ φ (ω S)) Λ (virS_z (fun i ↦ c * φ (τ i)) fun i ↦ Ψ (u i)) i := by
  unfold virS_Qd virS_z
  rw [map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [map_mul, map_prod, PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply, hC]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_mul, hX, hC, map_mul]
  ring

omit [Algebra ℚ R] in
/-- The equations of the activities are transported by such a ring map. -/
private theorem virS_aux_map_isAct_hom {R' : Type*} [CommRing R']
    (Ψ : PowerSeries R →+* PowerSeries R') (φ : R →+* R') (c : R')
    (hC : ∀ a, Ψ (PowerSeries.C a) = PowerSeries.C (φ a))
    (hX : Ψ PowerSeries.X = PowerSeries.C c * PowerSeries.X)
    (h0 : ∀ f, PowerSeries.constantCoeff (Ψ f) = φ (PowerSeries.constantCoeff f))
    (ω : Finset W → R) (τ : W → R) (Λ : Finset W) (u : W → PowerSeries R)
    (hu : virS_IsAct ω τ Λ u) :
    virS_IsAct (fun S ↦ φ (ω S)) (fun i ↦ c * φ (τ i)) Λ fun i ↦ Ψ (u i) := by
  obtain ⟨hu0, hoff, heq⟩ := hu
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [h0, hu0, map_one]
  · simp only [hoff i hi, map_one]
  · rw [← virS_aux_map_Q_hom Ψ φ c hC hX, ← virS_aux_map_Qd_hom Ψ φ c hC hX, ← map_mul,
      heq i hi]

/-- **Transport of the fixed-density free energy** along a ring map `Ψ` of power series that
acts on constants by `φ`, sends `ρ` to `c ρ` and commutes with the logarithm. -/
private theorem virS_aux_map_F_hom {R' : Type*} [CommRing R'] [Algebra ℚ R']
    (Ψ : PowerSeries R →+* PowerSeries R') (φ : R →+* R') (c : R')
    (hC : ∀ a, Ψ (PowerSeries.C a) = PowerSeries.C (φ a))
    (hX : Ψ PowerSeries.X = PowerSeries.C c * PowerSeries.X)
    (h0 : ∀ f, PowerSeries.constantCoeff (Ψ f) = φ (PowerSeries.constantCoeff f))
    (hlog : ∀ f, PowerSeries.constantCoeff f = 1 →
      Ψ (PowerSeries.logOf f) = PowerSeries.logOf (Ψ f))
    (ω : Finset W → R) (hω0 : ω ∅ = 1) (hω1 : ∀ i, ω {i} = 1) (τ : W → R) (Λ : Finset W) :
    Ψ (virS_F ω τ Λ) = virS_F (fun S ↦ φ (ω S)) (fun i ↦ c * φ (τ i)) Λ := by
  have hspec := virS_act_spec ω hω0 hω1 τ Λ
  have hact : virS_act (fun S ↦ φ (ω S)) (fun i ↦ c * φ (τ i)) Λ =
      fun i ↦ Ψ (virS_act ω τ Λ i) :=
    virS_act_eq _ (by rw [hω0, map_one]) (fun i ↦ by rw [hω1, map_one]) _ _ _
      (virS_aux_map_isAct_hom Ψ φ c hC hX h0 ω τ Λ _ hspec)
  rw [virS_F, virS_F, hact, virS_Fat, virS_Fat, map_sub, map_sum,
    hlog _ (by rw [virS_aux_map_constantCoeff_Q, hω0]), virS_aux_map_Q_hom Ψ φ c hC hX]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_mul, hX, hC, hlog _ (hspec.1 i), map_mul]
  ring

/-- The formal logarithm commutes with ring maps (series with constant term one). -/
private theorem virS_aux_map_logOf {A B : Type*} [CommRing A] [Algebra ℚ A] [CommRing B]
    [Algebra ℚ B] (h : A →+* B) (f : PowerSeries A) (hf : PowerSeries.constantCoeff f = 1) :
    PowerSeries.map h (PowerSeries.logOf f) = PowerSeries.logOf (PowerSeries.map h f) := by
  have hs : PowerSeries.HasSubst (f - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by rw [map_sub, hf, map_one, sub_self])
  have h1 := PowerSeries.map_subst (h := h) hs (PowerSeries.log A)
  rw [PowerSeries.map_log, map_sub, map_one] at h1
  rw [PowerSeries.logOf_eq, PowerSeries.logOf_eq]
  exact h1

/-- **L1.2.** The transform commutes with ring maps (applied to the weight and the profile). -/
theorem virS_F_map {R' : Type*} [CommRing R'] [Algebra ℚ R'] (φ : R →+* R')
    (ω : Finset W → R) (hω0 : ω ∅ = 1) (hω1 : ∀ i, ω {i} = 1) (τ : W → R) (Λ : Finset W) :
    PowerSeries.map φ (virS_F ω τ Λ) = virS_F (fun S ↦ φ (ω S)) (fun i ↦ φ (τ i)) Λ := by
  have h := virS_aux_map_F_hom (PowerSeries.map φ) φ 1 (fun a ↦ PowerSeries.map_C φ a)
    (by rw [PowerSeries.map_X, map_one, one_mul])
    (fun f ↦ by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply])
    (fun f hf ↦ virS_aux_map_logOf φ f hf)
    ω hω0 hω1 τ Λ
  simpa only [one_mul] using h

omit [DecidableEq W] [Algebra ℚ R] in
/-- `Q_Λ(z) = Q_B(z)` when the activities vanish on `Λ \ B`. -/
private theorem virS_aux_map_Q_restrict (ω : Finset W → R) {B Λ : Finset W} (hB : B ⊆ Λ)
    (z : W → PowerSeries R) (hz : ∀ j ∈ Λ, j ∉ B → z j = 0) :
    virS_Q ω Λ z = virS_Q ω B z := by
  unfold virS_Q
  refine (Finset.sum_subset (Finset.powerset_mono.2 hB) fun S hS hSB ↦ ?_).symm
  rw [Finset.mem_powerset] at hS hSB
  obtain ⟨j, hjS, hjB⟩ := Finset.not_subset.1 hSB
  rw [Finset.prod_eq_zero hjS (hz j (hS hjS) hjB), mul_zero]

omit [Algebra ℚ R] in
/-- `R_i^Λ(z) = R_i^B(z)` when the activities vanish on `Λ \ B`. -/
private theorem virS_aux_map_Qd_restrict (ω : Finset W → R) {B Λ : Finset W} (hB : B ⊆ Λ)
    (z : W → PowerSeries R) (hz : ∀ j ∈ Λ, j ∉ B → z j = 0) (i : W) :
    virS_Qd ω Λ z i = virS_Qd ω B z i := by
  unfold virS_Qd
  refine (Finset.sum_subset (Finset.powerset_mono.2 (Finset.erase_subset_erase i hB))
    fun S hS hSB ↦ ?_).symm
  rw [Finset.mem_powerset] at hS hSB
  obtain ⟨j, hjS, hjB⟩ := Finset.not_subset.1 hSB
  have hjΛ := Finset.mem_erase.1 (hS hjS)
  rw [Finset.prod_eq_zero hjS (hz j hjΛ.2 fun h ↦ hjB (Finset.mem_erase.2 ⟨hjΛ.1, h⟩)),
    mul_zero]

/-- **L1.3, restriction.** If the density vanishes on `Λ \ B`, the sites of `Λ \ B` decouple:
`F_Λ = F_B`. -/
theorem virS_F_restrict (ω : Finset W → R) (hω0 : ω ∅ = 1) (hω1 : ∀ i, ω {i} = 1)
    (τ : W → R) {B Λ : Finset W} (hB : B ⊆ Λ) (hτ : ∀ i ∈ Λ, i ∉ B → τ i = 0) :
    virS_F ω τ Λ = virS_F ω τ B := by
  have hspec := virS_act_spec ω hω0 hω1 τ Λ
  let v : W → PowerSeries R := fun i ↦ if i ∈ B then virS_act ω τ Λ i else 1
  have hzv : virS_z τ v = virS_z τ (virS_act ω τ Λ) := by
    funext j
    by_cases hjB : j ∈ B
    · simp [virS_z, v, hjB]
    · by_cases hjΛ : j ∈ Λ
      · simp [virS_z, v, hjB, hτ j hjΛ hjB]
      · simp [virS_z, v, hjB, hspec.2.1 j hjΛ]
  have hz0 : ∀ j ∈ Λ, j ∉ B → virS_z τ (virS_act ω τ Λ) j = 0 := fun j hj hjB ↦ by
    simp [virS_z, hτ j hj hjB]
  have hv : virS_IsAct ω τ B v := by
    refine ⟨fun i ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · by_cases h : i ∈ B
      · simp only [v, h, ↓reduceIte]
        exact hspec.1 i
      · simp [v, h]
    · simp [v, hi]
    · rw [hzv, ← virS_aux_map_Q_restrict ω hB _ hz0, ← virS_aux_map_Qd_restrict ω hB _ hz0]
      simp only [v, hi, ↓reduceIte]
      exact hspec.2.2 i (hB hi)
  rw [virS_F, virS_F, virS_act_eq ω hω0 hω1 τ B v hv, virS_Fat, virS_Fat, hzv,
    ← virS_aux_map_Q_restrict ω hB _ hz0]
  congr 1
  rw [← Finset.sum_subset hB fun i hi hiB ↦ by rw [hτ i hi hiB, map_zero, mul_zero, zero_mul]]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp only [v, hi, ↓reduceIte]

omit [DecidableEq W] [Algebra ℚ R] in
/-- `Q` is carried by an injection that preserves the weights and the activities. -/
private theorem virS_aux_map_Q_image {W' : Type*} [DecidableEq W'] (ω : Finset W → R)
    (ω' : Finset W' → R) (f : W → W') (Λ : Finset W) (hf : Set.InjOn f Λ)
    (hω : ∀ S ⊆ Λ, ω' (S.image f) = ω S) (z : W → PowerSeries R) (z' : W' → PowerSeries R)
    (hz : ∀ i ∈ Λ, z' (f i) = z i) :
    virS_Q ω' (Λ.image f) z' = virS_Q ω Λ z := by
  rw [virS_Q, virS_Q, Finset.powerset_image,
    Finset.sum_image (exAH_image_injOn_powerset f Λ hf)]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hSΛ := Finset.mem_powerset.1 hS
  rw [hω S hSΛ, Finset.prod_image fun a ha b hb hab ↦ hf (hSΛ ha) (hSΛ hb) hab]
  exact congrArg _ (Finset.prod_congr rfl fun i hi ↦ hz i (hSΛ hi))

omit [Algebra ℚ R] in
/-- The same for `R_i`, at the image `f i` of a site `i ∈ Λ`. -/
private theorem virS_aux_map_Qd_image {W' : Type*} [DecidableEq W'] (ω : Finset W → R)
    (ω' : Finset W' → R) (f : W → W') (Λ : Finset W) (hf : Set.InjOn f Λ)
    (hω : ∀ S ⊆ Λ, ω' (S.image f) = ω S) (z : W → PowerSeries R) (z' : W' → PowerSeries R)
    (hz : ∀ i ∈ Λ, z' (f i) = z i) {i : W} (hi : i ∈ Λ) :
    virS_Qd ω' (Λ.image f) z' (f i) = virS_Qd ω Λ z i := by
  have he : (Λ.image f).erase (f i) = (Λ.erase i).image f := by
    ext y
    simp only [Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨hy, a, ha, rfl⟩
      exact ⟨a, ⟨fun h ↦ hy (h ▸ rfl), ha⟩, rfl⟩
    · rintro ⟨a, ⟨hai, ha⟩, rfl⟩
      exact ⟨fun h ↦ hai (hf ha hi h), a, ha, rfl⟩
  have hf' : Set.InjOn f (Λ.erase i : Finset W) :=
    hf.mono (Finset.coe_subset.2 (Finset.erase_subset i Λ))
  rw [virS_Qd, virS_Qd, he, Finset.powerset_image,
    Finset.sum_image (exAH_image_injOn_powerset f _ hf')]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hTΛ : T ⊆ Λ := (Finset.mem_powerset.1 hT).trans (Finset.erase_subset i Λ)
  rw [← Finset.image_insert, hω _ (Finset.insert_subset hi hTΛ),
    Finset.prod_image fun a ha b hb hab ↦ hf (hTΛ ha) (hTΛ hb) hab]
  exact congrArg _ (Finset.prod_congr rfl fun j hj ↦ hz j (hTΛ hj))

omit [DecidableEq W] [Algebra ℚ R] in
open Classical in
/-- The transported activities: `u'(f i) = u i` on `f(Λ)`, and `1` elsewhere. -/
private def virS_aux_map_transport {W' : Type*} (f : W → W') (Λ : Finset W)
    (u : W → PowerSeries R) (j : W') : PowerSeries R :=
  if h : ∃ i ∈ Λ, f i = j then u h.choose else 1

omit [DecidableEq W] [Algebra ℚ R] in
/-- The transported activities at an image point. -/
private theorem virS_aux_map_transport_apply {W' : Type*} (f : W → W') (Λ : Finset W)
    (hf : Set.InjOn f Λ) (u : W → PowerSeries R) {i : W} (hi : i ∈ Λ) :
    virS_aux_map_transport f Λ u (f i) = u i := by
  unfold virS_aux_map_transport
  split_ifs with h
  · exact congrArg u (hf h.choose_spec.1 hi h.choose_spec.2)
  · exact absurd ⟨i, hi, rfl⟩ h

omit [Algebra ℚ R] in
/-- The transported activities solve the equations of the image. -/
private theorem virS_aux_map_isAct_image {W' : Type*} [DecidableEq W'] (ω : Finset W → R)
    (ω' : Finset W' → R) (τ : W → R) (τ' : W' → R) (f : W → W') (Λ : Finset W)
    (hf : Set.InjOn f Λ) (hω : ∀ S ⊆ Λ, ω' (S.image f) = ω S) (hτ : ∀ i ∈ Λ, τ' (f i) = τ i)
    (u : W → PowerSeries R) (hu : virS_IsAct ω τ Λ u) :
    virS_IsAct ω' τ' (Λ.image f) (virS_aux_map_transport f Λ u) := by
  have hz : ∀ i ∈ Λ, virS_z τ' (virS_aux_map_transport f Λ u) (f i) = virS_z τ u i :=
    fun i hi ↦ by rw [virS_z, virS_z, hτ i hi, virS_aux_map_transport_apply f Λ hf u hi]
  refine ⟨fun j ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · rw [virS_aux_map_transport]
    split_ifs with h
    · exact hu.1 _
    · exact map_one _
  · rw [virS_aux_map_transport]
    split_ifs with h
    · obtain ⟨i, hi, rfl⟩ := h
      exact absurd (Finset.mem_image_of_mem f hi) hj
    · rfl
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
    rw [virS_aux_map_transport_apply f Λ hf u hi,
      virS_aux_map_Qd_image ω ω' f Λ hf hω _ _ hz hi, virS_aux_map_Q_image ω ω' f Λ hf hω _ _ hz]
    exact hu.2.2 i hi

omit [Algebra ℚ R] in
/-- **Activity transport.** The fixed-density activities of the image are the transported
activities. -/
private theorem virS_aux_map_act_image {W' : Type*} [DecidableEq W'] (ω : Finset W → R)
    (ω' : Finset W' → R) (hω0 : ω ∅ = 1) (hω1 : ∀ i, ω {i} = 1) (hω0' : ω' ∅ = 1)
    (hω1' : ∀ i, ω' {i} = 1) (τ : W → R) (τ' : W' → R) (f : W → W') (Λ : Finset W)
    (hf : Set.InjOn f Λ) (hω : ∀ S ⊆ Λ, ω' (S.image f) = ω S) (hτ : ∀ i ∈ Λ, τ' (f i) = τ i) :
    virS_act ω' τ' (Λ.image f) = virS_aux_map_transport f Λ (virS_act ω τ Λ) :=
  virS_act_eq ω' hω0' hω1' τ' _ _ (virS_aux_map_isAct_image ω ω' τ τ' f Λ hf hω hτ _
    (virS_act_spec ω hω0 hω1 τ Λ))

/-- **L1.4, invariance.** An injection that preserves the weights of the subsets of `Λ` and the
profile carries `F_Λ` to the image (graph isomorphisms, translations, axis permutations, the
central inversion of a box, the lift from the torus). -/
theorem virS_F_image {W' : Type*} [DecidableEq W'] (ω : Finset W → R) (ω' : Finset W' → R)
    (hω0 : ω ∅ = 1) (hω1 : ∀ i, ω {i} = 1) (hω0' : ω' ∅ = 1) (hω1' : ∀ i, ω' {i} = 1)
    (τ : W → R) (τ' : W' → R) (f : W → W') (Λ : Finset W) (hf : Set.InjOn f Λ)
    (hω : ∀ S ⊆ Λ, ω' (S.image f) = ω S) (hτ : ∀ i ∈ Λ, τ' (f i) = τ i) :
    virS_F ω' τ' (Λ.image f) = virS_F ω τ Λ := by
  have hz : ∀ i ∈ Λ, virS_z τ' (virS_aux_map_transport f Λ (virS_act ω τ Λ)) (f i) =
      virS_z τ (virS_act ω τ Λ) i :=
    fun i hi ↦ by rw [virS_z, virS_z, hτ i hi, virS_aux_map_transport_apply f Λ hf _ hi]
  rw [virS_F, virS_F, virS_aux_map_act_image ω ω' hω0 hω1 hω0' hω1' τ τ' f Λ hf hω hτ,
    virS_Fat, virS_Fat, virS_aux_map_Q_image ω ω' f Λ hf hω _ _ hz, Finset.sum_image hf]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [hτ i hi, virS_aux_map_transport_apply f Λ hf _ hi]

/-- The same for the cluster coefficients (from `virS_F_image` on every `B ⊆ A`). -/
theorem virS_V_image {W' : Type*} [DecidableEq W'] (ω : Finset W → R) (ω' : Finset W' → R)
    (hω0 : ω ∅ = 1) (hω1 : ∀ i, ω {i} = 1) (hω0' : ω' ∅ = 1) (hω1' : ∀ i, ω' {i} = 1)
    (τ : W → R) (τ' : W' → R) (f : W → W') (A : Finset W) (hf : Set.InjOn f A)
    (hω : ∀ S ⊆ A, ω' (S.image f) = ω S) (hτ : ∀ i ∈ A, τ' (f i) = τ i) :
    virS_V ω' τ' (A.image f) = virS_V ω τ A := by
  rw [virS_V, virS_V, Finset.powerset_image,
    Finset.sum_image (exAH_image_injOn_powerset f A hf)]
  refine Finset.sum_congr rfl fun D hD ↦ ?_
  have hDA := Finset.mem_powerset.1 hD
  rw [← Finset.image_sdiff_of_injOn hf hDA,
    Finset.card_image_of_injOn (hf.mono (Finset.coe_subset.2 Finset.sdiff_subset)),
    virS_F_image ω ω' hω0 hω1 hω0' hω1' τ τ' f D (hf.mono (Finset.coe_subset.2 hDA))
      (fun S hS ↦ hω S (hS.trans hDA)) fun i hi ↦ hτ i (hDA hi)]

/-- The formal logarithm commutes with the substitution `ρ ↦ c ρ`. -/
private theorem virS_aux_map_logOf_rescale {A : Type*} [CommRing A] [Algebra ℚ A] (a : A)
    {f : PowerSeries A} (hf : PowerSeries.constantCoeff f = 1) :
    PowerSeries.rescale a (PowerSeries.logOf f) =
      PowerSeries.logOf (PowerSeries.rescale a f) := by
  have hd : ∀ g : PowerSeries A, PowerSeries.derivative (R := A) (PowerSeries.rescale a g) =
      PowerSeries.C a * PowerSeries.rescale a (PowerSeries.derivative (R := A) g) := by
    intro g
    ext n
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_rescale, PowerSeries.coeff_derivative]
    ring
  have hc : ∀ g : PowerSeries A, PowerSeries.constantCoeff (PowerSeries.rescale a g) =
      PowerSeries.constantCoeff g := by
    intro g
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  refine p2C_logOf_unique (by rw [hc, hf]) (by rw [hc, PowerSeries.constantCoeff_logOf hf]) ?_
  rw [hd, hd, mul_assoc, ← map_mul, p2C_logOf_deriv hf]

/-- **Scaling the profile rescales the density**: `F_Λ[c τ](ρ) = F_Λ[τ](c ρ)`. -/
private theorem virS_aux_map_F_rescale (ω : Finset W → R) (hω0 : ω ∅ = 1)
    (hω1 : ∀ i, ω {i} = 1) (τ : W → R) (Λ : Finset W) (c : R) :
    virS_F ω (fun i ↦ c * τ i) Λ = PowerSeries.rescale c (virS_F ω τ Λ) := by
  refine (virS_aux_map_F_hom (PowerSeries.rescale c) (RingHom.id R) c (fun a ↦ ?_)
    (PowerSeries.rescale_X c) (fun f ↦ ?_) (fun f hf ↦ virS_aux_map_logOf_rescale c hf)
    ω hω0 hω1 τ Λ).symm
  · ext n
    rcases n with _ | n <;> simp [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, RingHom.id_apply]

omit [DecidableEq W] [Algebra ℚ R] in
/-- The grading map `t_i ↦ s t_i`, `R[t] → R[t][s]`. -/
private def virS_aux_map_grade (W R : Type*) [CommRing R] :
    MvPolynomial W R →+* Polynomial (MvPolynomial W R) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    fun i ↦ Polynomial.X * Polynomial.C (MvPolynomial.X i)

omit [DecidableEq W] [Algebra ℚ R] in
/-- The grading map on a homogeneous polynomial of degree `n`. -/
private theorem virS_aux_map_grade_homogeneous {q : MvPolynomial W R} {n : ℕ}
    (hq : q.IsHomogeneous n) :
    virS_aux_map_grade W R q = Polynomial.C q * Polynomial.X ^ n := by
  conv_rhs => rw [← MvPolynomial.eval₂_eta q]
  rw [virS_aux_map_grade, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq,
    MvPolynomial.eval₂_eq, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  simp only [RingHom.coe_comp, Function.comp_apply, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, map_mul, map_prod, map_pow]
  rw [← hq.degree_eq_sum_deg_support hd]
  ring

omit [DecidableEq W] [Algebra ℚ R] in
/-- The coefficients of the grading map are the homogeneous components. -/
private theorem virS_aux_map_grade_coeff (p : MvPolynomial W R) (m : ℕ) :
    (virS_aux_map_grade W R p).coeff m = MvPolynomial.homogeneousComponent m p := by
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent p]
  simp only [map_sum, virS_aux_map_grade_homogeneous
    (MvPolynomial.homogeneousComponent_isHomogeneous _ p), Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [MvPolynomial.homogeneousComponent_eq_zero]
    rw [Finset.mem_range] at h
    omega

omit [DecidableEq W] [Algebra ℚ R] in
/-- A polynomial whose grading is `p s^k` is homogeneous of degree `k`. -/
private theorem virS_aux_map_isHomogeneous_of_grade (p : MvPolynomial W R) (k : ℕ)
    (h : virS_aux_map_grade W R p = Polynomial.C p * Polynomial.X ^ k) :
    p.IsHomogeneous k := by
  intro d hd
  have hc : (MvPolynomial.homogeneousComponent (d.degree) p).coeff d ≠ 0 := by
    simpa [MvPolynomial.coeff_homogeneousComponent] using hd
  rw [← virS_aux_map_grade_coeff, h, Polynomial.coeff_C_mul_X_pow] at hc
  split_ifs at hc with hk
  · rw [← hk, Finsupp.degree_eq_weight_one, Pi.one_def]
  · exact absurd rfl hc

/-- **L1.5, homogeneity.** With independent site variables `τ_i = t_i` (coefficients in
`R[t_i : i ∈ W]`), `[ρ^k] F_Λ` is homogeneous of degree `k` in the `t_i`: `ρ` only occurs as
`ρ t_i`. -/
theorem virS_F_homogeneous (ω : Finset W → R) (hω0 : ω ∅ = 1) (hω1 : ∀ i, ω {i} = 1)
    (Λ : Finset W) (k : ℕ) :
    (PowerSeries.coeff k (virS_F (fun S ↦ MvPolynomial.C (ω S))
      (fun i ↦ (MvPolynomial.X i : MvPolynomial W R)) Λ)).IsHomogeneous k := by
  have hC0 : MvPolynomial.C (ω ∅) = (1 : MvPolynomial W R) := by rw [hω0, map_one]
  have hC1 : ∀ i, MvPolynomial.C (ω {i}) = (1 : MvPolynomial W R) := fun i ↦ by
    rw [hω1, map_one]
  refine virS_aux_map_isHomogeneous_of_grade _ k ?_
  rw [← PowerSeries.coeff_map, virS_F_map _ _ hC0 hC1]
  have hg : (fun i ↦ virS_aux_map_grade W R (MvPolynomial.X i)) =
      fun i ↦ Polynomial.X * Polynomial.C (MvPolynomial.X i : MvPolynomial W R) := by
    funext i
    simp [virS_aux_map_grade]
  have hw : (fun S ↦ virS_aux_map_grade W R (MvPolynomial.C (ω S))) =
      fun S ↦ Polynomial.C (MvPolynomial.C (ω S) : MvPolynomial W R) := by
    funext S
    simp [virS_aux_map_grade]
  rw [hg, hw, virS_aux_map_F_rescale _ (by rw [hC0, map_one]) (fun i ↦ by rw [hC1, map_one]),
    ← virS_F_map Polynomial.C _ hC0 hC1, PowerSeries.coeff_rescale, PowerSeries.coeff_map,
    mul_comm]

/-- **L1.5', restriction with independent site variables.** Setting `t_j = 0` for `j ∉ B`
(the library's `p2J_restr`) turns `F_Λ` into `F_B`. -/
theorem virS_F_restr (ω : Finset W → R) (hω0 : ω ∅ = 1) (hω1 : ∀ i, ω {i} = 1)
    {B Λ : Finset W} (hB : B ⊆ Λ) :
    PowerSeries.map (p2J_restr R B) (virS_F (fun S ↦ MvPolynomial.C (ω S))
      (fun i ↦ (MvPolynomial.X i : MvPolynomial W R)) Λ) =
      virS_F (fun S ↦ MvPolynomial.C (ω S)) (fun i ↦ (MvPolynomial.X i : MvPolynomial W R)) B := by
  have hC0 : MvPolynomial.C (ω ∅) = (1 : MvPolynomial W R) := by rw [hω0, map_one]
  have hC1 : ∀ i, MvPolynomial.C (ω {i}) = (1 : MvPolynomial W R) := fun i ↦ by
    rw [hω1, map_one]
  have hw : (fun S ↦ p2J_restr R B (MvPolynomial.C (ω S))) =
      fun S ↦ (MvPolynomial.C (ω S) : MvPolynomial W R) := by
    funext S
    simp [p2J_restr]
  rw [virS_F_map _ _ hC0 hC1, hw, virS_F_restrict _ hC0 hC1 _ hB fun i _ hiB ↦ by
    simp [p2J_restr, hiB]]
  have h := virS_F_image (fun S ↦ MvPolynomial.C (ω S)) (fun S ↦ MvPolynomial.C (ω S))
    hC0 hC1 hC0 hC1 (fun i ↦ (MvPolynomial.X i : MvPolynomial W R))
    (fun i ↦ p2J_restr R B (MvPolynomial.X i)) id B (Set.injOn_id _)
    (fun S _ ↦ by rw [Finset.image_id]) fun i hi ↦ by simp [p2J_restr, hi]
  rwa [Finset.image_id] at h

/-- **L1.6 with independent site variables**: `[ρ^k] V(A) = 0` for `k < |A|`, since every
monomial of it has support `A` and degree `k`. -/
private theorem virS_aux_map_coeff_mvV (ω : Finset W → R) (hω0 : ω ∅ = 1)
    (hω1 : ∀ i, ω {i} = 1) (A : Finset W) (k : ℕ) (hk : k < A.card) :
    PowerSeries.coeff k (virS_V (fun S ↦ MvPolynomial.C (ω S))
      (fun i ↦ (MvPolynomial.X i : MvPolynomial W R)) A) = 0 := by
  ext e
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  have hF : ∀ D ∈ A.powerset, (PowerSeries.coeff k (virS_F (fun S ↦ MvPolynomial.C (ω S))
      (fun i ↦ (MvPolynomial.X i : MvPolynomial W R)) D)).coeff e =
      if e.support ⊆ D then (PowerSeries.coeff k (virS_F (fun S ↦ MvPolynomial.C (ω S))
        (fun i ↦ (MvPolynomial.X i : MvPolynomial W R)) A)).coeff e else 0 := by
    intro D hD
    rw [← virS_F_restr ω hω0 hω1 (Finset.mem_powerset.1 hD), PowerSeries.coeff_map,
      p2J_coeff_restr]
  have hsum : (PowerSeries.coeff k (virS_V (fun S ↦ MvPolynomial.C (ω S))
      (fun i ↦ (MvPolynomial.X i : MvPolynomial W R)) A)).coeff e =
      (∑ D ∈ A.powerset.filter (fun D ↦ e.support ⊆ D), (-1 : ℤ) ^ (A \ D).card) •
        (PowerSeries.coeff k (virS_F (fun S ↦ MvPolynomial.C (ω S))
          (fun i ↦ (MvPolynomial.X i : MvPolynomial W R)) A)).coeff e := by
    rw [virS_V, map_sum, MvPolynomial.coeff_sum, Finset.sum_smul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun D hD ↦ ?_
    rw [map_zsmul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, hF D hD]
    split_ifs <;> simp
  rw [hsum]
  by_cases hsub : e.support ⊆ A
  · by_cases heA : e.support = A
    · have hdeg : e.degree ≠ k := by
        intro hd
        have hcard : A.card ≤ e.degree := by
          rw [← heA, Finsupp.degree_apply, Finset.card_eq_sum_ones]
          exact Finset.sum_le_sum fun v hv ↦
            Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hv)
        omega
      rw [(virS_F_homogeneous ω hω0 hω1 A k).coeff_eq_zero hdeg, smul_zero]
    · have hIcc : A.powerset.filter (fun D ↦ e.support ⊆ D) = Finset.Icc e.support A := by
        ext D
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_Icc]
        exact ⟨fun h ↦ ⟨h.2, h.1⟩, fun h ↦ ⟨h.2, h.1⟩⟩
      rw [hIcc, p2J_sum_Icc_neg_one_compl hsub]
      simp [heA]
  · rw [Finset.sum_eq_zero fun D hD ↦ absurd ((Finset.mem_filter.1 hD).2.trans
      (Finset.mem_powerset.1 (Finset.mem_filter.1 hD).1)) hsub, zero_smul]

/-- **L1.6, support.** `[ρ^k] V(A) = 0` for `k < |A|`: with independent site variables every
monomial of `[ρ^k] V(A)` has support exactly `A` and degree `k` (as in `p2J_coeff_mvU`); then
set all `t_i = 1` (`virS_F_map`). -/
theorem virS_V_coeff_of_lt_card (ω : Finset W → R) (hω0 : ω ∅ = 1) (hω1 : ∀ i, ω {i} = 1)
    (τ : W → R) (A : Finset W) (k : ℕ) (hk : k < A.card) :
    PowerSeries.coeff k (virS_V ω τ A) = 0 := by
  have hC0 : MvPolynomial.C (ω ∅) = (1 : MvPolynomial W R) := by rw [hω0, map_one]
  have hC1 : ∀ i, MvPolynomial.C (ω {i}) = (1 : MvPolynomial W R) := fun i ↦ by
    rw [hω1, map_one]
  have h0 := virS_aux_map_coeff_mvV ω hω0 hω1 A k hk
  have hV : PowerSeries.map (MvPolynomial.eval τ) (virS_V (fun S ↦ MvPolynomial.C (ω S))
      (fun i ↦ (MvPolynomial.X i : MvPolynomial W R)) A) = virS_V ω τ A := by
    rw [virS_V, virS_V, map_sum]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    rw [map_zsmul, virS_F_map _ _ hC0 hC1]
    simp only [MvPolynomial.eval_C, MvPolynomial.eval_X]
  rw [← hV, PowerSeries.coeff_map, h0, map_zero]

/-- **L1.7, cluster expansion.** `F_Λ = Σ_{A ⊆ Λ} V(A)` (Möbius inversion). -/
theorem virS_F_eq_sum_V (ω : Finset W → R) (τ : W → R) (Λ : Finset W) :
    virS_F ω τ Λ = ∑ A ∈ Λ.powerset, virS_V ω τ A :=
  (p2J_moebius (virS_F ω τ) Λ).symm

/-- The empty set has `F_∅ = 0` (`Q_∅ = ω ∅ = 1`). -/
theorem virS_F_empty (ω : Finset W → R) (hω0 : ω ∅ = 1) (τ : W → R) :
    virS_F ω τ ∅ = 0 := by
  have h1 : PowerSeries.logOf (1 : PowerSeries R) = 0 := by
    rw [PowerSeries.logOf_eq, sub_self]
    simp
  simp [virS_F, virS_Fat, virS_Q, hω0, h1]

omit [Algebra ℚ R] in
/-- **Activity transport.** An injection that preserves the weights of the subsets of `Λ` and
the profile carries the fixed-density activities: `u^{f(Λ)}_{f i} = u^Λ_i` for `i ∈ Λ`. -/
theorem virS_act_image {W' : Type*} [DecidableEq W'] (ω : Finset W → R) (ω' : Finset W' → R)
    (hω0 : ω ∅ = 1) (hω1 : ∀ i, ω {i} = 1) (hω0' : ω' ∅ = 1) (hω1' : ∀ i, ω' {i} = 1)
    (τ : W → R) (τ' : W' → R) (f : W → W') (Λ : Finset W) (hf : Set.InjOn f Λ)
    (hω : ∀ S ⊆ Λ, ω' (S.image f) = ω S) (hτ : ∀ i ∈ Λ, τ' (f i) = τ i) {i : W}
    (hi : i ∈ Λ) :
    virS_act ω' τ' (Λ.image f) (f i) = virS_act ω τ Λ i := by
  rw [virS_aux_map_act_image ω ω' hω0 hω1 hω0' hω1' τ τ' f Λ hf hω hτ,
    virS_aux_map_transport_apply f Λ hf _ hi]

end structure_

end

end Ising3D
