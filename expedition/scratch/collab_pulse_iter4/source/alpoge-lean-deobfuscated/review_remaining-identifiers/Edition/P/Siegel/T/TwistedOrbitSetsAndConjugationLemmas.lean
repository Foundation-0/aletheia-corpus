/- Reading edition
Defines orbits of integer matrices under twisted conjugation and proves closure, induction
and congruence lemmas, including compatibility of commutator operators with conjugation
and integer casting of symplectic conditions.
-/

import P.Siegel.R.RealSpanAndPairingLemmas
set_option autoImplicit false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace.G
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def twoSidedOrbit {G : Type} [Group G] (σ σ' : G →* SubFamily g) (A : Set G) (y : TensorMatrix g ℤ) : Set (TensorMatrix g ℤ) :=
  (fun γ => adjointKron (σ γ) * y * adjointKron (σ' γ)⁻¹) '' (Submonoid.closure A : Set G)
theorem conj_mem_twoSidedOrbit {G : Type} [Group G] {σ σ' : G →* SubFamily g} {A : Set G} {y : TensorMatrix g ℤ} {γ : G}
    (h : γ ∈ Submonoid.closure A) : ∀ z ∈ twoSidedOrbit σ σ' A y, adjointKron (σ γ) * z * adjointKron (σ' γ)⁻¹ ∈ twoSidedOrbit σ σ' A y := by
  rintro _ ⟨δ, hδ, rfl⟩
  refine ⟨γ * δ, mul_mem h hδ, ?_⟩
  simp only [map_mul, _root_.mul_inv_rev, kroneckerConj_mul, mul_assoc]
theorem mem_twoSidedOrbit_self {G : Type} [Group G] {σ σ' : G →* SubFamily g} {A : Set G} {y : TensorMatrix g ℤ} : y ∈ twoSidedOrbit σ σ' A y :=
  ⟨1, one_mem _, by simp [kroneckerConj_one]⟩
theorem scale_le_level_bound {B : ℝ} (hB : 2 ≤ B) (c : ℕ) : B ≤ B ^ (c + 1) := le_self_pow₀ (by linarith) (by omega)

theorem taggedConsistencyRows (height_bound_of_growth_and_placement : SpanCongruenceBound) (cg : LatticeCommutantBound) (g : ℕ) : ∃ c : ℕ, ∀ (G : Type) [Group G] (σ σ' : G →* SubFamily g) (A : Set G)
    (y : TensorMatrix g ℤ) (B : ℝ) (𝔥 : Lie g) τ N v, 2 ≤ B → Control B y → TaggedSlotIndex σ A B → TaggedSlotIndex σ' A B → TorsionMatrixCompatibility 𝔥 τ → IsCellProjection 𝔥 N v →
    (N : ℝ) ≤ B → Stab (DomainSizeBound (hcLe2 τ) (hcLe2 τ)) (twoSidedOrbit σ σ' A y) → (∀ z ∈ realSpan3 (twoSidedOrbit σ σ' A y), z * toReal2 v = toReal2 v * z) ∨
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l, (∀ z ∈ twoSidedOrbit σ σ' A y, placeDividesInt l (z * v - v * z)) → l ∣ m := by
  obtain ⟨c₁, height_bound_of_growth_and_placement⟩ := height_bound_of_growth_and_placement g
  obtain ⟨c₂, cg⟩ := cg g
  refine ⟨(c₁ * (c₁ + 1) + 1) * c₂, fun G _ σ σ' A y B 𝔥 τ N v hB hy s s' hn hp hN st => ?_⟩
  obtain ⟨b, n, w, -, hw, li, sp⟩ := height_bound_of_growth_and_placement G σ σ' A y B hB hy fun a ha => ⟨(s a ha).1, (s a ha).2, s' a ha⟩
  have sub : (Set.range fun i => adjointKron (σ (w i)) * y * adjointKron (σ' (w i))⁻¹) ⊆ twoSidedOrbit σ σ' A y := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨L, -, h1, h2⟩ := hw i
    exact ⟨w i, h2 ▸ list_prod_mem fun a ha => Submonoid.subset_closure (h1 a ha), rfl⟩
  have e : realSpan3 (Set.range fun i => adjointKron (σ (w i)) * y * adjointKron (σ' (w i))⁻¹) = realSpan3 (twoSidedOrbit σ σ' A y) :=
    le_antisymm (Submodule.span_mono (Set.image_mono sub))
      (realSpan_map_mem_of_generators LinearMap.id _ (by rintro _ ⟨γ, h, rfl⟩; exact sp γ h))
  have := cg 𝔥 τ N v n _ (B ^ (c₁ * (c₁ + 1) + 1)) hn hp (hB.trans (scale_le_level_bound hB _)) (hN.trans (scale_le_level_bound hB _))
    (fun i => bound_mono8 (b c₁ _ (hw i)).1 (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega))) li
    (by unfold Stab; rwa [e])
  rw [e, ← pow_mul] at this
  exact this.imp_right fun ⟨m, h1, h2, h3⟩ => ⟨m, h1, h2, fun l hl => h3 l fun i => hl _ (sub ⟨i, rfl⟩)⟩

theorem commOp_conj_eq_adjoint_conj (γ : SubFamily g) (x : MatrixFamily g ℝ) : adTensor (conjAction3 ℝ γ x) = toReal2 (adjointKron γ) * adTensor x * toReal2 (adjointKron γ⁻¹) := by
  rw [castReal_kroneckerConj_adMatrix, mul_assoc, castReal_kroneckerConj_mul_inv, mul_one]
theorem infinitesimallySymplectic_intCast {x : MatrixFamily g ℤ} (h : IsInfinitesimallySymplectic x) : IsInfinitesimallySymplectic (x.map (Int.cast : ℤ → ℝ)) := by
  have h := congrArg (Int.castRingHom ℝ).mapMatrix h
  have hCastMatrixJ : (Int.castRingHom ℝ).mapMatrix (J (Fin g) ℤ) = J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [map_add, map_mul, map_mul, hCastMatrixJ, map_zero] at h
  exact h
theorem adjoint_conj_commOp_eq_conj_element {G : Type} [Group G] (σ : G →* SubFamily g) (γ T : G) :
    adjointKron (σ γ) * adTensor ((σ T).1 - 1) * adjointKron (σ γ)⁻¹ = adTensor ((σ (γ * T * γ⁻¹)).1 - 1) := by
  rw [kroneckerConj_conj_adMatrix, mul_sub, sub_mul, mul_one, coe_mul_coe_inv2, map_mul, map_mul, map_inv]; rfl
theorem map_cast_sub_one (γ : SubFamily g) : (γ.1 - 1).map (Int.cast : ℤ → ℝ) = repMatrix ℝ γ - 1 := by
  have := map_sub (Int.castRingHom ℝ).mapMatrix γ.1 1
  rw [map_one] at this; exact this

theorem conditional_main : evalReductionFromSupInf := fun l1 _ height_bound_of_growth_and_placement hEstimate13 cg g => by
  obtain ⟨c, rr⟩ := taggedConsistencyRows height_bound_of_growth_and_placement cg g
  obtain ⟨_, -, hEstimate13⟩ := hEstimate13 g
  refine ⟨c, fun G _ ρ 𝒯 A B T 𝔥 N v F gen hB sh hT h1 h2 h3 s hs hn hp hN => ?_⟩
  have top : ∀ γ, γ ∈ Submonoid.closure A := fun γ => gen ▸ Submonoid.mem_top γ
  set Λ := twoSidedOrbit (ρ false) (ρ false) A (adTensor ((ρ false T).1 - 1))
  have hU : ∀ γ, ∀ x ∈ (realSpan3 Λ).comap (adLinear ℝ), conjAction3 ℝ (ρ false γ) x ∈ (realSpan3 Λ).comap (adLinear ℝ) := fun γ x hx => by
    change adTensor (_ : MatrixFamily g ℝ) ∈ realSpan3 Λ
    rw [commOp_conj_eq_adjoint_conj]; exact realSpan_mul_mem_of_stable (conj_mem_twoSidedOrbit (top γ)) _ hx
  refine (rr G _ _ A _ B 𝔥 _ N v hB hT sh sh hn hp hN (realSpan_map_mem_of_generators _ _ fun z hz => ?_)).imp
    (fun h => ⟨_, infinitesimallySymplectic_intCast h3, fun γ => ?_, fun e => h1 ?_⟩) fun ⟨m, m1, rho_inv_mul_rho, base_ad_cube_mul_vec⟩ => ⟨m, m1, rho_inv_mul_rho, fun l hl => base_ad_cube_mul_vec l ?_⟩
  · obtain ⟨Z, hSplitLeft, hSplitRight⟩ := F.split false
    have m := intCast_mem_realSpan hz
    obtain ⟨γ, -, rfl⟩ := hz
    simp only [adjoint_conj_commOp_eq_conj_element, castReal_adMatrix, map_cast_sub_one] at m ⊢
    have := hSplitRight _ hU s hs _ m
    have e := hSplitLeft (γ * T * γ⁻¹)
    have e' := castMatrix_inv_mul2 (R := ℝ) (ρ false (γ * T * γ⁻¹))
    rw [pairAd_apply, ← adMatrix_commutator]
    change adTensor (_ : MatrixFamily g ℝ) ∈ realSpan3 Λ at this
    convert this using 2
    unfold conjAction3 at e
    generalize repMatrix ℝ (ρ false (γ * T * γ⁻¹))⁻¹ = b at *
    generalize repMatrix ℝ (ρ false (γ * T * γ⁻¹)) = a at *
    linear_combination (norm := noncomm_ring) a * Z * e' - e * a
  · refine (hEstimate13 𝔥 _ N v hn hp).2.2.2.1 _ (sub_eq_zero.2 (h _ (hU γ _ ?_)))
    change adTensor (_ : MatrixFamily g ℝ) ∈ realSpan3 Λ
    rw [← castReal_adMatrix]; exact intCast_mem_realSpan mem_twoSidedOrbit_self
  · have a3 := ((l1 g).1 _ hn.1).2.2.1
    have k := infinitesimallySymplectic_intCast h3
    have h2' := congrArg (Int.castRingHom ℝ).mapMatrix h2
    rw [map_mul, map_zero] at h2'
    have h0 : ((ρ false T).1 - 1).map (Int.cast : ℤ → ℝ) = 0 := by
      change Matrix.map _ (Int.cast : ℤ → ℝ) * Matrix.map _ (Int.cast : ℤ → ℝ) = 0 at h2'
      generalize ((ρ false T).1 - 1).map (Int.cast : ℤ → ℝ) = x at *
      by_contra h0
      have := trace_mul_pos a3 PosDef.one (y := xᵀ) (by rwa [Ne, transpose_eq_zero])
      have z : xᵀ * extendModuli (s false) * xᵀᵀ * 1 = 0 := by
        unfold IsInfinitesimallySymplectic at k
        rw [transpose_transpose, extendModuli]
        linear_combination (norm := noncomm_ring) J (Fin g) ℝ * e * x + J (Fin g) ℝ * hcLe2 (s false) * h2'
          - k * hcLe2 (s false) * x
      rw [z] at this; simp at this
    refine Subtype.ext (sub_eq_zero.1 ?_)
    ext i j
    exact Int.cast_eq_zero.1 (congrFun (congrFun h0 i) j)
  · rintro _ ⟨γ, -, rfl⟩
    simpa only [adjoint_conj_commOp_eq_conj_element] using hl γ

def congruenceCentralizer (l : ℕ) (v : TensorMatrix g ℤ) : Subgroup (SubFamily g) where
  carrier := {δ | placeDividesInt l (adjointKron δ * v - v * adjointKron δ)}
  one_mem' := fun a b => by simp [kroneckerConj_one]
  mul_mem' {a b} ha hb := by
    change placeDividesInt l _
    convert entrywiseDvd_add (dvdEntries_mul_left (adjointKron a) hb) (dvdEntries_mul_right ha (adjointKron b)) using 1
    rw [kroneckerConj_mul]; noncomm_ring
  inv_mem' {a} ha := by
    change placeDividesInt l _
    convert entrywiseDvd_neg (dvdEntries_mul_right (dvdEntries_mul_left (adjointKron a⁻¹) ha) (adjointKron a⁻¹)) using 1
    linear_combination (norm := noncomm_ring) kroneckerConj_inv_mul a * v * adjointKron a⁻¹ - adjointKron a⁻¹ * v * kroneckerConj_mul_inv a

section
variable {G : Type} [Group G] (ρ : Bool → G →* SubFamily g) (A : Set G)
def generatorPairs : Set (SubFamily g × SubFamily g) := {p | ∃ j, ∃ a ∈ A, (ρ j a, ρ false a) = p}
def pairOrbit : Set (TensorMatrix g ℤ) := twoSidedOrbit (MonoidHom.fst (SubFamily g) (SubFamily g)) (MonoidHom.snd _ _) (generatorPairs ρ A) 1
variable {ρ A}
theorem pairOrbit_isPairingInvolution (gen : Submonoid.closure A = ⊤) (j : Bool) (γ : G) :
    ∀ y ∈ pairOrbit ρ A, adjointKron (ρ j γ) * y * adjointKron (ρ false γ)⁻¹ ∈ pairOrbit ρ A := by
  have : Submonoid.closure A ≤ (Submonoid.closure (generatorPairs ρ A)).comap ((ρ j).prod (ρ false)) :=
    Submonoid.closure_le.2 fun a ha => Submonoid.subset_closure ⟨j, a, ha, rfl⟩
  have h : (ρ j γ, ρ false γ) ∈ Submonoid.closure (generatorPairs ρ A) := this (gen ▸ Submonoid.mem_top γ)
  have := conj_mem_twoSidedOrbit (σ := MonoidHom.fst (SubFamily g) (SubFamily g)) (σ' := MonoidHom.snd _ _) (y := 1) h
  simp only [MonoidHom.coe_fst, MonoidHom.coe_snd] at this
  exact this
theorem pairOrbit_induction {P : TensorMatrix g ℤ → Prop} (h1 : P 1)
    (h : ∀ j a, ∀ y ∈ pairOrbit ρ A, P y → P (adjointKron (ρ j a) * y * adjointKron (ρ false a)⁻¹)) : ∀ y ∈ pairOrbit ρ A, P y := by
  rintro _ ⟨p, hp, rfl⟩
  induction hp using Submonoid.closure_induction_left with
  | one => simpa only [map_one, inv_one, kroneckerConj_one, mul_one] using h1
  | mul_left x hx p hp ih =>
    obtain ⟨j, a, -, rfl⟩ := hx
    have := h j a _ ⟨p, hp, rfl⟩ ih
    simp only [MonoidHom.coe_fst, MonoidHom.coe_snd, Prod.fst_mul, Prod.snd_mul, _root_.mul_inv_rev, kroneckerConj_mul,
      mul_assoc] at this ⊢
    exact this
theorem pairOrbit_reduction_commute {l : ℕ} {v v' : TensorMatrix g ℤ}
    (hl : ∀ γ, placeDividesInt l (adjointKron (ρ true γ * (ρ false γ)⁻¹) * v - v' * adjointKron (ρ true γ * (ρ false γ)⁻¹))) :
    ∀ y ∈ pairOrbit ρ A, placeDividesInt l (y * v - v * y) := by
  have h1 := hl 1
  simp only [map_one, inv_one, mul_one, kroneckerConj_one, one_mul] at h1
  have d : ∀ j γ, ρ j γ * (ρ false γ)⁻¹ ∈ congruenceCentralizer l v := by
    rintro (_ | _) γ
    · rw [mul_inv_cancel]; exact one_mem _
    · have := coordWeight_sub (hl γ) (dvdEntries_mul_right h1 (adjointKron (ρ true γ * (ρ false γ)⁻¹)))
      rw [sub_mul, sub_sub, add_sub_cancel] at this
      exact this
  have k := pairOrbit_induction (ρ := ρ) (A := A) (P := fun y => ∃ δ, y = adjointKron δ ∧ ∀ α, ρ false α * δ * (ρ false α)⁻¹ ∈ congruenceCentralizer l v)
    ⟨1, kroneckerConj_one.symm, fun α => by rw [mul_one, mul_inv_cancel]; exact one_mem _⟩ (by
      rintro j a _ - ⟨δ, rfl, ih⟩
      refine ⟨ρ j a * δ * (ρ false a)⁻¹, by rw [kroneckerConj_mul, kroneckerConj_mul], fun α => ?_⟩
      have e : ρ false α * (ρ j a * δ * (ρ false a)⁻¹) * (ρ false α)⁻¹ = (ρ j α * (ρ false α)⁻¹)⁻¹ *
          (ρ j (α * a) * (ρ false (α * a))⁻¹) * (ρ false (α * a) * δ * (ρ false (α * a))⁻¹) := by
        simp only [map_mul]; group
      rw [e]
      exact mul_mem (mul_mem (inv_mem (d j α)) (d j (α * a))) (ih (α * a)))
  intro y hy
  obtain ⟨δ, rfl, h⟩ := k y hy
  have := h 1
  rw [map_one, inv_one, mul_one, one_mul] at this
  exact this
end

theorem trace_duality_and_real_span : MainImplication7 := fun l1 _ height_bound_of_growth_and_placement hEstimate13 cg hGroupCondition g => by
  obtain ⟨c, rr⟩ := taggedConsistencyRows height_bound_of_growth_and_placement cg g
  obtain ⟨_, -, hEstimate13⟩ := hEstimate13 g
  refine ⟨c, fun G _ ρ 𝒯 A B b 𝔥 N v F gen hB sh hb s hs hn hp hN ne => ?_⟩
  have st := pairOrbit_isPairingInvolution (ρ := ρ) gen
  have hStabB : Stab (DomainSizeBound (hcLe2 b) (hcLe2 b)) (pairOrbit ρ A) := realSpan_map_mem_of_generators _ _ (pairOrbit_induction
    (by rw [castReal_one, pairAd_apply, mul_one, one_mul, sub_self]; exact zero_mem _)
    fun j a y hy ih => ((hGroupCondition g).2 G ρ 𝒯 F).2 false j _ (st j) _ hb y hy ih a)
  have hStabFalse : Stab (DomainSizeBound (hcLe2 (s false)) (hcLe2 (s false))) (pairOrbit ρ A) := fun y hy => by
    have := add_mem (F.key false false _ (st false) s hs _ hb y hy) (hStabB y hy)
    rwa [pairAd_sub, LinearMap.sub_apply, sub_add_cancel] at this
  have s1 : TaggedSlotIndex (MonoidHom.fst (SubFamily g) (SubFamily g)) (generatorPairs ρ A) B := by
    rintro _ ⟨j, a, ha, rfl⟩; simpa only [MonoidHom.coe_fst] using sh j a ha
  have s2 : TaggedSlotIndex (MonoidHom.snd (SubFamily g) (SubFamily g)) (generatorPairs ρ A) B := by
    rintro _ ⟨j, a, ha, rfl⟩; simpa only [MonoidHom.coe_snd] using sh false a ha
  refine (rr _ _ _ _ 1 B 𝔥 _ N v hB (bound_mono8 isLinearApproach_one (by linarith)) s1 s2 hn hp hN hStabFalse).imp
    (fun h => ⟨hcLe2 (s true) - hcLe2 (s false), infSymplectic_sub ((l1 g).1 _ (F.mem s hs _)).2.1 ((l1 g).1 _ hn.1).2.1,
      fun γ => ?_, fun e => ne (eq_of_commute l1 (F.mem s hs _) hn.1 ?_)⟩)
    fun ⟨m, m1, rho_inv_mul_rho, base_ad_cube_mul_vec⟩ => ⟨m, m1, rho_inv_mul_rho, fun l v' hl => base_ad_cube_mul_vec l (pairOrbit_reduction_commute hl)⟩
  · refine (hEstimate13 𝔥 _ N v hn hp).2.2.2.1 _ (sub_eq_zero.2 (h _ ?_))
    rw [commOp_conj_eq_adjoint_conj]
    refine realSpan_mul_mem_of_stable (st false γ) _ ?_
    have := F.key false true _ (st true) s hs _ hb _ (intCast_mem_realSpan mem_twoSidedOrbit_self)
    rwa [castReal_one, pairAd_apply, mul_one, one_mul, ← adMatrix_sub, sub_sub_sub_cancel_right] at this
  · linear_combination (norm := noncomm_ring) e

end Siegel2.uniformHeightOrSubspace.G
