/- Reading edition
Decomposes the semisimple Lie algebra of a nondegenerate Killing matrix into atomic ideals
and shows the resulting projection matrices are orthogonal primitive idempotents with
algebraic entries spanning the commuting generators.
-/

import Mathlib
import P.PureShimura.L.LAdicRepresentationStatementLibrary

set_option autoImplicit false
noncomputable section
namespace PureShimura2.EffectiveLieBound
open Matrix PureShimura2.L Module
open PureShimura2.GeometricPointStabilizers (centralizerSet lieNormalizer SupportingConsequences HasExactLevel)

section
variable {n : ℕ}

theorem killingMatrix_eq_map_rat {L : LieLattice2 n} (K : Type) [Field K] [CharZero K] :
    killingMatrix2 L K = (killingMatrix2 L ℚ).map (Rat.castHom K) := by
  ext i j
  simp [killingMatrix2]

theorem killingMatrix_det_ne_zero3 (D : Datum2) (K : Type) [Field K] [CharZero K] : (killingMatrix2 D.L K).det ≠ 0 := by
  have hR : (killingMatrix2 D.L ℚ).det ≠ 0 := by
    intro h0
    have h1 : (killingMatrix2 D.L ℝ).det = 0 := by
      rw [killingMatrix_eq_map_rat (L := D.L) ℝ, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
    have := D.mem.2.det_pos
    rw [det_neg, det_mul, h1] at this
    simp at this
  rw [killingMatrix_eq_map_rat (L := D.L) K, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact (map_ne_zero _).2 hR

theorem eq_zero_of_trace_ad_mul_eq_zero (D : Datum2) {K : Type} [Field K] [CharZero K] (u : Vec2 D.n K)
    (h : ∀ y, (ad D.L K u * ad D.L K y).trace = 0) : u = 0 := by
  have hWitness : u ᵥ* killingMatrix2 D.L K = 0 := by
    ext j
    have := h (Pi.single j 1)
    rw [← killing_eq_trace_ad_mul, dotProduct_mulVec, dotProduct_single, mul_one] at this
    simpa using this
  exact eq_zero_of_vecMul_eq_zero (killingMatrix_det_ne_zero3 D K) hWitness

theorem ad_mulVec_of_commute {L : LieLattice2 n} {K : Type} [Field K] (μ : SquareMatrix n K) (hμ : ∀ z, μ * ad L K z = ad L K z * μ)
    (x : Vec2 n K) : ad L K (μ *ᵥ x) = μ * ad L K x := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro z
  simp only [Matrix.toLin'_apply]
  rw [ad_mul_vec_antisymm, mulVec_mulVec, ← hμ z, ← mulVec_mulVec, ← mulVec_mulVec, ad_mul_vec_antisymm x z, mulVec_neg]

theorem commute_of_fixes_torus (D : Datum2) (𝔱 : RationalSubspace D.n) (δ : SquareMatrix D.n ℚ) (hc : D.lieCenter 𝔱 = 𝔱) (hδ : Lie.isAutomorphismMatrix D.L δ)
    (hf : ∀ a ∈ 𝔱, δ *ᵥ a = a) (ω : SquareMatrix D.n ℚ) (hω : ω ∈ W.boundedIntegralGeneratorData D) : δ * ω = ω * δ := by
  have hMemIffAdZero : ∀ t, t ∈ 𝔱 ↔ ∀ x ∈ 𝔱, ad D.L ℚ x *ᵥ t = 0 := by
    intro t
    conv_lhs => rw [← hc]
    simp [Datum2.lieCenter, Submodule.mem_iInf]
  obtain ⟨δ', e⟩ := hδ.1.exists_right_inv
  have e' : δ' * δ = 1 := mul_eq_one_comm.1 e
  have hm : harm D.L δ := hδ.2
  have hm' : harm D.L δ' := hm.inv2 e
  have hOmegaCommutesAd : ∀ z, ω * ad D.L ℚ z = ad D.L ℚ z * ω := hω
  set μ := δ * ω * δ' - ω with hμ
  have hMuCommutesAd : ∀ z, μ * ad D.L ℚ z = ad D.L ℚ z * μ := by
    intro z
    have h1 : δ * ω * δ' * ad D.L ℚ z = ad D.L ℚ z * (δ * ω * δ') := by
      rw [mul_assoc, hm' z, ← mul_assoc, mul_assoc δ, hOmegaCommutesAd, ← mul_assoc, hm, mulVec_mulVec, e, one_mulVec]
      simp only [mul_assoc]
    rw [hμ, sub_mul, mul_sub, h1, hOmegaCommutesAd]
  have kt : ∀ t ∈ 𝔱, μ *ᵥ t = 0 := by
    intro t ht
    have h1 : ω *ᵥ t ∈ 𝔱 := (hMemIffAdZero _).2 fun x hx => by
      rw [mulVec_mulVec, ← hOmegaCommutesAd, ← mulVec_mulVec, (hMemIffAdZero t).1 ht x hx, mulVec_zero]
    have h2 : δ' *ᵥ t = t := by rw [← hf t ht, mulVec_mulVec, e', one_mulVec, hf t ht]
    rw [hμ, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h2, hf _ h1, sub_self]
  have sq : ∀ y, μ *ᵥ μ *ᵥ y = 0 := by
    intro y
    apply kt
    refine (hMemIffAdZero _).2 fun x hx => ?_
    rw [mulVec_mulVec, ← hMuCommutesAd, ← mulVec_mulVec, ad_mul_vec_antisymm, mulVec_neg, mulVec_mulVec, hMuCommutesAd, ← mulVec_mulVec, kt x hx,
      mulVec_zero, neg_zero]
  have mm : μ * μ = 0 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro y
    simp only [Matrix.toLin'_apply, map_zero, LinearMap.zero_apply, ← mulVec_mulVec]
    exact sq y
  have zero : ∀ x, μ *ᵥ x = 0 := by
    intro x
    apply eq_zero_of_trace_ad_mul_eq_zero D
    intro y
    rw [ad_mulVec_of_commute μ hMuCommutesAd, mul_assoc]
    have c2 : μ * (ad D.L ℚ x * ad D.L ℚ y) = ad D.L ℚ x * ad D.L ℚ y * μ := by
      rw [← mul_assoc, hMuCommutesAd, mul_assoc, hMuCommutesAd, mul_assoc]
    have hn : IsNilpotent (μ * (ad D.L ℚ x * ad D.L ℚ y)) := by
      obtain ⟨B, hB⟩ : ∃ B, B = ad D.L ℚ x * ad D.L ℚ y := ⟨_, rfl⟩
      rw [← hB] at c2 ⊢
      refine ⟨2, ?_⟩
      calc (μ * B) ^ 2 = μ * (B * μ) * B := by rw [pow_two]; simp only [mul_assoc]
        _ = μ * (μ * B) * B := by rw [← c2]
        _ = 0 := by rw [← mul_assoc, mm, zero_mul, zero_mul]
    exact (Matrix.isNilpotent_trace_of_isNilpotent hn).eq_zero
  have hMuZero : μ = 0 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro y
    simpa using zero y
  have h3 : δ * ω * δ' = ω := sub_eq_zero.1 (hμ ▸ hMuZero)
  calc δ * ω = δ * ω * δ' * δ := by rw [mul_assoc (δ * ω), e', mul_one]
    _ = ω * δ := by rw [h3]

end

def ComplexLieCarrier {n : ℕ} (_L : LieLattice2 n) : Type := Fin n → ℂ

section
variable {n : ℕ} (L : LieLattice2 n)

theorem ad_add_mulVec2 (x y z : Fin n → ℂ) : ad L ℂ (x + y) *ᵥ z = ad L ℂ x *ᵥ z + ad L ℂ y *ᵥ z := by
  rw [ad_eq_ad_linear, map_add, add_mulVec]
  rfl

theorem ad_jacobi_mulVec2 (x y z : Fin n → ℂ) :
    ad L ℂ x *ᵥ ad L ℂ y *ᵥ z = ad L ℂ (ad L ℂ x *ᵥ y) *ᵥ z + ad L ℂ y *ᵥ ad L ℂ x *ᵥ z := by
  rw [ad_bracket_eq_commutator, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  abel

instance instAddCommGroup4 : AddCommGroup (ComplexLieCarrier L) := inferInstanceAs (AddCommGroup (Fin n → ℂ))
instance instLieRing2 : LieRing (ComplexLieCarrier L) :=
  { (inferInstance : AddCommGroup (ComplexLieCarrier L)) with
    bracket := fun x y => (ad L ℂ x *ᵥ y : Fin n → ℂ)
    add_lie := fun x y z => ad_add_mulVec2 L x y z
    lie_add := fun x y z => mulVec_add (ad L ℂ x) y z
    lie_self := fun x => ad_mulVec_self (L := L) (R := ℂ) x
    leibniz_lie := fun x y z => ad_jacobi_mulVec2 L x y z }
instance instModule5 : Module ℂ (ComplexLieCarrier L) := inferInstanceAs (Module ℂ (Fin n → ℂ))
instance instLieAlgebra2 : LieAlgebra ℂ (ComplexLieCarrier L) where
  lie_smul := fun c x y => mulVec_smul (ad L ℂ x) c y
instance instFiniteDimensional4 : FiniteDimensional ℂ (ComplexLieCarrier L) := inferInstanceAs (FiniteDimensional ℂ (Fin n → ℂ))

def carrierEquiv : (Fin n → ℂ) ≃ₗ[ℂ] ComplexLieCarrier L where
  toFun := id
  invFun := id
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem bracket_carrierEquiv (x y : Fin n → ℂ) : ⁅carrierEquiv L x, carrierEquiv L y⁆ = carrierEquiv L (ad L ℂ x *ᵥ y) := rfl

theorem killingForm_carrierEquiv (x y : Fin n → ℂ) :
    killingForm ℂ (ComplexLieCarrier L) (carrierEquiv L x) (carrierEquiv L y) = (ad L ℂ x * ad L ℂ y).trace := by
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℂ ((Pi.basisFun ℂ (Fin n)).map (carrierEquiv L))]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply, Basis.map_apply, Basis.map_repr]
  simp only [LinearMap.comp_apply, LieAlgebra.ad_apply, Pi.basisFun_apply]
  rw [bracket_carrierEquiv, bracket_carrierEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, Pi.basisFun_repr, mulVec_mulVec,
    mulVec_single_one]
  rfl
end

theorem isKilling_carrier (D : Datum2) : LieAlgebra.IsKilling ℂ (ComplexLieCarrier D.L) := by
  refine ⟨?_⟩
  rw [eq_bot_iff]
  intro x hx
  rw [LieSubmodule.mem_bot]
  rw [LieIdeal.mem_killingCompl] at hx
  have h0 : (carrierEquiv D.L).symm x = 0 := by
    apply eq_zero_of_trace_ad_mul_eq_zero D (K := ℂ)
    intro y
    have := hx (carrierEquiv D.L y) (LieSubmodule.mem_top _)
    rw [← (carrierEquiv D.L).apply_symm_apply x, killingForm_carrierEquiv, Matrix.trace_mul_comm] at this
    exact this
  simpa using congrArg (carrierEquiv D.L) h0

instance instIsKilling2 (D : Datum2) : LieAlgebra.IsKilling ℂ (ComplexLieCarrier D.L) := isKilling_carrier D

section
variable (D : Datum2)
local notation "𝕍" => ComplexLieCarrier D.L

def atomIdeals : Set (LieIdeal ℂ 𝕍) := {I | IsAtom I}

theorem atomIdeals_finite : (atomIdeals D).Finite :=
  WellFoundedGT.finite_of_sSupIndep LieAlgebra.IsSemisimple.sSupIndep_isAtom

theorem sSup_atomIdeals : sSup (atomIdeals D) = ⊤ := LieAlgebra.IsSemisimple.sSup_atoms_eq_top

theorem isCompl_killingCompl2 (I : LieIdeal ℂ 𝕍) : IsCompl (I : Submodule ℂ 𝕍) (I.killingCompl : Submodule ℂ 𝕍) :=
  (LieSubmodule.isCompl_toSubmodule).2 I.isCompl_killingCompl

def idealProjection (I : LieIdeal ℂ 𝕍) : 𝕍 →ₗ[ℂ] 𝕍 := Submodule.projection _ _ (isCompl_killingCompl2 D I)

variable {D}

theorem idealProjection_of_mem {I : LieIdeal ℂ 𝕍} {x : 𝕍} (h : x ∈ I) : idealProjection D I x = x :=
  Submodule.projection_apply_of_mem_left _ h

theorem idealProjection_of_mem_compl {I : LieIdeal ℂ 𝕍} {x : 𝕍} (h : x ∈ I.killingCompl) : idealProjection D I x = 0 :=
  Submodule.projection_apply_of_mem_right _ h

theorem idealProjection_mem (I : LieIdeal ℂ 𝕍) (x : 𝕍) : idealProjection D I x ∈ I := Submodule.projection_apply_mem _ x

theorem sub_idealProjection_mem_compl (I : LieIdeal ℂ 𝕍) (x : 𝕍) : x - idealProjection D I x ∈ I.killingCompl := Submodule.sub_projection_mem _ x

theorem idealProjection_lie (I : LieIdeal ℂ 𝕍) (a x : 𝕍) : idealProjection D I ⁅a, x⁆ = ⁅a, idealProjection D I x⁆ := by
  have e : x = idealProjection D I x + (x - idealProjection D I x) := by abel
  conv_lhs => rw [e, lie_add, map_add]
  rw [idealProjection_of_mem (I.lie_mem (idealProjection_mem I x)), idealProjection_of_mem_compl (I.killingCompl.lie_mem (sub_idealProjection_mem_compl I x)), add_zero]

theorem eq_zero_of_lie_eq_zero {y : 𝕍} (h : ∀ z : 𝕍, ⁅y, z⁆ = 0) : y = 0 := by
  have : y ∈ LieIdeal.killingCompl ℂ 𝕍 ⊤ := by
    rw [LieIdeal.mem_killingCompl]
    intro z _
    rw [killingForm_apply_apply]
    have : LieAlgebra.ad ℂ 𝕍 y = 0 := LinearMap.ext fun w => by rw [LieAlgebra.ad_apply, h]; rfl
    rw [this, LinearMap.comp_zero, map_zero]
  rw [LieAlgebra.IsKilling.killingCompl_top_eq_bot] at this
  exact (LieSubmodule.mem_bot y).1 this

theorem le_killingCompl_of_ne {I J : LieIdeal ℂ 𝕍} (hI : I ∈ atomIdeals D) (hIndexJ : J ∈ atomIdeals D) (h : I ≠ J) :
    J ≤ I.killingCompl := by
  have hd : I ⊓ J = ⊥ := disjoint_iff.1 (IsAtom.disjoint_of_ne hI hIndexJ h)
  intro y hy
  rw [LieIdeal.mem_killingCompl]
  intro x hx
  rw [killingForm_apply_apply]
  have : LieAlgebra.ad ℂ 𝕍 x ∘ₗ LieAlgebra.ad ℂ 𝕍 y = 0 := LinearMap.ext fun z => by
    rw [LinearMap.comp_apply, LieAlgebra.ad_apply, LieAlgebra.ad_apply, LinearMap.zero_apply]
    have l1 : ⁅y, z⁆ ∈ J := by rw [← lie_skew]; exact J.neg_mem (J.lie_mem hy)
    have hNestedLieMem : ⁅x, ⁅y, z⁆⁆ ∈ I := by rw [← lie_skew]; exact I.neg_mem (I.lie_mem hx)
    have h1 : ⁅x, ⁅y, z⁆⁆ ∈ I ⊓ J := ⟨hNestedLieMem, J.lie_mem l1⟩
    rw [hd] at h1
    exact (LieSubmodule.mem_bot _).1 h1
  rw [this, map_zero]

theorem linearMap_ext_on_atoms {g h : 𝕍 →ₗ[ℂ] 𝕍} (e : ∀ K ∈ atomIdeals D, ∀ x ∈ K, g x = h x) : g = h := by
  have : (⊤ : Submodule ℂ 𝕍) ≤ LinearMap.eqLocus g h := by
    rw [← LieSubmodule.top_toSubmodule (R := ℂ) (L := 𝕍) (M := 𝕍), ← sSup_atomIdeals D, LieSubmodule.sSup_toSubmodule]
    refine sSup_le ?_
    rintro _ ⟨K, hK, rfl⟩ x hx
    exact e K hK x hx
  exact LinearMap.ext fun x => this (Submodule.mem_top (x := x))

theorem sum_idealProjection_eq_id : ∑ I ∈ (atomIdeals_finite D).toFinset, idealProjection D I = LinearMap.id := by
  apply linearMap_ext_on_atoms
  intro K hK x hx
  rw [LinearMap.sum_apply, Finset.sum_eq_single K, idealProjection_of_mem hx, LinearMap.id_apply]
  · intro I hI hIK
    exact idealProjection_of_mem_compl (le_killingCompl_of_ne ((atomIdeals_finite D).mem_toFinset.1 hI) hK hIK hx)
  · intro h
    exact absurd ((atomIdeals_finite D).mem_toFinset.2 hK) h

theorem idealProjection_comp_eq_zero {I J : LieIdeal ℂ 𝕍} (hI : I ∈ atomIdeals D) (hIndexJ : J ∈ atomIdeals D) (h : I ≠ J) :
    idealProjection D I ∘ₗ idealProjection D J = 0 :=
  LinearMap.ext fun x => idealProjection_of_mem_compl (le_killingCompl_of_ne hI hIndexJ h (idealProjection_mem J x))
end

section
variable {D : Datum2}
local notation "𝕍" => ComplexLieCarrier D.L
local notation "𝕛" => carrierEquiv D.L

theorem matrix_ext_mulVec {A B : SquareMatrix D.n ℂ} (h : ∀ x, A *ᵥ x = B *ᵥ x) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun x => by simpa using h x)

theorem symm_bracket_eq_ad (a : Vec2 D.n ℂ) (v : 𝕍) : (𝕛).symm ⁅𝕛 a, v⁆ = ad D.L ℂ a *ᵥ (𝕛).symm v := rfl

def projectionMatrix2 (I : LieIdeal ℂ 𝕍) : SquareMatrix D.n ℂ :=
  LinearMap.toMatrix' ((𝕛).symm.toLinearMap ∘ₗ idealProjection D I ∘ₗ (𝕛).toLinearMap)

theorem projectionMatrix_mulVec (I : LieIdeal ℂ 𝕍) (x : Vec2 D.n ℂ) : projectionMatrix2 I *ᵥ x = (𝕛).symm (idealProjection D I (𝕛 x)) := by
  rw [projectionMatrix2, LinearMap.toMatrix'_mulVec]
  rfl

def idealSubspace (I : LieIdeal ℂ 𝕍) : centralizerSet D.n ℂ := (I : Submodule ℂ 𝕍).comap (𝕛).toLinearMap

theorem mem_idealSubspace {I : LieIdeal ℂ 𝕍} {x : Vec2 D.n ℂ} : x ∈ idealSubspace I ↔ 𝕛 x ∈ I := Iff.rfl

theorem adStable_eq_top_iff (W : centralizerSet D.n ℂ) : lieNormalizer D.L W = ⊤ ↔ ∀ b ∈ W, ∀ x, ad D.L ℂ b *ᵥ x ∈ W := by
  rw [Submodule.eq_top_iff']
  simp only [lieNormalizer, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply]
  exact ⟨fun h b hb x => h x b hb, fun h x b hb => h b hb x⟩

theorem adStable_idealSubspace (I : LieIdeal ℂ 𝕍) : lieNormalizer D.L (idealSubspace I) = ⊤ := by
  rw [adStable_eq_top_iff]
  intro b hb x
  rw [mem_idealSubspace]
  show ⁅𝕛 b, 𝕛 x⁆ ∈ I
  rw [← lie_skew]
  exact I.neg_mem (I.lie_mem hb)

def idealOfSubspace (W : centralizerSet D.n ℂ) (hW : lieNormalizer D.L W = ⊤) : LieIdeal ℂ 𝕍 :=
  { (W.map (𝕛).toLinearMap) with
    lie_mem := fun {x m} hm => by
      obtain ⟨w, hw, rfl⟩ := hm
      refine ⟨ad D.L ℂ ((𝕛).symm x) *ᵥ w, ?_, rfl⟩
      rw [ad_mul_vec_antisymm]
      exact W.neg_mem ((adStable_eq_top_iff W).1 hW w hw _) }

theorem mem_idealOfSubspace {W : centralizerSet D.n ℂ} {hW : lieNormalizer D.L W = ⊤} {v : 𝕍} : v ∈ idealOfSubspace W hW ↔ (𝕛).symm v ∈ W := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa using hw
  · intro h
    exact ⟨_, h, (𝕛).apply_symm_apply v⟩

theorem idealSubspace_idealOfSubspace (W : centralizerSet D.n ℂ) (hW : lieNormalizer D.L W = ⊤) : idealSubspace (idealOfSubspace W hW) = W := by
  ext x
  rw [mem_idealSubspace, mem_idealOfSubspace, LinearEquiv.symm_apply_apply]

theorem idealSubspace_eq_bot {I : LieIdeal ℂ 𝕍} : idealSubspace I = ⊥ ↔ I = ⊥ := by
  constructor
  · intro h
    rw [eq_bot_iff]
    intro v hWitness
    have : (𝕛).symm v ∈ idealSubspace I := by rw [mem_idealSubspace, LinearEquiv.apply_symm_apply]; exact hWitness
    rw [h, Submodule.mem_bot] at this
    rw [LieSubmodule.mem_bot, ← (𝕛).apply_symm_apply v, this, map_zero]
  · rintro rfl
    ext x
    simp [mem_idealSubspace]

theorem idealSubspace_le_iff {I J : LieIdeal ℂ 𝕍} : idealSubspace I ≤ idealSubspace J ↔ I ≤ J := by
  constructor
  · intro h v hWitness
    have := h (show (𝕛).symm v ∈ idealSubspace I by rw [mem_idealSubspace, LinearEquiv.apply_symm_apply]; exact hWitness)
    rwa [mem_idealSubspace, LinearEquiv.apply_symm_apply] at this
  · intro h x hx
    exact h hx

theorem isAtom_iff_minimal_subspace (I : LieIdeal ℂ 𝕍) : IsAtom I ↔ Minimal (fun W => W ≠ ⊥ ∧ lieNormalizer D.L W = ⊤) (idealSubspace I) := by
  constructor
  · intro hI
    refine ⟨⟨fun h => hI.1 (idealSubspace_eq_bot.1 h), adStable_idealSubspace I⟩, fun W hW hle => ?_⟩
    have hIndexJ : idealOfSubspace W hW.2 ≤ I := by rw [← idealSubspace_le_iff, idealSubspace_idealOfSubspace]; exact hle
    rcases hI.le_iff.1 hIndexJ with h | h
    · exact absurd (by rw [← idealSubspace_idealOfSubspace W hW.2, h, idealSubspace_eq_bot]) hW.1
    · rw [← h, idealSubspace_idealOfSubspace]
  · intro hm
    refine ⟨fun h => hm.1.1 (idealSubspace_eq_bot.2 h), fun J hIndexJ => ?_⟩
    by_contra h
    have := hm.2 ⟨fun h' => h (idealSubspace_eq_bot.1 h'), adStable_idealSubspace J⟩ (idealSubspace_le_iff.2 hIndexJ.le)
    exact hIndexJ.not_ge (idealSubspace_le_iff.1 this)

theorem range_projectionMatrix (I : LieIdeal ℂ 𝕍) : LinearMap.range (projectionMatrix2 I).mulVecLin = idealSubspace I := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_apply, projectionMatrix_mulVec, mem_idealSubspace, LinearEquiv.apply_symm_apply]
    exact idealProjection_mem I _
  · intro x hx
    refine ⟨x, ?_⟩
    rw [Matrix.mulVecLin_apply, projectionMatrix_mulVec, idealProjection_of_mem (x := 𝕛 x) hx, LinearEquiv.symm_apply_apply]

theorem projectionMatrix_isPrimitive {I : LieIdeal ℂ 𝕍} (hI : I ∈ atomIdeals D) : HasExactLevel D (projectionMatrix2 I) := by
  refine ⟨matrix_ext_mulVec fun x => ?_, fun a => matrix_ext_mulVec fun x => ?_, ?_⟩
  · rw [← mulVec_mulVec, projectionMatrix_mulVec, projectionMatrix_mulVec, LinearEquiv.apply_symm_apply, idealProjection_of_mem (idealProjection_mem I _)]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, projectionMatrix_mulVec, projectionMatrix_mulVec, ← symm_bracket_eq_ad]
    congr 1
    rw [← idealProjection_lie]
    rfl
  · rw [SupportingConsequences, range_projectionMatrix]
    exact (isAtom_iff_minimal_subspace I).1 hI
end

section
variable {D : Datum2}
local notation "𝕍" => ComplexLieCarrier D.L
local notation "𝕛" => carrierEquiv D.L

theorem exists_atom_of_isPrimitive {ε : SquareMatrix D.n ℂ} (h : HasExactLevel D ε) : ∃ I ∈ atomIdeals D, ε = projectionMatrix2 I := by
  obtain ⟨hEpsilonCondition, hc, hm⟩ := h
  have hm' : Minimal (fun V => V ≠ ⊥ ∧ lieNormalizer D.L V = ⊤) (LinearMap.range ε.mulVecLin) := hm
  have hW : lieNormalizer D.L (LinearMap.range ε.mulVecLin) = ⊤ := hm'.1.2
  have hI : idealOfSubspace _ hW ∈ atomIdeals D := (isAtom_iff_minimal_subspace _).2 (by rw [idealSubspace_idealOfSubspace]; exact hm')
  refine ⟨_, hI, ?_⟩
  let f : 𝕍 →ₗ[ℂ] 𝕍 := (𝕛).toLinearMap ∘ₗ Matrix.toLin' ε ∘ₗ (𝕛).symm.toLinearMap
  have hfApply : ∀ v, f v = 𝕛 (ε *ᵥ (𝕛).symm v) := fun v => rfl
  have fb : ∀ a v : 𝕍, f ⁅a, v⁆ = ⁅a, f v⁆ := by
    intro a v
    show 𝕛 (ε *ᵥ (ad D.L ℂ ((𝕛).symm a) *ᵥ (𝕛).symm v)) = 𝕛 (ad D.L ℂ ((𝕛).symm a) *ᵥ (ε *ᵥ (𝕛).symm v))
    rw [mulVec_mulVec, hc, ← mulVec_mulVec]
  have hfLieLeft : ∀ u v : 𝕍, f ⁅u, v⁆ = ⁅f u, v⁆ := by
    intro u v
    rw [← lie_skew, map_neg, fb, lie_skew]
  have hfMem : ∀ v, f v ∈ idealOfSubspace _ hW := fun v => by
    rw [mem_idealOfSubspace, hfApply, LinearEquiv.symm_apply_apply]
    exact ⟨_, rfl⟩
  have hfIdempotent : ∀ v, f (f v) = f v := fun v => by
    rw [hfApply, hfApply, LinearEquiv.symm_apply_apply, mulVec_mulVec, hEpsilonCondition]
  have fix : ∀ v ∈ idealOfSubspace _ hW, f v = v := by
    intro v hWitness
    rw [mem_idealOfSubspace] at hWitness
    obtain ⟨w, hw⟩ := hWitness
    have e1 : (𝕛).symm v = ε *ᵥ w := hw.symm
    rw [hfApply, e1, mulVec_mulVec, hEpsilonCondition, ← e1, LinearEquiv.apply_symm_apply]
  have key : f = idealProjection D (idealOfSubspace _ hW) := by
    apply linearMap_ext_on_atoms
    intro K hK x hx
    by_cases hKI : K = idealOfSubspace _ hW
    · subst hKI
      rw [fix x hx, idealProjection_of_mem hx]
    · rw [idealProjection_of_mem_compl (le_killingCompl_of_ne hI hK (Ne.symm hKI) hx)]
      apply eq_zero_of_lie_eq_zero
      intro z
      have hSplit5 : z = f z + (z - f z) := by abel
      rw [hSplit5, lie_add]
      have h1 : ⁅f x, f z⁆ = 0 := by
        rw [← hfLieLeft]
        have m : ⁅x, f z⁆ ∈ K ⊓ idealOfSubspace _ hW :=
          ⟨by rw [← lie_skew]; exact K.neg_mem (K.lie_mem hx), (idealOfSubspace _ hW).lie_mem (hfMem z)⟩
        rw [disjoint_iff.1 (IsAtom.disjoint_of_ne hK hI hKI)] at m
        rw [(LieSubmodule.mem_bot _).1 m, map_zero]
      have h2 : ⁅f x, z - f z⁆ = 0 := by
        rw [← hfLieLeft, fb, map_sub, hfIdempotent, sub_self, lie_zero]
      rw [h1, h2, add_zero]
  apply matrix_ext_mulVec
  intro x
  rw [projectionMatrix_mulVec, ← key, hfApply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

theorem projectionMatrix_injective {I J : LieIdeal ℂ 𝕍} (h : projectionMatrix2 I = projectionMatrix2 J) : I = J := by
  have := congrArg (fun A : SquareMatrix D.n ℂ => LinearMap.range A.mulVecLin) h
  simp only [range_projectionMatrix] at this
  exact le_antisymm (idealSubspace_le_iff.1 this.le) (idealSubspace_le_iff.1 this.ge)

theorem sum_projectionMatrix_eq_one : ∑ I ∈ (atomIdeals_finite D).toFinset, projectionMatrix2 I = 1 := by
  apply matrix_ext_mulVec
  intro x
  rw [← Matrix.toLin'_apply, map_sum, LinearMap.sum_apply]
  simp only [Matrix.toLin'_apply, projectionMatrix_mulVec]
  rw [← map_sum, ← LinearMap.sum_apply, sum_idealProjection_eq_id, LinearMap.id_apply, LinearEquiv.symm_apply_apply, one_mulVec]

theorem projectionMatrix_mul_eq_zero {I J : LieIdeal ℂ 𝕍} (hI : I ∈ atomIdeals D) (hIndexJ : J ∈ atomIdeals D) (h : I ≠ J) :
    projectionMatrix2 I * projectionMatrix2 J = 0 := by
  apply matrix_ext_mulVec
  intro x
  rw [← mulVec_mulVec, projectionMatrix_mulVec, projectionMatrix_mulVec, LinearEquiv.apply_symm_apply, zero_mulVec]
  have := LinearMap.congr_fun (idealProjection_comp_eq_zero hI hIndexJ h) (𝕛 x)
  rw [LinearMap.comp_apply, LinearMap.zero_apply] at this
  rw [this, map_zero]
end

section
variable {D : Datum2}
local notation "𝕍" => ComplexLieCarrier D.L
local notation "𝕛" => carrierEquiv D.L

theorem ad_map_ringHom7 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : Vec2 D.n R) :
    (ad D.L R x).map φ = ad D.L S (fun i => φ (x i)) := by
  ext i j
  simp [ad, Matrix.sum_apply, map_sum, map_mul, Matrix.map_apply]

theorem commute_ad_of_mem_generators {ω : SquareMatrix D.n ℚ} (hω : ω ∈ W.boundedIntegralGeneratorData D) (a : Vec2 D.n ℂ) :
    SubdataAndModularForms.hMem8 ω * ad D.L ℂ a = ad D.L ℂ a * SubdataAndModularForms.hMem8 ω := by
  have hb : ∀ z : Vec2 D.n ℚ, SubdataAndModularForms.hMem8 ω * ad D.L ℂ (fun i => (z i : ℂ)) = ad D.L ℂ (fun i => (z i : ℂ)) * SubdataAndModularForms.hMem8 ω := by
    intro z
    have e : ad D.L ℂ (fun i => (z i : ℂ)) = (ad D.L ℚ z).map (Rat.castHom ℂ) := by rw [ad_map_ringHom7]; rfl
    have em : SubdataAndModularForms.hMem8 ω = ω.map (Rat.castHom ℂ) := rfl
    rw [e, em, ← Matrix.map_mul, ← Matrix.map_mul, hω z]
  rw [pi_eq_sum_univ a]
  simp only [ad_eq_ad_linear, map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have := hb (fun j => if i = j then 1 else 0)
  simp only [apply_ite, Rat.cast_one, Rat.cast_zero, ad_eq_ad_linear] at this
  exact this

def matrixEndomorphism (X : SquareMatrix D.n ℂ) : 𝕍 →ₗ[ℂ] 𝕍 := (𝕛).toLinearMap ∘ₗ Matrix.toLin' X ∘ₗ (𝕛).symm.toLinearMap

theorem matrixEndomorphism_apply (X : SquareMatrix D.n ℂ) (v : 𝕍) : matrixEndomorphism X v = 𝕛 (X *ᵥ (𝕛).symm v) := rfl

theorem matrixEndomorphism_lie_right {X : SquareMatrix D.n ℂ} (hX : ∀ a, X * ad D.L ℂ a = ad D.L ℂ a * X) (a v : 𝕍) :
    matrixEndomorphism X ⁅a, v⁆ = ⁅a, matrixEndomorphism X v⁆ := by
  show 𝕛 (X *ᵥ (ad D.L ℂ ((𝕛).symm a) *ᵥ (𝕛).symm v)) = 𝕛 (ad D.L ℂ ((𝕛).symm a) *ᵥ (X *ᵥ (𝕛).symm v))
  rw [mulVec_mulVec, hX, ← mulVec_mulVec]

theorem matrixEndomorphism_lie_left {X : SquareMatrix D.n ℂ} (hX : ∀ a, X * ad D.L ℂ a = ad D.L ℂ a * X) (u v : 𝕍) :
    matrixEndomorphism X ⁅u, v⁆ = ⁅matrixEndomorphism X u, v⁆ := by
  rw [← lie_skew, map_neg, matrixEndomorphism_lie_right hX, lie_skew]

theorem idealProjection_eq_zero_of_centralizes {K : LieIdeal ℂ 𝕍} {u : 𝕍} (h : ∀ w ∈ K, ⁅u, w⁆ = 0) : idealProjection D K u = 0 := by
  apply eq_zero_of_lie_eq_zero
  intro z
  have hSplit5 : z = idealProjection D K z + (z - idealProjection D K z) := by abel
  rw [hSplit5, lie_add]
  have h1 : ⁅idealProjection D K u, idealProjection D K z⁆ = 0 := by
    have hSubSubEq : idealProjection D K u = u - (u - idealProjection D K u) := by abel
    rw [hSubSubEq, sub_lie, h _ (idealProjection_mem K z)]
    have m : ⁅u - idealProjection D K u, idealProjection D K z⁆ ∈ K ⊓ K.killingCompl :=
      ⟨K.lie_mem (idealProjection_mem K z), by rw [← lie_skew]; exact K.killingCompl.neg_mem (K.killingCompl.lie_mem (sub_idealProjection_mem_compl K u))⟩
    rw [disjoint_iff.1 K.isCompl_killingCompl.disjoint] at m
    rw [(LieSubmodule.mem_bot _).1 m, sub_zero]
  have h2 : ⁅idealProjection D K u, z - idealProjection D K z⁆ = 0 := by
    have m : ⁅idealProjection D K u, z - idealProjection D K z⁆ ∈ K ⊓ K.killingCompl :=
      ⟨by rw [← lie_skew]; exact K.neg_mem (K.lie_mem (idealProjection_mem K u)), K.killingCompl.lie_mem (sub_idealProjection_mem_compl K z)⟩
    rw [disjoint_iff.1 K.isCompl_killingCompl.disjoint] at m
    exact (LieSubmodule.mem_bot _).1 m
  rw [h1, h2, add_zero]

theorem matrixEndomorphism_mem_atom {X : SquareMatrix D.n ℂ} (hX : ∀ a, X * ad D.L ℂ a = ad D.L ℂ a * X) {I : LieIdeal ℂ 𝕍} (hI : I ∈ atomIdeals D)
    {x : 𝕍} (hx : x ∈ I) : matrixEndomorphism X x ∈ I := by
  have e : matrixEndomorphism X x = ∑ K ∈ (atomIdeals_finite D).toFinset, idealProjection D K (matrixEndomorphism X x) := by
    rw [← LinearMap.sum_apply, sum_idealProjection_eq_id, LinearMap.id_apply]
  rw [e, Finset.sum_eq_single I]
  · exact idealProjection_mem I _
  · intro K hK hKI
    apply idealProjection_eq_zero_of_centralizes
    intro w hw
    rw [← matrixEndomorphism_lie_left hX]
    have m : ⁅x, w⁆ ∈ I ⊓ K := ⟨by rw [← lie_skew]; exact I.neg_mem (I.lie_mem hx), K.lie_mem hw⟩
    rw [disjoint_iff.1 (IsAtom.disjoint_of_ne hI ((atomIdeals_finite D).mem_toFinset.1 hK) (Ne.symm hKI))] at m
    rw [(LieSubmodule.mem_bot _).1 m, map_zero]
  · intro h
    exact absurd ((atomIdeals_finite D).mem_toFinset.2 hI) h

theorem exists_scalar_on_atom {X : SquareMatrix D.n ℂ} (hX : ∀ a, X * ad D.L ℂ a = ad D.L ℂ a * X) {I : LieIdeal ℂ 𝕍}
    (hI : I ∈ atomIdeals D) : ∃ c : ℂ, ∀ x ∈ I, matrixEndomorphism X x = c • x := by
  have hinv : ∀ x ∈ LieSubmodule.toSubmodule I, matrixEndomorphism X x ∈ LieSubmodule.toSubmodule I := fun x hx => matrixEndomorphism_mem_atom hX hI hx
  have hnt : Nontrivial (LieSubmodule.toSubmodule I) := by
    rw [Submodule.nontrivial_iff_ne_bot, ne_eq, LieSubmodule.toSubmodule_eq_bot]
    exact hI.1
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((matrixEndomorphism X).restrict hinv)
  obtain ⟨v, hWitness⟩ := hc.exists_hasEigenvector
  let E : LieIdeal ℂ 𝕍 :=
    { toSubmodule := LieSubmodule.toSubmodule I ⊓ LinearMap.ker (matrixEndomorphism X - c • LinearMap.id)
      lie_mem := fun {a m} hm => by
        obtain ⟨h1, h2⟩ := hm
        refine ⟨I.lie_mem h1, ?_⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          sub_eq_zero] at h2 ⊢
        rw [matrixEndomorphism_lie_right hX, h2, lie_smul] }
  have hE : E ≤ I := fun x hx => hx.1
  have hENeBot : E ≠ ⊥ := by
    intro h
    have hm : (v : 𝕍) ∈ E := by
      refine ⟨v.2, ?_⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sub_eq_zero]
      exact congrArg Subtype.val hWitness.apply_eq_smul
    rw [h, LieSubmodule.mem_bot] at hm
    exact hWitness.2 (Subtype.ext hm)
  have hEEqI : E = I := (hI.le_iff.1 hE).resolve_left hENeBot
  refine ⟨c, fun x hx => ?_⟩
  have : x ∈ E := hEEqI ▸ hx
  have h2 := this.2
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero] at h2
  exact h2
end

section
variable {D : Datum2}
local notation "𝕍" => ComplexLieCarrier D.L
local notation "𝕛" => carrierEquiv D.L

def actsAsScalar (I : LieIdeal ℂ 𝕍) (X : SquareMatrix D.n ℂ) (c : ℂ) : Prop := ∀ x ∈ idealSubspace I, X *ᵥ x = c • x

theorem exists_actsAsScalar {X : SquareMatrix D.n ℂ} (hX : ∀ a, X * ad D.L ℂ a = ad D.L ℂ a * X) {I : LieIdeal ℂ 𝕍}
    (hI : I ∈ atomIdeals D) : ∃ c, actsAsScalar I X c := by
  obtain ⟨c, hc⟩ := exists_scalar_on_atom hX hI
  refine ⟨c, fun x hx => ?_⟩
  have h1 := congrArg (𝕛).symm (hc _ (mem_idealSubspace.1 hx))
  rw [matrixEndomorphism_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, map_smul,
    LinearEquiv.symm_apply_apply] at h1
  exact h1

theorem matrix_ext_on_atoms {X Y : SquareMatrix D.n ℂ} (h : ∀ K ∈ atomIdeals D, ∀ x ∈ idealSubspace K, X *ᵥ x = Y *ᵥ x) : X = Y := by
  have e : matrixEndomorphism X = matrixEndomorphism Y := linearMap_ext_on_atoms fun K hK v hWitness => by
    rw [matrixEndomorphism_apply, matrixEndomorphism_apply, h K hK _ (by rw [mem_idealSubspace, LinearEquiv.apply_symm_apply]; exact hWitness)]
  apply matrix_ext_mulVec
  intro x
  have := LinearMap.congr_fun e (𝕛 x)
  rw [matrixEndomorphism_apply, matrixEndomorphism_apply, LinearEquiv.symm_apply_apply] at this
  exact (𝕛).injective this

theorem projectionMatrix_actsAsScalar_one (I : LieIdeal ℂ 𝕍) : actsAsScalar I (projectionMatrix2 I) 1 := fun x hx => by
  rw [projectionMatrix_mulVec, idealProjection_of_mem (x := 𝕛 x) hx, LinearEquiv.symm_apply_apply, one_smul]

theorem projectionMatrix_actsAsScalar_zero {I K : LieIdeal ℂ 𝕍} (hI : I ∈ atomIdeals D) (hK : K ∈ atomIdeals D) (h : K ≠ I) : actsAsScalar K (projectionMatrix2 I) 0 :=
  fun x hx => by
    rw [projectionMatrix_mulVec, idealProjection_of_mem_compl (le_killingCompl_of_ne hI hK (Ne.symm h) (mem_idealSubspace.1 hx)), map_zero, zero_smul]

theorem sum_mulVec4 {ι : Type} (s : Finset ι) (A : ι → SquareMatrix D.n ℂ) (x : Vec2 D.n ℂ) :
    (∑ i ∈ s, A i) *ᵥ x = ∑ i ∈ s, A i *ᵥ x := by
  rw [← Matrix.toLin'_apply, map_sum, LinearMap.sum_apply]
  rfl

theorem generator_mem_span_projections {ω : SquareMatrix D.n ℚ} (hω : ω ∈ W.boundedIntegralGeneratorData D) :
    SubdataAndModularForms.hMem8 ω ∈ Submodule.span ℂ (((atomIdeals_finite D).toFinset.image projectionMatrix2 : Finset (SquareMatrix D.n ℂ)) : Set (SquareMatrix D.n ℂ)) := by
  classical
  have hX := commute_ad_of_mem_generators hω
  have ex : ∀ I : LieIdeal ℂ 𝕍, ∃ c, I ∈ atomIdeals D → actsAsScalar I (SubdataAndModularForms.hMem8 ω) c := by
    intro I
    by_cases hI : I ∈ atomIdeals D
    · obtain ⟨c, hc⟩ := exists_actsAsScalar hX hI
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hI⟩
  choose c hc using ex
  have e : SubdataAndModularForms.hMem8 ω = ∑ I ∈ (atomIdeals_finite D).toFinset, c I • projectionMatrix2 I := by
    apply matrix_ext_on_atoms
    intro K hK x hx
    rw [sum_mulVec4, hc K hK x hx, Finset.sum_eq_single K]
    · rw [smul_mulVec, projectionMatrix_actsAsScalar_one K x hx, one_smul]
    · intro I hI hIK
      rw [smul_mulVec, projectionMatrix_actsAsScalar_zero ((atomIdeals_finite D).mem_toFinset.1 hI) hK (Ne.symm hIK) x hx, zero_smul, smul_zero]
    · intro h
      exact absurd ((atomIdeals_finite D).mem_toFinset.2 hK) h
  rw [e]
  refine Submodule.sum_mem _ fun I hI => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  rw [Finset.coe_image]
  exact ⟨I, hI, rfl⟩

theorem mem_span_generators_of_commute {X : SquareMatrix D.n ℂ}
    (hX : ∀ z : Vec2 D.n ℚ, X * (ad D.L ℚ z).map (Rat.castHom ℂ) = (ad D.L ℚ z).map (Rat.castHom ℂ) * X) :
    X ∈ Submodule.span ℂ (SubdataAndModularForms.hMem8 '' W.boundedIntegralGeneratorData D) := by
  classical
  let b := Basis.ofVectorSpace ℚ ℂ
  let coeffMatrix : Basis.ofVectorSpaceIndex ℚ ℂ → SquareMatrix D.n ℚ := fun α => Matrix.of fun i j => b.repr (X i j) α
  let S := Finset.univ.biUnion (fun p : Fin D.n × Fin D.n => (b.repr (X p.1 p.2)).support)
  have hS : ∀ i j, (b.repr (X i j)).support ⊆ S := fun i j =>
    Finset.subset_biUnion_of_mem (fun p : Fin D.n × Fin D.n => (b.repr (X p.1 p.2)).support) (Finset.mem_univ (i, j))
  have hXe : X = ∑ α ∈ S, b α • SubdataAndModularForms.hMem8 (coeffMatrix α) := by
    ext i j
    rw [Matrix.sum_apply]
    conv_lhs => rw [← b.linearCombination_repr (X i j)]
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ (hS i j)]
    · refine Finset.sum_congr rfl fun α _ => ?_
      simp only [Matrix.smul_apply, SubdataAndModularForms.hMem8, Matrix.map_apply, Matrix.of_apply, smul_eq_mul, coeffMatrix, Rat.smul_def]
      ring
    · intro α _
      exact zero_smul _ _
  rw [hXe]
  refine Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨coeffMatrix α, ?_, rfl⟩)
  intro z
  ext i j
  have h1 := congrArg (fun M : SquareMatrix D.n ℂ => b.repr (M i j) α) (hX z)
  simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply] at h1
  simp only [Matrix.mul_apply, Matrix.of_apply, coeffMatrix]
  have r1 : ∀ (q : ℚ) (w : ℂ), b.repr (w * Rat.castHom ℂ q) α = q * b.repr w α := fun q w => by
    rw [Rat.coe_castHom, mul_comm, ← Rat.smul_def, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul]
  have r2 : ∀ (q : ℚ) (w : ℂ), b.repr (Rat.castHom ℂ q * w) α = q * b.repr w α := fun q w => by
    rw [Rat.coe_castHom, ← Rat.smul_def, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul]
  simp only [r1, r2] at h1
  rw [← h1]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _
end

section
variable {D : Datum2}
local notation "𝕍" => ComplexLieCarrier D.L
local notation "𝕛" => carrierEquiv D.L
local notation "𝔽" => algebraicClosure ℚ ℂ

theorem projectionMatrix_mem_span_generators {I : LieIdeal ℂ 𝕍} (hI : I ∈ atomIdeals D) : projectionMatrix2 I ∈ Submodule.span ℂ (SubdataAndModularForms.hMem8 '' W.boundedIntegralGeneratorData D) := by
  apply mem_span_generators_of_commute
  intro z
  rw [ad_map_ringHom7]
  exact (projectionMatrix_isPrimitive hI).2.1 _

theorem actsAsScalar_add {I : LieIdeal ℂ 𝕍} {X Y : SquareMatrix D.n ℂ} {c d : ℂ} (h : actsAsScalar I X c) (h' : actsAsScalar I Y d) :
    actsAsScalar I (X + Y) (c + d) := fun x hx => by rw [add_mulVec, h x hx, h' x hx, add_smul]

theorem actsAsScalar_smul {I : LieIdeal ℂ 𝕍} {X : SquareMatrix D.n ℂ} {c : ℂ} (a : ℂ) (h : actsAsScalar I X c) :
    actsAsScalar I (a • X) (a * c) := fun x hx => by rw [smul_mulVec, h x hx, smul_smul]

theorem actsAsScalar_mul {I : LieIdeal ℂ 𝕍} {X Y : SquareMatrix D.n ℂ} {c d : ℂ} (h : actsAsScalar I X c) (h' : actsAsScalar I Y d) :
    actsAsScalar I (X * Y) (c * d) := fun x hx => by
  rw [← mulVec_mulVec, h' x hx, mulVec_smul, h x hx, smul_smul, mul_comm]

theorem actsAsScalar_one (I : LieIdeal ℂ 𝕍) : actsAsScalar I 1 1 := fun x _ => by rw [one_mulVec, one_smul]

theorem actsAsScalar_zero (I : LieIdeal ℂ 𝕍) : actsAsScalar I 0 0 := fun x _ => by rw [zero_mulVec, zero_smul]

theorem actsAsScalar_congr {I : LieIdeal ℂ 𝕍} {X : SquareMatrix D.n ℂ} {c c' : ℂ} (h : actsAsScalar I X c) (e : c = c') : actsAsScalar I X c' :=
  e ▸ h

theorem exists_ne_zero_mem_idealSubspace {I : LieIdeal ℂ 𝕍} (hI : I ∈ atomIdeals D) : ∃ x ∈ idealSubspace I, x ≠ 0 :=
  Submodule.exists_mem_ne_zero_of_ne_bot fun h => hI.1 (idealSubspace_eq_bot.1 h)

theorem actsAsScalar_unique {I : LieIdeal ℂ 𝕍} {X : SquareMatrix D.n ℂ} {c c' : ℂ} (hI : I ∈ atomIdeals D) (h : actsAsScalar I X c)
    (h' : actsAsScalar I X c') : c = c' := by
  obtain ⟨x, hx, x0⟩ := exists_ne_zero_mem_idealSubspace hI
  exact smul_left_injective ℂ x0 ((h x hx).symm.trans (h' x hx))

theorem aeval_mulVec_of_eigen {A : SquareMatrix D.n ℂ} {x : Vec2 D.n ℂ} {c : ℂ} (h : A *ᵥ x = c • x) (p : Polynomial ℚ) :
    Polynomial.aeval A p *ᵥ x = Polynomial.aeval c p • x := by
  refine Polynomial.induction_on p (fun a => ?_) (fun p q hp hq => ?_) (fun k a hk => ?_)
  · rw [Polynomial.aeval_C, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, one_mulVec,
      algebraMap_smul]
  · rw [map_add, map_add, add_mulVec, hp, hq, add_smul]
  · have e1 : Polynomial.C a * Polynomial.X ^ (k + 1) = (Polynomial.C a * Polynomial.X ^ k) * Polynomial.X := by
      rw [pow_succ, mul_assoc]
    rw [e1, map_mul (Polynomial.aeval A), map_mul (Polynomial.aeval c), Polynomial.aeval_X, Polynomial.aeval_X,
      ← mulVec_mulVec, h, mulVec_smul, hk, smul_smul, mul_comm]

theorem isAlgebraic_scalar_of_generator {ω : SquareMatrix D.n ℚ} {I : LieIdeal ℂ 𝕍} (hI : I ∈ atomIdeals D) {c : ℂ} (h : actsAsScalar I (SubdataAndModularForms.hMem8 ω) c) :
    IsAlgebraic ℚ c := by
  obtain ⟨x, hx, x0⟩ := exists_ne_zero_mem_idealSubspace hI
  have hcp : Polynomial.aeval (SubdataAndModularForms.hMem8 ω) ω.charpoly = 0 := by
    have e : SubdataAndModularForms.hMem8 ω = (Algebra.ofId ℚ ℂ).mapMatrix ω := rfl
    rw [e, Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly, map_zero]
  refine ⟨ω.charpoly, (Matrix.charpoly_monic ω).ne_zero, ?_⟩
  have := aeval_mulVec_of_eigen (h x hx) ω.charpoly
  rw [hcp, zero_mulVec] at this
  exact (smul_eq_zero.1 this.symm).resolve_right x0

def hasAlgebraicEntries (X : SquareMatrix D.n ℂ) : Prop := ∀ i j, X i j ∈ 𝔽

theorem hasAlgebraicEntries_mul {X Y : SquareMatrix D.n ℂ} (hX : hasAlgebraicEntries X) (hY : hasAlgebraicEntries Y) : hasAlgebraicEntries (X * Y) := fun i j => by
  rw [Matrix.mul_apply]
  exact sum_mem fun k _ => mul_mem (hX i k) (hY k j)

theorem hasAlgebraicEntries_add {X Y : SquareMatrix D.n ℂ} (hX : hasAlgebraicEntries X) (hY : hasAlgebraicEntries Y) : hasAlgebraicEntries (X + Y) := fun i j => by
  rw [Matrix.add_apply]
  exact add_mem (hX i j) (hY i j)

theorem hasAlgebraicEntries_smul {X : SquareMatrix D.n ℂ} {c : ℂ} (hc : c ∈ 𝔽) (hX : hasAlgebraicEntries X) : hasAlgebraicEntries (c • X) := fun i j => by
  rw [Matrix.smul_apply, smul_eq_mul]
  exact mul_mem hc (hX i j)

theorem hasAlgebraicEntries_one : hasAlgebraicEntries (1 : SquareMatrix D.n ℂ) := fun i j => by
  rw [one_apply]
  split_ifs
  · exact one_mem _
  · exact zero_mem _

theorem hasAlgebraicEntries_ratCast (ω : SquareMatrix D.n ℚ) : hasAlgebraicEntries (SubdataAndModularForms.hMem8 ω) := fun i j => by
  show ((ω i j : ℚ) : ℂ) ∈ 𝔽
  rw [← eq_ratCast (algebraMap ℚ ℂ)]
  exact (algebraicClosure ℚ ℂ).algebraMap_mem _

theorem exists_generator_separating_atoms {I J : LieIdeal ℂ 𝕍} (hI : I ∈ atomIdeals D) (hIndexJ : J ∈ atomIdeals D) (h : I ≠ J) :
    ∃ ω ∈ W.boundedIntegralGeneratorData D, ∃ c d, actsAsScalar I (SubdataAndModularForms.hMem8 ω) c ∧ actsAsScalar J (SubdataAndModularForms.hMem8 ω) d ∧ c ≠ d := by
  by_contra hcon
  push Not at hcon
  have key : ∀ X ∈ Submodule.span ℂ (SubdataAndModularForms.hMem8 '' W.boundedIntegralGeneratorData D), ∃ c, actsAsScalar I X c ∧ actsAsScalar J X c := by
    intro X hX
    induction hX using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨ω, hω, rfl⟩ := hx
      obtain ⟨c, hc⟩ := exists_actsAsScalar (commute_ad_of_mem_generators hω) hI
      obtain ⟨d, hd⟩ := exists_actsAsScalar (commute_ad_of_mem_generators hω) hIndexJ
      exact ⟨c, hc, actsAsScalar_congr hd (hcon ω hω c d hc hd).symm⟩
    | zero => exact ⟨0, actsAsScalar_zero I, actsAsScalar_zero J⟩
    | add x y _ _ hx hy =>
      obtain ⟨c, h1, h2⟩ := hx
      obtain ⟨d, h3, h4⟩ := hy
      exact ⟨c + d, actsAsScalar_add h1 h3, actsAsScalar_add h2 h4⟩
    | smul a x _ hx =>
      obtain ⟨c, h1, h2⟩ := hx
      exact ⟨a * c, actsAsScalar_smul a h1, actsAsScalar_smul a h2⟩
  obtain ⟨c, h1, h2⟩ := key _ (projectionMatrix_mem_span_generators hI)
  have e1 := actsAsScalar_unique hI h1 (projectionMatrix_actsAsScalar_one I)
  have e2 := actsAsScalar_unique hIndexJ h2 (projectionMatrix_actsAsScalar_zero hI hIndexJ (Ne.symm h))
  exact one_ne_zero (e1.symm.trans e2)

theorem exists_actsAsScalar_prod {K : LieIdeal ℂ 𝕍} (l : List (SquareMatrix D.n ℂ)) (h : ∀ X ∈ l, ∃ c, actsAsScalar K X c) :
    ∃ c, actsAsScalar K l.prod c := by
  induction l with
  | nil => exact ⟨1, actsAsScalar_one K⟩
  | cons X l ih =>
    obtain ⟨c, hc⟩ := h X (List.mem_cons_self ..)
    obtain ⟨d, hd⟩ := ih fun Y hY => h Y (List.mem_cons_of_mem _ hY)
    rw [List.prod_cons]
    exact ⟨c * d, actsAsScalar_mul hc hd⟩

theorem actsAsScalar_prod_one {K : LieIdeal ℂ 𝕍} (l : List (SquareMatrix D.n ℂ)) (h : ∀ X ∈ l, actsAsScalar K X 1) : actsAsScalar K l.prod 1 := by
  induction l with
  | nil => exact actsAsScalar_one K
  | cons X l ih =>
    rw [List.prod_cons]
    exact actsAsScalar_congr (actsAsScalar_mul (h X (List.mem_cons_self ..)) (ih fun Y hY => h Y (List.mem_cons_of_mem _ hY)))
      (mul_one 1)

theorem actsAsScalar_prod_zero {K : LieIdeal ℂ 𝕍} (l : List (SquareMatrix D.n ℂ)) (h : ∀ X ∈ l, ∃ c, actsAsScalar K X c)
    (h0 : ∃ X ∈ l, actsAsScalar K X 0) : actsAsScalar K l.prod 0 := by
  induction l with
  | nil =>
    obtain ⟨X, hX, -⟩ := h0
    simp at hX
  | cons X l ih =>
    rw [List.prod_cons]
    obtain ⟨Y, hY, hYCondition⟩ := h0
    rcases List.mem_cons.1 hY with rfl | hY'
    · obtain ⟨d, hd⟩ := exists_actsAsScalar_prod l fun Z hDataZ => h Z (List.mem_cons_of_mem _ hDataZ)
      exact actsAsScalar_congr (actsAsScalar_mul hYCondition hd) (zero_mul d)
    · obtain ⟨c, hc⟩ := h X (List.mem_cons_self ..)
      exact actsAsScalar_congr (actsAsScalar_mul hc (ih (fun Z hDataZ => h Z (List.mem_cons_of_mem _ hDataZ)) ⟨Y, hY', hYCondition⟩)) (mul_zero c)

theorem hasAlgebraicEntries_prod (l : List (SquareMatrix D.n ℂ)) (h : ∀ X ∈ l, hasAlgebraicEntries X) : hasAlgebraicEntries l.prod := by
  induction l with
  | nil => exact hasAlgebraicEntries_one
  | cons X l ih =>
    rw [List.prod_cons]
    exact hasAlgebraicEntries_mul (h X (List.mem_cons_self ..)) (ih fun Y hY => h Y (List.mem_cons_of_mem _ hY))

theorem projectionMatrix_isAlgebraic {I : LieIdeal ℂ 𝕍} (hI : I ∈ atomIdeals D) : ∀ i j, IsAlgebraic ℚ (projectionMatrix2 I i j) := by
  classical
  have ex : ∀ J : LieIdeal ℂ 𝕍, ∃ e : SquareMatrix D.n ℂ, J ∈ atomIdeals D → J ≠ I →
      actsAsScalar I e 1 ∧ actsAsScalar J e 0 ∧ (∀ K ∈ atomIdeals D, ∃ c, actsAsScalar K e c) ∧ hasAlgebraicEntries e := by
    intro J
    by_cases hIndexJ : J ∈ atomIdeals D ∧ J ≠ I
    · obtain ⟨ω, hω, c, d, hc, hd, hcd⟩ := exists_generator_separating_atoms hI hIndexJ.1 (Ne.symm hIndexJ.2)
      have cd : c - d ≠ 0 := sub_ne_zero.2 hcd
      have mk : ∀ K, ∀ c', actsAsScalar K (SubdataAndModularForms.hMem8 ω) c' →
          actsAsScalar K ((c - d)⁻¹ • (SubdataAndModularForms.hMem8 ω + (-d) • 1)) ((c - d)⁻¹ * (c' + -d * 1)) :=
        fun K c' h' => actsAsScalar_smul _ (actsAsScalar_add h' (actsAsScalar_smul (-d) (actsAsScalar_one K)))
      refine ⟨(c - d)⁻¹ • (SubdataAndModularForms.hMem8 ω + (-d) • 1), fun _ _ => ⟨?_, ?_, ?_, ?_⟩⟩
      · exact actsAsScalar_congr (mk I c hc) (by rw [mul_one, ← sub_eq_add_neg, inv_mul_cancel₀ cd])
      · exact actsAsScalar_congr (mk J d hd) (by rw [mul_one, add_neg_cancel, mul_zero])
      · intro K hK
        obtain ⟨c', hc'⟩ := exists_actsAsScalar (commute_ad_of_mem_generators hω) hK
        exact ⟨_, mk K c' hc'⟩
      · have ac : c ∈ 𝔽 := mem_algebraicClosure_iff.2 (isAlgebraic_scalar_of_generator hI hc)
        have hdMem : d ∈ 𝔽 := mem_algebraicClosure_iff.2 (isAlgebraic_scalar_of_generator hIndexJ.1 hd)
        exact hasAlgebraicEntries_smul (inv_mem (sub_mem ac hdMem)) (hasAlgebraicEntries_add (hasAlgebraicEntries_ratCast ω) (hasAlgebraicEntries_smul (neg_mem hdMem) hasAlgebraicEntries_one))
    · exact ⟨1, fun h1 h2 => absurd ⟨h1, h2⟩ hIndexJ⟩
  choose e he using ex
  have hMappedListWitness : ∀ X ∈ ((atomIdeals_finite D).toFinset.erase I).toList.map e, ∃ J, J ∈ atomIdeals D ∧ J ≠ I ∧ e J = X := by
    intro X hX
    obtain ⟨J, hIndexJ, rfl⟩ := List.mem_map.1 hX
    rw [Finset.mem_toList, Finset.mem_erase] at hIndexJ
    exact ⟨J, (atomIdeals_finite D).mem_toFinset.1 hIndexJ.2, hIndexJ.1, rfl⟩
  have hP : projectionMatrix2 I = (((atomIdeals_finite D).toFinset.erase I).toList.map e).prod := by
    apply matrix_ext_on_atoms
    intro K hK x hx
    by_cases hKI : K = I
    · subst hKI
      rw [projectionMatrix_actsAsScalar_one K x hx]
      refine ((actsAsScalar_prod_one _ fun X hX => ?_) x hx).symm
      obtain ⟨J, hIndexJ, hJI, rfl⟩ := hMappedListWitness X hX
      exact (he J hIndexJ hJI).1
    · rw [projectionMatrix_actsAsScalar_zero hI hK hKI x hx]
      refine ((actsAsScalar_prod_zero _ (fun X hX => ?_) ⟨e K, ?_, (he K hK hKI).2.1⟩) x hx).symm
      · obtain ⟨J, hIndexJ, hJI, rfl⟩ := hMappedListWitness X hX
        exact (he J hIndexJ hJI).2.2.1 K hK
      · refine List.mem_map_of_mem ?_
        rw [Finset.mem_toList, Finset.mem_erase]
        exact ⟨hKI, (atomIdeals_finite D).mem_toFinset.2 hK⟩
  have hF : hasAlgebraicEntries (projectionMatrix2 I) := by
    rw [hP]
    refine hasAlgebraicEntries_prod _ fun X hX => ?_
    obtain ⟨J, hIndexJ, hJI, rfl⟩ := hMappedListWitness X hX
    exact (he J hIndexJ hJI).2.2.2
  exact fun i j => mem_algebraicClosure_iff.1 (hF i j)
end

theorem primitiveIdempotents_holds : CentralIdempotentDecomposition := by
  intro D
  refine ⟨fun 𝔱 δ hc hδ hf ω hω => commute_of_fixes_torus D 𝔱 δ hc hδ hf ω hω, (atomIdeals_finite D).toFinset.image projectionMatrix2, ?_, ?_, ?_, ?_⟩
  · intro ε
    rw [Finset.mem_image]
    constructor
    · rintro ⟨I, hI, rfl⟩
      exact projectionMatrix_isPrimitive ((atomIdeals_finite D).mem_toFinset.1 hI)
    · intro h
      obtain ⟨I, hI, rfl⟩ := exists_atom_of_isPrimitive h
      exact ⟨I, (atomIdeals_finite D).mem_toFinset.2 hI, rfl⟩
  · rw [Finset.sum_image fun I _ J _ h => projectionMatrix_injective h]
    exact sum_projectionMatrix_eq_one
  · apply le_antisymm
    · rw [Submodule.span_le]
      intro ε hε
      rw [Finset.coe_image] at hε
      obtain ⟨I, hI, rfl⟩ := hε
      exact projectionMatrix_mem_span_generators ((atomIdeals_finite D).mem_toFinset.1 hI)
    · rw [Submodule.span_le]
      rintro _ ⟨ω, hω, rfl⟩
      exact generator_mem_span_projections hω
  · intro ε hε
    rw [Finset.mem_image] at hε
    obtain ⟨I, hI, rfl⟩ := hε
    refine ⟨projectionMatrix_isAlgebraic ((atomIdeals_finite D).mem_toFinset.1 hI), fun ε' hε' hEpsilonRelation => ?_⟩
    rw [Finset.mem_image] at hε'
    obtain ⟨J, hIndexJ, rfl⟩ := hε'
    exact projectionMatrix_mul_eq_zero ((atomIdeals_finite D).mem_toFinset.1 hI) ((atomIdeals_finite D).mem_toFinset.1 hIndexJ) fun h => hEpsilonRelation (h ▸ rfl)

end PureShimura2.EffectiveLieBound
