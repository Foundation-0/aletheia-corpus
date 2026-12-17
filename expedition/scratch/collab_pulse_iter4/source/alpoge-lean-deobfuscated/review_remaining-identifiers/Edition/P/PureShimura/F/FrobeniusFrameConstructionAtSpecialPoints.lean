/- Reading edition
Builds rational Frobenius-like matrices at special points as products of Galois conjugates
of eigen-segment matrices. It checks eigenvalue behaviour, projective height membership
and local weight compatibility for primes not dividing six.
-/

import P.PureShimura.G.GaloisConjugateCoordinateBounds
import P.PureShimura.R.ReductionModPFrameworkForThetaCoordinates

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.ZilberPinkStatement2
open Matrix Module Complex PureShimura2.L PureShimura2.Top.U PureShimura2.H.SpecialPointTorsion PureShimura2.LinearGroup.SpecialPointFixing PureShimura2.Top.RealRootApproximation
open hasTranslationInvariantSize (IsIntegralAutomorph minpolyRootSet)
open Transfer4 (RulePiece)
open H (segmentProfile)
open normProduct (IsBoundedIsogeny)
variable {n : ℕ} {D : Datum2} {x y : Vec2 D.n ℝ} {α β : SquareMatrix D.n ℚ} {d d' : ℕ}

theorem exists_galois_section_product (c : D.IsSpecialPoint y) (K : Top.TriBits) [FiniteDimensional ℚ K] [IsGalois ℚ K] (hIMem9 : I ∈ K) (hTagsInK : ∀ i, permutationTags y i ∈ K) :
    ∃ s : (K ≃ₐ[ℚ] K) → IsIntegralAutomorph, (∀ τ (a : K), s τ a = τ a) ∧ ∀ a ∈ K, a ≠ 0 → ∃ g, D.EquivariantBasisChanges D g ∧ realMatrix g *ᵥ y = y ∧
      g.map Rat.cast = ((Finset.univ.toList.map s).map fun σ : ℂ ≃+* ℂ => (segmentProfile D y a).map σ).prod := by
  classical
  let ι : SquareMatrix D.n K →+* SquareMatrix D.n ℂ := (algebraMap K ℂ).mapMatrix
  have inj : Function.Injective ι := map_injective (algebraMap K ℂ).injective
  have hRangeSmul : ∀ a ∈ K, ∀ M ∈ ι.range, a • M ∈ ι.range := fun a h _ ⟨M, e⟩ => e ▸ ⟨(⟨a, h⟩ : K) • M, rfl⟩
  have hAdMemRange : D.complexAdjoint y ∈ ι.range := ⟨ad D.L K fun i => ⟨_, hTagsInK i⟩, ad_map_ringHom _ _⟩
  have k2 : (2 : ℂ)⁻¹ ∈ K := inv_mem (ofNat_mem K 2)
  have r1 : D.bracket2 y ∈ ι.range := neg_mem (hRangeSmul _ k2 _ (add_mem (hRangeSmul _ hIMem9 _ hAdMemRange) (pow_mem hAdMemRange 2)))
  have r2 : D.pm y ∈ ι.range := hRangeSmul _ k2 _ (sub_mem (hRangeSmul _ hIMem9 _ hAdMemRange) (pow_mem hAdMemRange 2))
  choose s hs using fun τ : K ≃ₐ[ℚ] K => (Siegel2.F.complex_extensions_and_independence K.toSubfield (Finsupp.Countable.of_moduleFinite (R := ℚ) (M := K))).1
    ((algebraMap K ℂ).comp (τ : K →+* K))
  replace hs : ∀ (τ : K ≃ₐ[ℚ] K) (a : K), s τ a = τ a := hs
  have cm : ∀ (σ : ℂ ≃+* ℂ) a b, Commute ((segmentProfile D y a).map σ) (segmentProfile D y b) := fun σ a b => by
    have k : Commute (σ.symm.mapMatrix (D.complexAdjoint y)) (D.complexAdjoint y) := by
      have := ad_bracket_eq_commutator (L := D.L) (permutationTags y) (σ.symm ∘ permutationTags y)
      rw [show ad D.L ℂ (permutationTags y) *ᵥ _ = 0 from complexAdjoint_kills_conjugates c _, ad_zero] at this
      exact (congrArg (Commute · _) (ad_map_ringHom σ.symm.toRingHom (permutationTags y))).mpr (sub_eq_zero.1 this.symm).symm
    exact commute_scaledProfile b ((congrArg (Commute _) (σ.mapMatrix.apply_symm_apply _)).mp ((commute_scaledProfile a k).map σ.mapMatrix).symm)
  refine ⟨s, hs, fun a haMem a0 => ?_⟩
  have l1 := Finset.nodup_toList (Finset.univ : Finset (K ≃ₐ[ℚ] K))
  have hMemList := fun τ : K ≃ₐ[ℚ] K => Finset.mem_toList.2 (Finset.mem_univ τ)
  generalize (Finset.univ : Finset (K ≃ₐ[ℚ] K)).toList = l at l1 hMemList ⊢
  obtain ⟨m, hm⟩ : segmentProfile D y a ∈ ι.range := add_mem (add_mem (hRangeSmul _ haMem _ r1) (hRangeSmul _ (inv_mem haMem) _ r2))
    (sub_mem (sub_mem (one_mem _) r1) r2)
  have e : ∀ τ : K ≃ₐ[ℚ] K, (segmentProfile D y a).map (s τ) = ι (m.map τ) := fun τ => hm ▸ Matrix.ext fun i j => hs τ _
  have mp : ∀ ρ τ : K ≃ₐ[ℚ] K, (ρ : K →+* K).mapMatrix (m.map τ) = m.map (ρ * τ) := fun _ _ => rfl
  have c2 : ∀ ρ τ : K ≃ₐ[ℚ] K, Commute (m.map ρ) (m.map τ) := fun ρ τ => by
    have := Commute.map (Commute.of_map inj (x := m.map (τ⁻¹ * ρ)) (y := m) (by
      rw [← e, hm]; exact cm _ a a)) (τ : K →+* K).mapMatrix
    rwa [mp, mul_inv_cancel_left] at this
  choose g hg using fun i j => (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ)
    ((l.map fun τ : K ≃ₐ[ℚ] K => m.map τ).prod i j)).2 fun ρ => congrFun (congrFun ((map_list_prod
      (ρ : K →+* K).mapMatrix _).trans (List.Perm.prod_eq' (by
        rw [List.map_map, show _ ∘ _ = (fun τ : K ≃ₐ[ℚ] K => m.map τ) ∘ (ρ * ·) from funext (mp ρ), ← List.map_map]
        exact ((List.perm_ext_iff_of_nodup l1 (l1.map (mul_right_injective ρ))).2 fun τ => iff_of_true (hMemList τ)
          (List.mem_map.2 ⟨ρ⁻¹ * τ, hMemList _, mul_inv_cancel_left _ _⟩)).map _)
        (List.pairwise_map.2 (List.pairwise_of_forall c2))).symm) i) j
  have eg : (of g).map (Rat.cast : ℚ → ℂ) = ((l.map s).map fun σ : ℂ ≃+* ℂ => (segmentProfile D y a).map σ).prod := by
    rw [List.map_map, show (fun σ : ℂ ≃+* ℂ => (segmentProfile D y a).map σ) ∘ s = ι ∘ fun τ : K ≃ₐ[ℚ] K => m.map τ from funext e,
      ← List.map_map, ← map_list_prod]
    exact Matrix.ext fun i j => (map_ratCast (algebraMap K ℂ) _).symm.trans (congrArg (algebraMap K ℂ) (hg i j))
  obtain ⟨g1, g2, hMapEq56⟩ : harm D.L ((of g).map (Rat.cast : ℚ → ℂ)) ∧ IsUnit ((of g).map (Rat.cast : ℚ → ℂ)) ∧
      (of g).map (Rat.cast : ℚ → ℂ) *ᵥ permutationTags y = permutationTags y := by
    rw [eg]
    refine List.prod_induction (fun M => harm D.L M ∧ IsUnit M ∧ M *ᵥ permutationTags y = permutationTags y) (fun M M' p q => ⟨p.1.mul q.1,
      p.2.1.mul q.2.1, by rw [← mulVec_mulVec, q.2.2, p.2.2]⟩) ⟨fun x => by rw [one_mul, mul_one, one_mulVec], isUnit_one,
        one_mulVec _⟩ fun M k => ?_
    obtain ⟨σ, -, rfl⟩ := List.mem_map.1 k
    obtain ⟨h1, h2⟩ := scaledProfile_isAut_inverse c.1 a0
    have z : segmentProfile D y a *ᵥ (σ.symm ∘ permutationTags y) = σ.symm ∘ permutationTags y := by
      rw [scaledProfile_eigenvector a (s := 0) (by rw [iSmulAd, smul_mulVec, show ad D.L ℂ (permutationTags y) *ᵥ _ = 0 from complexAdjoint_kills_conjugates c _, smul_zero, zero_smul])]
      simp [selectCoordinateBlock]
    refine ⟨isHom_intMatrixToReal σ.symm.toRingHom ((congrArg _ (σ.mapMatrix.symm_apply_apply _)).mpr h1),
      (IsUnit.of_mul_eq_one _ h2).map σ.mapMatrix, funext fun i => ?_⟩
    have := σ.toRingHom.map_mulVec (segmentProfile D y a) (σ.symm ∘ permutationTags y) i
    rw [z, show σ.toRingHom ∘ σ.symm ∘ permutationTags y = permutationTags y from funext fun j => σ.apply_symm_apply _] at this
    exact this.symm.trans (σ.apply_symm_apply _)
  have fx : realMatrix (of g) *ᵥ y = y := funext fun i => ofReal_injective (congrFun ((complexify_mulVec2 _ y).trans ((congrArg (· *ᵥ permutationTags y)
    (Matrix.ext fun i j => ofReal_ratCast _)).trans hMapEq56)) i)
  exact ⟨of g, equivariantBasisChange_of_fixed c.1 g1 g2 fx, fx, eg⟩

theorem mem_all_valuation_iff_integral {A : SquareMatrix n ℚ} : (∀ i j, (d * A i j).den = 1) ↔ ∃ B : SquareMatrix n ℤ, B.map (Int.castRingHom ℚ) = (d : ℚ) • A :=
  ⟨fun h => ⟨of fun i j => (d * A i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h i j)⟩,
    fun ⟨B, e⟩ i j => (congrArg Rat.den (congrFun₂ e i j)).symm.trans (Rat.den_intCast _)⟩
theorem den_mul_eq_one2 {A B : SquareMatrix n ℚ} (h : ∀ i j, (d * A i j).den = 1) (h' : ∀ i j, (d' * B i j).den = 1) :
    ∀ i j, ((d * d' : ℕ) * (A * B) i j).den = 1 :=
  let ⟨a, e⟩ := mem_all_valuation_iff_integral.1 h; let ⟨b, e'⟩ := mem_all_valuation_iff_integral.1 h'
  mem_all_valuation_iff_integral.2 ⟨a * b, by rw [Matrix.map_mul, e, e', smul_mul_smul_comm, Nat.cast_mul]⟩
theorem hom_mul (h : D.Hom D α) (h' : D.Hom D β) : D.Hom D (α * β) := ⟨IsAdjointIntertwiner.mul h'.1 h.1, fun y a => by
  change realMatrix (α * β) *ᵥ y ∈ _
  rw [ratMatrixToReal_mul, ← mulVec_mulVec]
  exact h.2 _ (h'.2 y a)⟩
theorem absoluteProjectiveHeight_mul (h : IsBoundedIsogeny D D d α) (h' : IsBoundedIsogeny D D d' β) : IsBoundedIsogeny D D (d * d') (α * β) :=
  let ⟨a, b, γ, e, f, g, i⟩ := h; let ⟨a', b', γ', e', f', g', i'⟩ := h'
  ⟨mul_pos a a', hom_mul b b', γ' * γ, hom_mul e' e, by rw [mul_assoc, ← mul_assoc γ, f, one_mul, f'],
    by rw [mul_assoc, ← mul_assoc β, g', one_mul, g], fun k l => ⟨den_mul_eq_one2 (fun k l => (i k l).1) (fun k l => (i' k l).1) k l,
      mul_comm d' d ▸ den_mul_eq_one2 (fun k l => (i' l k).2) (fun k l => (i l k).2) l k⟩⟩
theorem exists_inverse_height (h : IsBoundedIsogeny D D d α) : ∃ β, IsBoundedIsogeny D D d β ∧ β * α = 1 :=
  let ⟨a, b, γ, e, f, g, i⟩ := h; ⟨γ, ⟨a, e, α, b, g, f, fun k l => (i l k).symm⟩, f⟩
theorem congruence_mem_projective_height_one (lv : F.CanonicalHeights2) {γ} (h : γ ∈ D.level2 3) : IsBoundedIsogeny D D 1 (castMap2 γ) :=
  have k := fun γ (h : γ ∈ D.level2 3) => ((lv D 3).2 γ (((lv D 3).1 γ).1 h).1).2.2
  ⟨one_pos, k γ h, castMap2 γ⁻¹, k _ (inv_mem h), (cast_integral_matrix_inv_products γ).2, (cast_integral_matrix_inv_products γ).1, fun i j => by simp [castMap2]⟩
theorem ad_commute_of_fixed (h : D.Hom D α) (e : realMatrix α *ᵥ x = x) (σ : IsIntegralAutomorph) : ad D.L ℂ (logHeight2 x σ) * hqMem3 ℂ α = hqMem3 ℂ α * ad D.L ℂ (logHeight2 x σ) := by
  rw [IsAdjointIntertwiner.splitting_map ℂ h.1, logHeight2, ← signMatrix, mulVec_smul, show hqMem3 ℂ α *ᵥ permutationTags x = permutationTags x from (congrArg (· *ᵥ permutationTags x)
    (Matrix.ext fun i j => (ofReal_ratCast _).symm)).trans ((complexify_mulVec2 _ x).symm.trans (congrArg permutationTags e))]
theorem exists_coprime_height {p : ℕ} (v : RulePiece p) (hx : x ∈ D.X) (h : D.EquivariantBasisChanges D α) (e : realMatrix α *ᵥ x = x) (a : hqMem3 ℂ α ∈ (On2 v.add7).matrix) {M}
    (b : M ∈ (On2 v.add7).matrix) (i : hqMem3 ℂ α * M = 1) : ∃ d, d.Coprime p ∧ IsBoundedIsogeny D D d α := by
  have u : IsUnit α.det := Ne.isUnit fun z => by
    have := congrArg det i
    rw [det_mul, hqMem3, ← Rat.cast_det, z, Rat.cast_zero, zero_mul, det_one] at this
    exact zero_ne_one this
  have f := nonsing_inv_mul α u
  obtain rfl : hqMem3 ℂ α⁻¹ = M := by rw [← mul_one (hqMem3 ℂ α⁻¹), ← i, ← mul_assoc, ← castMatrix_mul6, f, castMatrix_one4, one_mul]
  have k : ∀ (t : ℚ) (d : ℕ), t.den ∣ d → (d * t).den = 1 := by
    rintro t _ ⟨s, rfl⟩
    rw [Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul, Rat.den_intCast]
  refine ⟨∏ q : _ × _, (α q.1 q.2).den * (α⁻¹ q.2 q.1).den, Nat.Coprime.prod_left fun q _ =>
    (den_coprime_of_le_one v (a _ _)).mul_left (den_coprime_of_le_one v (b _ _)), Finset.prod_pos fun q _ => mul_pos (Rat.den_pos _) (Rat.den_pos _), h.2.2, α⁻¹,
    (equivariantBasisChange_of_fixed hx (harm.inv2 (IsAdjointIntertwiner.splitting_map ℂ h.2.2.1) i) (IsUnit.of_mul_eq_one_right _ i) (by
      rw [← congrArg (realMatrix α⁻¹ *ᵥ ·) e, mulVec_mulVec, ← ratMatrixToReal_mul, f, realMatrix_one, one_mulVec])).2.2, f, mul_nonsing_inv α u, fun i j => ?_⟩
  have := Finset.dvd_prod_of_mem (fun q : _ × _ => (α q.1 q.2).den * (α⁻¹ q.2 q.1).den) (Finset.mem_univ (i, j))
  exact ⟨k _ _ ((dvd_mul_right _ _).trans this), k _ _ ((dvd_mul_left _ _).trans this)⟩
theorem map_segmentProfile (a : ℂ) (σ : IsIntegralAutomorph) : (segmentProfile D x a).map σ = σ a • negProj (ad D.L ℂ (logHeight2 x σ)) + (σ a)⁻¹ • posProj (ad D.L ℂ (logHeight2 x σ)) +
    (1 - negProj (ad D.L ℂ (logHeight2 x σ)) - posProj (ad D.L ℂ (logHeight2 x σ))) := by
  have s : ∀ (c : ℂ) (M : SquareMatrix D.n ℂ), σ.toRingHom.mapMatrix (c • M) = σ c • σ.toRingHom.mapMatrix M := fun c M =>
    Matrix.ext fun i j => map_mul σ _ _
  change σ.toRingHom.mapMatrix _ = _
  simp only [ad_conjugate_eq_map, segmentProfile, upperProj_eq, pm_eq_lowerProj, negProj, posProj, map_add, map_sub, map_mul, map_one, s, map_inv₀, map_ofNat]
theorem segment_mulVec_eigen (a : ℂ) (σ : IsIntegralAutomorph) {s : ℂ} {z} (e : ad D.L ℂ (logHeight2 x σ) *ᵥ z = s • z) : (segmentProfile D x a).map σ *ᵥ z = selectCoordinateBlock (σ a) s • z := by
  simp only [map_segmentProfile, negProj, posProj, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, e, mulVec_smul, selectCoordinateBlock]
  module
theorem map_segmentProfile_mem {R : Subring ℂ} {a : ℂ} {σ : IsIntegralAutomorph} (t : (2 : ℂ)⁻¹ ∈ R) (h : ∀ i, logHeight2 x σ i ∈ R) (a1 : σ a ∈ R) (a2 : (σ a)⁻¹ ∈ R) :
    (segmentProfile D x a).map σ ∈ R.matrix := by
  have s : ∀ c ∈ R, ∀ M : SquareMatrix D.n ℂ, M ∈ R.matrix → c • M ∈ R.matrix := fun c u M w i j => R.mul_mem u (w i j)
  have k : ad D.L ℂ (logHeight2 x σ) ∈ R.matrix := sum_mem fun i _ => s _ (h i) _ fun _ _ => intCast_mem R _
  have k1_2 : negProj _ ∈ R.matrix := s _ t _ (sub_mem (mul_mem k k) k)
  have k2 : posProj _ ∈ R.matrix := s _ t _ (add_mem k (mul_mem k k))
  exact map_segmentProfile a σ ▸ add_mem (add_mem (s _ a1 _ k1_2) (s _ a2 _ k2)) (sub_mem (sub_mem (one_mem _) k1_2) k2)
theorem list_prod_mulVec_eigen {ι : Type} {M : ι → SquareMatrix n ℂ} {f : ι → ℂ} {z} (h : ∀ i, M i *ᵥ z = f i • z) (l : List ι) :
    (l.map M).prod *ᵥ z = (l.map f).prod • z := by
  induction l with
  | nil => simp
  | cons i l ih => rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ← mulVec_mulVec, ih, mulVec_smul, h, smul_smul,
      mul_comm]
def slotDegree (k : ℤ) : ℤ := if k = 0 then 2 else if k = 1 then 4 else 1
theorem finiteness_branch_of_auxiliary_results {k : ℤ} (h : |k| ≤ 1) : k = 0 ∨ k = 1 ∨ k = -1 := by have := abs_le.1 h; omega
section
variable {p : ℕ} (v : RulePiece p) {a b : ℂ} {k k' : ℤ}
theorem valuation_le_one_of_isIntegral12 (h : IsIntegral ℤ a) : v.ν a ≤ 1 := mem_of_isIntegral { On2 v.add7 with
  mem_or_inv_mem' := fun x => (le_total (v.ν x) 1).imp id fun l => (map_inv₀ v.ν x).trans_le (inv_le_one_of_one_le₀ l) } h
theorem valuation_eq_one_of_near_one (h : v.ν (a - 1) < 1) : v.ν a = 1 := by simpa using one_add_eq_one v.add7 h
theorem near_one_mul (h : v.ν (a - 1) < 1) (h' : v.ν (b - 1) < 1) : v.ν (a * b - 1) < 1 := by
  rw [show a * b - 1 = a * (b - 1) + (a - 1) by ring]
  exact add_lt_of_lt_of_lt v.add7 (by rwa [map_mul, valuation_eq_one_of_near_one v h, one_mul]) h
theorem selectCoordinateBlock_props (h : v.ν (a - 1) < 1) (l : |k| ≤ 1) : v.ν (selectCoordinateBlock a k - 1) < 1 ∧ selectCoordinateBlock (2 * a) k * slotDegree k = 2 * selectCoordinateBlock a k := by
  have a0 : a ≠ 0 := v.ν.pos_iff.1 (one_pos.trans_eq (valuation_eq_one_of_near_one v h).symm)
  obtain rfl | rfl | rfl := finiteness_branch_of_auxiliary_results l
  · simp [selectCoordinateBlock, slotDegree]
  · refine ⟨?_, by simp [selectCoordinateBlock, slotDegree]; ring⟩
    rwa [show selectCoordinateBlock a (1 : ℤ) - 1 = -a⁻¹ * (a - 1) by simp [selectCoordinateBlock]; field_simp; ring, map_mul, v.ν.map_neg, map_inv₀, valuation_eq_one_of_near_one v h,
      inv_one, one_mul]
  · exact ⟨by simpa [selectCoordinateBlock] using h, by simp [selectCoordinateBlock, slotDegree]⟩
theorem weight_eq_of_close (hpNotDvdSix : ¬ p ∣ 6) (l : |k| ≤ 1) (l' : |k'| ≤ 1) (h : v.ν (a * slotDegree k / 2 - 1) < 1) (h' : v.ν (b * slotDegree k' / 2 - 1) < 1)
    (e : v.ν (a - b) < 1) : k = k' := by_contra fun z => by
  have u : ∀ t : ℤ, t ∣ 6 ^ 2 → v.ν t = 1 := fun t w => scaleParameter v.add7 v.hp.1 (hasTranslationInvariantSize.nu_lt_one v) fun q =>
    hpNotDvdSix (v.hp.1.dvd_of_dvd_pow (n := 2) (by exact_mod_cast q.trans w))
  have t : slotDegree k ∣ 6 ^ 2 ∧ slotDegree k' ∣ 6 ^ 2 ∧ slotDegree k - slotDegree k' ∣ 6 ^ 2 := by
    revert z
    obtain rfl | rfl | rfl := finiteness_branch_of_auxiliary_results l <;> obtain rfl | rfl | rfl := finiteness_branch_of_auxiliary_results l' <;> decide
  have hLeMul3 : v.ν 2 = 1 := by simpa using u 2 (by decide)
  have hEq2 := valuation_eq_one_of_near_one v h'
  rw [map_div₀, map_mul, u _ t.2.1, hLeMul3, mul_one, div_one] at hEq2
  have := sub_lt_of_lt_of_lt v.add7 (sub_lt_of_lt_of_lt v.add7 h h') (show v.ν ((a - b) * slotDegree k / 2) < 1 by rwa [map_div₀, map_mul, u _ t.1, hLeMul3, mul_one, div_one])
  rw [show _ - _ - (a - b) * slotDegree k / 2 = b * (slotDegree k - slotDegree k' : ℤ) / 2 by push_cast; ring, map_div₀, map_mul, u _ t.2.2, hLeMul3, hEq2] at this
  simp at this
end

def IsAdmissibleFrobenius (D : Datum2) {p : ℕ} (v : RulePiece p) (x : Vec2 D.n ℝ) (δ : SquareMatrix D.n ℚ) : Prop := (∃ d, d.Coprime p ∧ IsBoundedIsogeny D D d δ) ∧ normProduct.translateWitt δ x = x ∧
  ∃ wt : ℂ → ℤ, (∀ z b, normProduct.ratMatrixToComplex δ *ᵥ z = b • z → ad D.L ℂ (I • permutationTags x) *ᵥ z = (wt b : ℂ) • z) ∧
    ∀ b ∈ minpolyRootSet δ, (∀ ε : ℝ, 0 < ε → ∃ q : ℚ, v.ν (b - q) < ε) ∧ ∀ b' ∈ minpolyRootSet δ, v.ν (b - b') < 1 → wt b = wt b'
theorem reg2 (c : D.IsSpecialPoint x) {N p : ℕ} (down2 : D.PrimePowerOrbitLocalSpec (D.partner x) N) (v : RulePiece p) (hpNotDvdSix : ¬ p ∣ 6) (hpNotDvd4 : ¬ (p : ℤ) ∣ N * (killingMatrix2 D.L ℤ).det)
    (K : Top.TriBits) [FiniteDimensional ℚ K] [IsGalois ℚ K] (hIMem9 : I ∈ K) (hTagsMem : ∀ i, permutationTags x i ∈ K) (o : hasTranslationInvariantSize.One v K) :
    ∃ δ, IsAdmissibleFrobenius D v x δ := by
  classical
  obtain ⟨s, hs, t⟩ := exists_galois_section_product c K hIMem9 hTagsMem
  obtain ⟨a, a1, a2⟩ := exists_nonarchimedean_separating_element v.add7 v.hp.1.ne_zero (hasTranslationInvariantSize.nu_lt_one v) o.2
  have hLeMul3 : v.ν 2 = 1 := by
    simpa using scaleParameter v.add7 v.hp.1 (hasTranslationInvariantSize.nu_lt_one v) (t := 2) fun q => hpNotDvdSix ((Int.natCast_dvd.1 q).trans (by decide))
  replace a1 : v.ν (a / 2 - 1) < 1 := by rwa [show (a : ℂ) / 2 - 1 = (a - 2) / 2 by ring, map_div₀, hLeMul3, div_one]
  have a3 : ∀ τ, v.ν (s τ a) = 1 := fun τ => by
    rw [hs]
    obtain rfl | e := eq_or_ne τ 1
    · simpa [hLeMul3] using valuation_eq_one_of_near_one v a1
    · exact valuation_eq_one_of_near_one v (a2 τ e)
  have a0 : (a : ℂ) ≠ 0 := fun z => by simpa [z] using a3 1
  obtain ⟨g, g1, g2, hMapEq56⟩ := t a a.2 a0
  rw [List.map_map] at hMapEq56
  have hi : ∀ σ i, logHeight2 x σ i ∈ On2 v.add7 := fun σ i => by
    have := valuation_le_one_of_isIntegral12 v (isIntegral_scaled_conjugate c down2 σ i)
    rwa [← Int.cast_natCast, ← Int.cast_mul, map_mul, scaleParameter v.add7 v.hp.1 (hasTranslationInvariantSize.nu_lt_one v) hpNotDvd4, one_mul] at this
  have t2 : (2 : ℂ)⁻¹ ∈ On2 v.add7 := (map_inv₀ v.ν 2).trans_le (by rw [hLeMul3, inv_one])
  have hInvMem : ∀ τ, (s τ a)⁻¹ ∈ On2 v.add7 := fun τ => (map_inv₀ v.ν _).trans_le (by rw [a3, inv_one])
  obtain ⟨m1, M, hgMem, hMulInv⟩ : hqMem3 ℂ g ∈ (On2 v.add7).matrix ∧ ∃ M ∈ (On2 v.add7).matrix, hqMem3 ℂ g * M = 1 := by
    rw [hqMem3, hMapEq56]
    refine List.prod_induction (fun A : SquareMatrix D.n ℂ => A ∈ (On2 v.add7).matrix ∧ ∃ M ∈ (On2 v.add7).matrix, A * M = 1)
      (fun A B ⟨p1, M, p2, hMul⟩ ⟨hBMem, M', hMMem, hEq⟩ => ⟨mul_mem p1 hBMem, M' * M, mul_mem hMMem p2, by
        rw [mul_assoc, ← mul_assoc B, hEq, one_mul, hMul]⟩) ⟨one_mem _, 1, one_mem _, one_mul _⟩ (List.forall_mem_map.2 fun τ _ =>
      ⟨map_segmentProfile_mem t2 (hi _) (a3 τ).le (hInvMem τ), _, map_segmentProfile_mem (a := (a : ℂ)⁻¹) t2 (hi (s τ)) (by rw [map_inv₀]; exact hInvMem τ)
        (by rw [map_inv₀, inv_inv]; exact (a3 τ).le), ?_⟩)
    exact (map_mul (s τ).mapMatrix _ _).symm.trans (by rw [(scaledProfile_isAut_inverse c.1 a0).2, map_one])
  have key : ∀ b z (k : ℤ), z ≠ 0 → |k| ≤ 1 → hqMem3 ℂ g *ᵥ z = b • z → ad D.L ℂ (logHeight2 x (.refl ℂ)) *ᵥ z = (k : ℂ) • z →
      b ∈ K ∧ v.ν (b * slotDegree k / 2 - 1) < 1 := fun b z k z0 k1_2 e1 e2 => by
    obtain ⟨u, ⟨u1 : hqMem3 ℂ g *ᵥ u = b • u, hEigen19 : _ *ᵥ u = (k : ℂ) • u⟩, u0, f⟩ := exists_common_eigenvector2 (F := fun τ => ad D.L ℂ (logHeight2 x (s τ)))
      (fun τ => ad_cube_eq_self c.1 _) (fun _ _ => ad_commute_of_mem_partner c (logHeight_mem_degreeBlock_partner c _) (logHeight_mem_degreeBlock_partner c _)) Finset.univ.toList
      (V := eigenspace2 (hqMem3 ℂ g) b ⊓ eigenspace2 (ad D.L ℂ (logHeight2 x (.refl ℂ))) k) (fun τ w m => ⟨eigenspace_invariant_of_commute (ad_commute_of_fixed g1.2.2 g2 _) _ w m.1,
        eigenspace_invariant_of_commute (ad_commute_of_mem_partner c (logHeight_mem_degreeBlock_partner c _) (logHeight_mem_degreeBlock_partner c _)) _ w m.2⟩) ⟨e1, e2⟩ z0
    choose κ hKappa2 hKappaEq2 using fun τ => f τ (Finset.mem_toList.2 (Finset.mem_univ τ))
    rw [hqMem3, hMapEq56, Function.comp_def, list_prod_mulVec_eigen fun τ => segment_mulVec_eigen a (s τ) (hKappaEq2 τ), Finset.prod_map_toList] at u1
    obtain rfl := smul_left_injective ℂ u0 u1
    rw [← show logHeight2 x (s 1) = logHeight2 x (.refl ℂ) from funext fun i => hs 1 ⟨_, mul_mem hIMem9 (hTagsMem i)⟩, hKappaEq2] at hEigen19
    obtain rfl := Int.cast_injective (smul_left_injective ℂ u0 hEigen19)
    simp only [hs]
    refine ⟨prod_mem fun τ _ => ?_, ?_⟩
    · have := (τ a).2
      obtain e | e | e := finiteness_branch_of_auxiliary_results (hKappa2 τ) <;> simp [selectCoordinateBlock, e]
    · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ 1), mul_assoc, show (((1 : K ≃ₐ[ℚ] K) a : K) : ℂ) = 2 * (a / 2) by
        simp; ring, (selectCoordinateBlock_props v a1 k1_2).2, mul_left_comm, mul_div_cancel_left₀ _ two_ne_zero]
      exact near_one_mul v (Finset.prod_induction _ (fun w => v.ν (w - 1) < 1) (fun _ _ => near_one_mul v) (by simp) fun τ m =>
        (selectCoordinateBlock_props v (a2 τ (Finset.ne_of_mem_erase m)) (hKappa2 τ)).1) (selectCoordinateBlock_props v a1 k1_2).1
  have ex : ∀ b ∈ minpolyRootSet g, b ∈ K ∧ ∃ k, |k| ≤ 1 ∧ v.ν (b * slotDegree k / 2 - 1) < 1 := fun b m =>
    let ⟨_, z0, e⟩ := mem_minpoly_rootSet_iff_eigenvalue.1 m
    let ⟨u, u1, u0, k, k1_2, k2⟩ := exists_eigenvector_small_eigenvalue (ad_cube_eq_self c.1 _) (eigenspace_invariant_of_commute (ad_commute_of_fixed g1.2.2 g2 (.refl ℂ)) b) e z0
    (key b u k u0 k1_2 u1 k2).imp_right fun w => ⟨k, k1_2, w⟩
  refine ⟨g, exists_coprime_height v c.1 g1 g2 m1 hgMem hMulInv, g2,
    fun b => Classical.epsilon fun k => |k| ≤ 1 ∧ v.ν (b * slotDegree k / 2 - 1) < 1, fun z b => wt (ad_cube_eq_self c.1 (.refl ℂ))
      (ad_commute_of_fixed g1.2.2 g2 _) fun u k u0 k1_2 e1 e2 => ?_, fun b m => ⟨o.2 b (ex b m).1, fun b' m' => ?_⟩⟩
  · have := Classical.epsilon_spec (ex b (mem_minpoly_rootSet_iff_eigenvalue.2 ⟨u, u0, e1⟩)).2
    exact weight_eq_of_close v hpNotDvdSix k1_2 this.1 (key b u k u0 k1_2 e1 e2).2 this.2 (by simp)
  · have := Classical.epsilon_spec (ex b m).2
    have t' := Classical.epsilon_spec (ex b' m').2
    exact weight_eq_of_close v hpNotDvdSix this.1 t'.1 this.2 t'.2
end PureShimura2.ZilberPinkStatement2
