/- Reading edition
Extends rational representations linearly over fields, checks compatibility with
complexification, Galois twists and brackets, and constructs a faithful cyclic rational
representation of the complexified block of bounded dimension.
-/

import P.PureShimura.W.WordLengthFiltrationOfAlgebras
import P.PureShimura.L.LadicLieAlgebraTorsionBoundStatements
import P.PureShimura.R.RationalSubspaceRealSpans

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HasPermutationExpansion
open Matrix Complex PureShimura2.L PureShimura2.BinaryPolynomial2
open Lie (monoElt)
section
variable {n : ℕ} {ι : Type} (ρ : Vec2 n ℚ →ₗ[ℚ] Matrix ι ι ℚ) {U : RationalSubspace n} {L : LieLattice2 n}
def guardedPhi (K : Type) [Field K] [CharZero K] : Vec2 n K →ₗ[K] Matrix ι ι K :=
  Fintype.linearCombination K fun i => (ρ (Pi.single i 1)).map Rat.cast
theorem linearExtension_ratCast (K : Type) [Field K] [CharZero K] (x : Vec2 n ℚ) : guardedPhi ρ K (fun i => x i) = (ρ x).map Rat.cast := by
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  ext a b
  simp [guardedPhi, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem linearExtension_real_ratCast (x : Vec2 n ℚ) : guardedPhi ρ ℝ (countable_algebraicClosure_rat x) = (ρ x).map Rat.cast := linearExtension_ratCast ρ ℝ x
theorem linearExtension_complexify (x : Vec2 n ℝ) : guardedPhi ρ ℂ (permutationTags x) = (guardedPhi ρ ℝ x).map ofReal := by
  ext a b; simp [guardedPhi, Fintype.linearCombination_apply, Matrix.sum_apply, permutationTags]
theorem complexify_ratCast2 (x : Vec2 n ℚ) : permutationTags (countable_algebraicClosure_rat x) = fun i => (x i : ℂ) := funext fun _ => ofReal_ratCast _
theorem complexify_mem_iff_mem_real {x : Vec2 n ℝ} : permutationTags x ∈ degreeBlock U ↔ x ∈ project2 U :=
  ⟨fun h => mem_real_span_iff_rho_add_central.2 fun φ => mem_rationalSpan_iff_forall_functional.1 h (φ ∘ₗ reLm.restrictScalars ℚ),
    fun h => mem_rationalSpan_iff_forall_functional.2 fun φ => mem_real_span_iff_rho_add_central.1 h (φ ∘ₗ ofRealAm.toLinearMap.restrictScalars ℚ)⟩
theorem span_le_of_real_mem {W : Submodule ℂ (Vec2 n ℂ)} (h : ∀ x ∈ U, permutationTags (countable_algebraicClosure_rat x) ∈ W) : degreeBlock U ≤ W :=
  Submodule.span_le.2 (Set.image_subset_iff.2 h)
theorem galois_mem_complexBlock (τ : ℂ ≃+* ℂ) {x : Vec2 n ℂ} (h : x ∈ degreeBlock U) : τ ∘ x ∈ degreeBlock U :=
  mem_rationalSpan_iff_forall_functional.2 fun φ => mem_rationalSpan_iff_forall_functional.1 h (φ ∘ₗ τ.toAddMonoidHom.toRatLinearMap)
theorem galois_bracket (τ : ℂ ≃+* ℂ) (x y : Vec2 n ℂ) : τ ∘ monoElt L ℂ x y = monoElt L ℂ (τ ∘ x) (τ ∘ y) := funext fun i => by
  simp [monoElt, ad, mulVec, dotProduct, Matrix.sum_apply]
theorem complexify_ad (u v : Vec2 n ℝ) : permutationTags (ad L ℝ u *ᵥ v) = monoElt L ℂ (permutationTags u) (permutationTags v) := by rw [monoElt, ad_complexify, complexify_mulVec2]
theorem bracket_span_mem {s : Set (Vec2 n ℂ)} {W : Submodule ℂ (Vec2 n ℂ)} (h : ∀ x ∈ s, ∀ y ∈ s, monoElt L ℂ x y ∈ W) :
    ∀ x ∈ Submodule.span ℂ s, ∀ y ∈ Submodule.span ℂ s, monoElt L ℂ x y ∈ W := fun x a y b => by
  induction a using Submodule.span_induction with
  | mem x a => exact Submodule.span_le (p := W.comap (ad L ℂ x).mulVecLin).2 (fun z c => h x a z c) b
  | zero => rw [monoElt, ad_zero, zero_mulVec]; exact zero_mem _
  | add _ _ _ _ p q => rw [monoElt, ad_add, add_mulVec]; exact add_mem p q
  | smul c _ _ p => rw [monoElt, ad_smul, smul_mulVec]; exact W.smul_mem c p
end
variable {D : Datum2} {y : Vec2 D.n ℝ} {U : RationalSubspace D.n}
theorem complexBlock_isLieSub (h : D.Sub U) : Lie.Sub D.L (degreeBlock U) := bracket_span_mem (by
  rintro _ ⟨x, a, rfl⟩ _ ⟨z, b, rfl⟩
  rw [← complexify_ad, ad_cast_mulVec_cast]; exact complexify_mem_iff_mem_real.2 (cast_mem_realSpan (h x a z b)))
theorem hodge_projection_fixes_eigenvector {z : Vec2 D.n ℂ} {s : ℂ} (s1 : s * s = 1) (h : D.complexAdjoint y *ᵥ z = (I * s) • z) : D.bracket2 y *ᵥ z = z ∨ D.pm y *ᵥ z = z := by
  refine (mul_self_eq_one_iff.1 s1).imp (fun e => ?_) fun e => ?_ <;> subst e <;>
    simp only [Datum2.bracket2, Datum2.pm, neg_mulVec, smul_mulVec, add_mulVec, sub_mulVec, pow_two, ← mulVec_mulVec, h, mulVec_smul] <;>
    match_scalars <;> linear_combination -I_mul_I

section
variable (fx : ∀ c : ℂ, (∀ σ : ℂ ≃+* ℂ, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) {P : Type} [Ring P] [Algebra ℂ P]
  (j : Vec2 D.n ℂ →ₗ[ℂ] P) (T : (ℂ ≃+* ℂ) → P →+* P) (T1 : ∀ τ x, T τ (j x) = j (τ ∘ x)) (t : D.IsMinimalLie U y)
  (hb : ∀ x ∈ degreeBlock U, ∀ z ∈ degreeBlock U, j (monoElt D.L ℂ x z) = j x * j z - j z * j x)
  (hs : ∀ x ∈ degreeBlock U, D.bracket2 y *ᵥ x = x ∨ D.pm y *ᵥ x = x → j x ^ 2 = 0)
include fx T1 t hb hs
theorem complexBlock_span_square_zero : degreeBlock U = Submodule.span ℂ {x ∈ degreeBlock U | j x ^ 2 = 0} := by
  refine le_antisymm ?_ (Submodule.span_le.2 fun _ a => a.1)
  generalize e : Submodule.span ℂ {x ∈ degreeBlock U | j x ^ 2 = 0} = W
  have m : ∀ x ∈ degreeBlock U, j x ^ 2 = 0 → x ∈ W := fun x a b => e ▸ Submodule.subset_span ⟨a, b⟩
  have s := complexBlock_isLieSub t.1.2.1
  have a1 : ∀ x ∈ degreeBlock U, j x ^ 2 = 0 → ∀ z ∈ degreeBlock U, j z ^ 2 = 0 →
      z + monoElt D.L ℂ x z + (2 : ℂ)⁻¹ • monoElt D.L ℂ x (monoElt D.L ℂ x z) ∈ W := fun x a b z c d => by
    refine m _ (add_mem (add_mem c (s x a z c)) (Submodule.smul_mem _ _ (s x a _ (s x a z c)))) ?_
    rw [map_add, map_add, map_smul, hb x a _ (s x a z c), hb x a z c]
    generalize j x = X, j z = Z at b d
    rw [show X * (X * Z - Z * X) - (X * Z - Z * X) * X = (2 : ℂ) • -(X * Z * X) by
      rw [two_smul]; linear_combination (norm := noncomm_ring) b * Z + Z * b, inv_smul_smul₀ two_ne_zero]
    linear_combination (norm := noncomm_ring) (1 + X) * d * (1 - X) - (1 + X) * Z * b * Z * (1 - X)
  have w : Lie.Sub D.L W := fun x a z b => bracket_span_mem (by
    rintro x ⟨a, b⟩ z ⟨c, d⟩
    have := W.smul_mem 2⁻¹ (sub_mem (a1 x a b z c d) (a1 (-x) (neg_mem a) (by rw [map_neg, neg_sq, b]) z c d))
    simp only [monoElt, ad_neg, neg_mulVec, mulVec_neg, neg_neg] at this ⊢
    convert this using 1; module) x (e ▸ a) z (e ▸ b)
  obtain ⟨U', u⟩ : ∃ U' : RationalSubspace D.n, ∀ x, x ∈ U' ↔ permutationTags (countable_algebraicClosure_rat x) ∈ W :=
    ⟨(W.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _), fun x => by rw [complexify_ratCast2]; rfl⟩
  have d : W ≤ degreeBlock U' := dual_apply_sum_mul_eval fx (fun τ x a => by
    rw [← e] at a
    induction a using Submodule.span_induction with
    | mem x a => exact m _ (galois_mem_complexBlock τ a.1) (by rw [← T1, ← map_pow, a.2, map_zero])
    | zero => rw [show τ ∘ (0 : Vec2 D.n ℂ) = 0 from funext fun _ => map_zero τ]; exact zero_mem _
    | add x z _ _ a b => exact (show τ ∘ (x + z) = τ ∘ x + τ ∘ z from funext fun _ => map_add τ _ _) ▸ add_mem a b
    | smul c x _ a => exact (show τ ∘ (c • x) = τ c • τ ∘ x from funext fun _ => map_mul τ _ _) ▸ W.smul_mem _ a)
    fun q a => by rw [← complexify_ratCast2] at a ⊢; exact complexify_mem_iff_mem_real.2 (cast_mem_realSpan ((u q).2 a))
  refine span_le_of_real_mem fun x a => (u x).1 (t.2 U' (fun x a z b => (u _).2 ?_) (fun x a => complexify_mem_iff_mem_real.1 (d ?_)) a)
  · rw [← ad_cast_mulVec_cast, complexify_ad]; exact w _ ((u x).1 a) _ ((u z).1 b)
  have k : ∀ s : ℂ, s * s = 1 → permutationTags x - (I * s) • permutationTags (ad D.L ℝ y *ᵥ x) ∈ W := fun s s1 => by
    have c := sub_mem (complexify_mem_iff_mem_real.2 a.1) (Submodule.smul_mem _ (I * s) (complexify_mem_iff_mem_real.2 (ad_mulVec_mem_of_generators t.1.2.2 x a.1)))
    refine m _ c (hs _ c (hodge_projection_fixes_eigenvector s1 ?_))
    rw [Datum2.complexAdjoint, mulVec_sub, mulVec_smul, ad_complexify, ← complexify_mulVec2, ← complexify_mulVec2, ad_sq_on_pp_eq_neg t.1.1 a.2,
      show permutationTags (-x) = -permutationTags x from funext fun _ => ofReal_neg _]
    match_scalars
    · linear_combination s * s * I_mul_I - s1
    · ring
  convert W.smul_mem 2⁻¹ (add_mem (k 1 (one_mul 1)) (k (-1) (by simp))) using 1; module
theorem exists_faithful_rational_representation (hMulLe17 : ∀ τ (c : ℂ) a, T τ (c • a) = τ c • T τ a) : ∃ m ≤ (D.n + 1) ^ D.n, ∃ (ρ : Vec2 D.n ℚ →ₗ[ℚ] SquareMatrix m ℚ)
    (v₀ : Fin m → ℂ) (Λ : Algebra.adjoin ℂ (j '' degreeBlock U) →ₐ[ℂ] SquareMatrix m ℂ), Function.Bijective (fun a => Λ a *ᵥ v₀) ∧
      ∀ x (h : x ∈ degreeBlock U), guardedPhi ρ ℂ x = Λ ⟨j x, Algebra.subset_adjoin ⟨x, h, rfl⟩⟩ := by
  classical
  obtain ⟨s, s1, s2, hLinIndep2⟩ := exists_linearIndependent ℂ {x ∈ degreeBlock U | j x ^ 2 = 0}
  rw [← complexBlock_span_square_zero fx j T T1 t hb hs] at s2
  have := hLinIndep2.setFinite.fintype
  have k : Fintype.card s ≤ D.n := by simpa using hLinIndep2.fintype_card_le_finrank
  have hInSpan : ∀ x ∈ degreeBlock U, j x ∈ Submodule.span ℂ (Set.range fun i : s => j i) := fun x a => by
    rw [← Set.image_eq_range, ← Submodule.map_span, s2]; exact ⟨x, a, rfl⟩
  have le : (Algebra.adjoin ℂ (j '' degreeBlock U)).toSubmodule ≤ _ := fun a h => mem_span_bounded_words_of_pow (x := fun i : s => j i) (e := 1)
    (fun i l => by rw [← hb _ (s1 i.2).1 _ (s1 l.2).1]; exact hInSpan _ (complexBlock_isLieSub t.1.2.1 _ (s1 i.2).1 _ (s1 l.2).1))
    (fun i => by rw [(s1 i.2).2]; exact zero_mem _)
    (Algebra.adjoin_le (by rintro _ ⟨x, a, rfl⟩; exact Algebra.span_le_adjoin _ _ (hInSpan x a)) h)
  have hFinite := Module.Finite.span_of_finite ℂ (Set.finite_range fun f : Fin (Fintype.card s * 1) → Option s =>
    (List.ofFn fun l => (f l).elim 1 fun i : s => j i).prod)
  have : FiniteDimensional ℂ (Algebra.adjoin ℂ (j '' degreeBlock U)) := Submodule.finiteDimensional_of_le le
  have rk : Module.finrank ℂ (Algebra.adjoin ℂ (j '' degreeBlock U)) ≤ (D.n + 1) ^ D.n :=
    ((Submodule.finrank_mono le).trans (finrank_range_le_card _)).trans (by
    rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, mul_one]
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) k))
  have q : ∀ τ x, T τ (j (permutationTags (countable_algebraicClosure_rat x))) = j (permutationTags (countable_algebraicClosure_rat x)) := fun τ x => by
    rw [T1, complexify_ratCast2]; congr 1; exact funext fun _ => map_ratCast τ _
  let j' : degreeBlock U →ₗ[ℂ] Algebra.adjoin ℂ (j '' degreeBlock U) := (j ∘ₗ (degreeBlock U).subtype).codRestrict
    (Algebra.adjoin ℂ (j '' degreeBlock U)).toSubmodule fun x => Algebra.subset_adjoin ⟨x, x.2, rfl⟩
  obtain ⟨R, hR⟩ := j'.exists_extend
  replace hR : ∀ x (h : x ∈ degreeBlock U), R x = ⟨j x, Algebra.subset_adjoin ⟨x, h, rfl⟩⟩ := fun x h => LinearMap.congr_fun hR ⟨x, h⟩
  obtain ⟨F, f1, f2, hLinIndep⟩ := exists_linearIndependent ℂ {a : Algebra.adjoin ℂ (j '' degreeBlock U) | ∀ τ, T τ a = a}
  have top : ⊤ ≤ Submodule.span ℂ (Set.range (Subtype.val : F → _)) := by
    rw [Subtype.range_coe, f2]
    have g : ∀ a : Algebra.adjoin ℂ (j '' degreeBlock U), (∀ τ, T τ a = a) →
      a ∈ Submodule.span ℂ {a : Algebra.adjoin ℂ (j '' degreeBlock U) | ∀ τ, T τ a = a} := fun a h => Submodule.subset_span h
    rintro ⟨a, h⟩ -
    induction h using Algebra.adjoin_induction with
    | mem _ h =>
      obtain ⟨x, h, rfl⟩ := h
      rw [← hR x h]
      refine Submodule.mem_comap.1 (span_le_of_real_mem (fun x a => Submodule.mem_comap.2 (g _ fun τ => ?_)) h)
      rw [hR _ (complexify_mem_iff_mem_real.2 (cast_mem_realSpan a))]; exact q τ x
    | algebraMap r =>
      have := Submodule.smul_mem _ r (g 1 fun τ => map_one (T τ))
      rwa [← Algebra.algebraMap_eq_smul_one] at this
    | add _ _ _ _ a b => exact add_mem a b
    | mul _ _ _ _ a b =>
      have := Submodule.mul_mem_mul a b
      rw [Submodule.span_mul_span] at this
      refine Submodule.span_mono ?_ this
      rintro _ ⟨a, c, b, d, rfl⟩ τ
      exact (map_mul (T τ) _ _).trans (congrArg₂ _ (c τ) (d τ))
  have := hLinIndep.setFinite.fintype
  obtain ⟨b, hBasisFixed⟩ : ∃ b : Module.Basis (Fin (Fintype.card F)) ℂ (Algebra.adjoin ℂ (j '' degreeBlock U)), ∀ i τ, T τ (b i) = b i :=
    ⟨(Module.Basis.mk hLinIndep top).reindex (Fintype.equivFin F), fun i => by
      rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]; exact f1 (Subtype.prop _)⟩
  have hRatCoord : ∀ a : Algebra.adjoin ℂ (j '' degreeBlock U), (∀ τ, T τ a = a) → ∀ i, ∃ r : ℚ, (r : ℂ) = b.repr a i := fun a h i =>
    fx _ fun τ => by
      have : ∑ i, τ (b.repr a i) • b i = a := Subtype.ext (by
        conv_rhs => rw [← h τ, ← b.sum_repr a]
        simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, map_sum, hMulLe17, hBasisFixed])
      conv_rhs => rw [← this, b.repr_sum_self]
  obtain ⟨φ, hφ⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
  refine ⟨_, hLinIndep.fintype_card_le_finrank.trans rk, φ.mapMatrix ∘ₗ ((Algebra.leftMulMatrix b).toLinearMap ∘ₗ R).restrictScalars ℚ ∘ₗ
    (Algebra.linearMap ℚ ℂ).compLeft _, b.repr 1, Algebra.leftMulMatrix b, ?_, fun x h => ?_⟩
  · simp only [Algebra.leftMulMatrix_mulVec_repr, mul_one]; exact b.equivFun.bijective
  rw [← hR x h]
  refine span_le_of_real_mem (W := LinearMap.eqLocus _ ((Algebra.leftMulMatrix b).toLinearMap ∘ₗ R)) (fun x a => ?_) h
  rw [LinearMap.mem_eqLocus, complexify_ratCast2, linearExtension_ratCast]
  ext r s
  change (φ (Algebra.leftMulMatrix b (R fun i => x i) r s) : ℂ) = Algebra.leftMulMatrix b (R fun i => x i) r s
  obtain ⟨c, e⟩ := hRatCoord (R (permutationTags (countable_algebraicClosure_rat x)) * b s) (fun τ => by
    rw [hR _ (complexify_mem_iff_mem_real.2 (cast_mem_realSpan a))]; exact (map_mul (T τ) _ _).trans (congrArg₂ _ (q τ x) (hBasisFixed s τ))) r
  rw [Algebra.leftMulMatrix_eq_repr_mul, ← complexify_ratCast2, ← e]
  exact congrArg _ (LinearMap.congr_fun hφ c)
end

def slotDegree {m : ℕ} (τ : ℂ ≃+* ℂ) (σ : Vec2 D.n ℂ →ₗ[ℂ] SquareMatrix m ℂ) : Vec2 D.n ℂ →ₗ[ℂ] SquareMatrix m ℂ where
  toFun x := τ.symm.mapMatrix (σ (τ ∘ x))
  map_add' x z := by rw [show τ ∘ (x + z) = τ ∘ x + τ ∘ z from funext fun _ => map_add τ _ _, map_add, map_add]
  map_smul' c x := by
    rw [show τ ∘ (c • x) = τ c • τ ∘ x from funext fun _ => map_mul τ _ _, map_smul]; ext; simp
theorem galoisTwist_preserves_special {m : ℕ} (τ : ℂ ≃+* ℂ) {σ : Vec2 D.n ℂ →ₗ[ℂ] SquareMatrix m ℂ} (h : SpecialSet2 y U σ) : SpecialSet2 y U (slotDegree τ σ) := fun x a =>
  ⟨fun z b => by
    change τ.symm.mapMatrix (σ (τ ∘ _)) = _
    rw [galois_bracket, (h _ (galois_mem_complexBlock τ a)).1 _ (galois_mem_complexBlock τ b), map_sub, map_mul, map_mul]; rfl, fun p τ' => by
    change τ.symm.mapMatrix (σ ((τ'.trans τ) ∘ x)) ^ 2 = 0
    rw [← map_pow, (h x a).2 p, map_zero]⟩
theorem univ2 (fx : ∀ c : ℂ, (∀ σ : ℂ ≃+* ℂ, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) (t : D.IsMinimalLie U y) :
    ∃ m ≤ (D.n + 1) ^ D.n, ∃ (ρ : Vec2 D.n ℚ →ₗ[ℚ] SquareMatrix m ℚ) (v₀ : Fin m → ℂ), SpecialSet2 y U (guardedPhi ρ ℂ) ∧
      Set.BijOn (fun A : SquareMatrix m ℂ => A *ᵥ v₀) (Algebra.adjoin ℂ (guardedPhi ρ ℂ '' degreeBlock U)) Set.univ ∧
      ∀ m' (σ : Vec2 D.n ℂ →ₗ[ℂ] SquareMatrix m' ℂ), SpecialSet2 y U σ →
        ∃ f : Algebra.adjoin ℂ (guardedPhi ρ ℂ '' degreeBlock U) →ₐ[ℂ] SquareMatrix m' ℂ, ∀ x (h : x ∈ degreeBlock U), f ⟨_, Algebra.subset_adjoin ⟨x, h, rfl⟩⟩ = σ x := by
  let S := Σ m, {σ : Vec2 D.n ℂ →ₗ[ℂ] SquareMatrix m ℂ // SpecialSet2 y U σ}
  let j : Vec2 D.n ℂ →ₗ[ℂ] ∀ s : S, SquareMatrix s.1 ℂ := LinearMap.pi fun s => s.2.1
  have hb : ∀ x ∈ degreeBlock U, ∀ z ∈ degreeBlock U, j (monoElt D.L ℂ x z) = j x * j z - j z * j x := fun x a z b =>
    funext fun s => (s.2.2 x a).1 z b
  obtain ⟨m, hm, ρ, v₀, Λ, l1, hRep⟩ := exists_faithful_rational_representation fx j (fun τ => RingHom.pi fun s => τ.toRingHom.mapMatrix.comp
      (Pi.evalRingHom (fun s : S => SquareMatrix s.1 ℂ) ⟨s.1, slotDegree τ s.2.1, galoisTwist_preserves_special τ s.2.2⟩))
    (fun τ x => funext fun s => Matrix.ext fun _ _ => τ.apply_symm_apply _) t hb
    (fun x a p => funext fun s => (s.2.2 x a).2 p (.refl ℂ)) fun τ c a => funext fun s => Matrix.ext fun _ _ => map_mul τ _ _
  have i : Function.Injective Λ := fun a b e => l1.1 (congrArg (· *ᵥ v₀) e)
  have e : Algebra.adjoin ℂ (guardedPhi ρ ℂ '' degreeBlock U) = Λ.range := by
    rw [← Algebra.map_top, ← Algebra.adjoin_adjoin_coe_preimage, AlgHom.map_adjoin]
    congr 1; ext A
    exact ⟨fun ⟨x, a, b⟩ => ⟨_, ⟨x, a, rfl⟩, (hRep x a).symm.trans b⟩,
      fun ⟨_, ⟨x, a, b⟩, c⟩ => ⟨x, a, (hRep x a).trans ((congrArg Λ (Subtype.ext b)).trans c)⟩⟩
  refine ⟨m, hm, ρ, v₀, fun x a => ⟨fun z b => ?_, fun p τ => ?_⟩, ?_, fun m' σ h => ⟨((Pi.evalAlgHom ℂ (fun s : S => SquareMatrix s.1 ℂ)
    ⟨m', σ, h⟩).comp (Subalgebra.val _)).comp ((AlgEquiv.ofInjective Λ i).symm.toAlgHom.comp (Subalgebra.inclusion e.le)),
    fun x a => ?_⟩⟩
  · rw [hRep x a, hRep z b, hRep _ (complexBlock_isLieSub t.1.2.1 x a z b), ← map_mul, ← map_mul, ← map_sub]
    exact congrArg Λ (Subtype.ext (hb x a z b))
  · rw [hRep _ (galois_mem_complexBlock τ a), ← map_pow, ← map_zero Λ]
    exact congrArg Λ (Subtype.ext (funext fun s => (s.2.2 x a).2 p τ))
  · rw [e]
    refine ⟨fun _ _ => trivial, ?_, fun v _ => ?_⟩
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h; exact congrArg Λ (l1.1 h)
    · obtain ⟨a, h⟩ := l1.2 v; exact ⟨_, ⟨a, rfl⟩, h⟩
  · exact congrArg (fun a : Algebra.adjoin ℂ (j '' degreeBlock U) => a.1 ⟨m', σ, h⟩)
      ((AlgEquiv.ofInjective Λ i).symm_apply_eq.2 (Subtype.ext (hRep x a) :
        Subalgebra.inclusion e.le ⟨_, Algebra.subset_adjoin ⟨x, a, rfl⟩⟩ = AlgEquiv.ofInjective Λ i ⟨j x, Algebra.subset_adjoin ⟨x, a, rfl⟩⟩))

end PureShimura2.HasPermutationExpansion
