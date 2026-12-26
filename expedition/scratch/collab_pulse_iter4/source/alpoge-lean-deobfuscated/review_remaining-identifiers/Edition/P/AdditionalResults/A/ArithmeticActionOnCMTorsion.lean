/- Reading edition
Uses the arithmetic action on torsion and the embedding of rational
points into fixed points to bound both CM-fixed and rational torsion.
-/

import P.AdditionalResults.T.TorsionParametrizationReductions

set_option autoImplicit false
noncomputable section
namespace TorsionPoints2.P.CMTorsionAction
open NumberFieldHeights4 CategoryTheory AlgebraicGeometry MonObj Matrix Multiplicative
open Siegel2 (SymplecticIndex)
open Siegel2.ThetaAndLieBounds (ComplexSubfield)

theorem reduceMod_mul3 {I : Type} [Fintype I] [DecidableEq I] (n : ℕ+) (a b : Matrix I I ProfiniteIntegers) :
    reduceMod4 n (a * b) = reduceMod4 n a * reduceMod4 n b :=
  Matrix.map_mul (f := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp ProfiniteIntegers.subtype)

variable {K : Ground2}

theorem apply_conj_eq_of_isCM (e : Algebraic2 →+* ℂ) {k : ComplexSubfield} (r : FixingAutomorphisms k →* absoluteGaloisGroup K) (c : FixingAutomorphisms k →* FixingAutomorphisms k) (hr : IsEmbeddingCompatible e r)
    (hc : IsComplexConjugation c) (s : FixingAutomorphisms k) (x : Algebraic2) (hx : IsCM2 x) : r (c s) x = r s x := by
  obtain ⟨y, hy⟩ := hx
  have h : e (r s y) = starRingEnd ℂ (e (r s x)) := hy (e.comp (r s : Algebraic2 →+* Algebraic2))
  apply e.injective
  calc e (r (c s) x) = (c s).1 (e x) := hr _ _
    _ = starRingEnd ℂ (s.1 (starRingEnd ℂ (e x))) := hc _ _
    _ = starRingEnd ℂ (e (r s y)) := by rw [← hy e, hr]
    _ = e (r s x) := by rw [h, Complex.conj_conj]

theorem mul_vec_eq_of_cm_fixed_torsion {A : AbelianVariety2 K} {g : ℕ} (Φ : LevelStructure3 A g) (e : Algebraic2 →+* ℂ) {k : ComplexSubfield} (r : FixingAutomorphisms k →* absoluteGaloisGroup K)
    (c : FixingAutomorphisms k →* FixingAutomorphisms k) (hr : IsEmbeddingCompatible e r) (hc : IsComplexConjugation c) (n : ℕ+) (p : SymplecticIndex g → ZMod n)
    (hP : ∀ s : absoluteGaloisGroup K, (∀ x, IsCM2 x → s x = x) → act2 s (Φ.t n (ofAdd p)) = Φ.t n (ofAdd p)) (s : FixingAutomorphisms k) :
    reduceMod4 n ((Φ.L.comap2 r).ρ (c s)) *ᵥ p = reduceMod4 n ((Φ.L.comap2 r).ρ s) *ᵥ p := by
  have hu : ∀ x, IsCM2 x → ((r s)⁻¹ * r (c s)) x = x := fun x hx => by
    rw [AlgEquiv.mul_apply, apply_conj_eq_of_isCM e r c hr hc s x hx, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
  have h1 : reduceMod4 n (Φ.L.ρ ((r s)⁻¹ * r (c s))) *ᵥ p = p := by
    have h := hP _ hu
    rw [Φ.law] at h
    exact ofAdd.injective ((Φ.tEmbedding n).1 h)
  show reduceMod4 n (Φ.L.ρ (r (c s))) *ᵥ p = reduceMod4 n (Φ.L.ρ (r s)) *ᵥ p
  conv_lhs => rw [← mul_inv_cancel_left (r s) (r (c s))]
  rw [map_mul, reduceMod_mul3, ← Matrix.mulVec_mulVec, h1]

def baseChangeSpec (K : Ground2) : Over.mk (specMap2 (algebraMap K Algebraic2)) ⟶ Over.mk (specMap2 (RingHom.id K)) :=
  Over.homMk (specMap2 (algebraMap K Algebraic2)) (by simp [specMap2])

theorem base_change_points_injective {A : AbelianVariety2 K} : Function.Injective fun P : A.RationalPoint2 (RingHom.id K) => baseChangeSpec K ≫ P := by
  intro P Q h
  haveI : Epi (specMap2 (algebraMap K Algebraic2)) := Flat.epi_of_flat_of_surjective _
  have h' : specMap2 (algebraMap K Algebraic2) ≫ P.left = specMap2 (algebraMap K Algebraic2) ≫ Q.left :=
    congrArg CommaMorphism.left h
  exact Over.OverMorphism.ext ((cancel_epi _).1 h')

theorem arithmetic_action_fixed_base_point {A : AbelianVariety2 K} (s : absoluteGaloisGroup K) (P : A.RationalPoint2 (RingHom.id K)) : act2 s (baseChangeSpec K ≫ P) = baseChangeSpec K ≫ P := by
  unfold act2
  rw [← Category.assoc]
  congr 1
  ext
  simp only [Over.comp_left, Over.homMk_left, baseChangeSpec, specMap2, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext s.commutes)

theorem finite_order_base_change {A : AbelianVariety2 K} (P : A.RationalPoint2 (RingHom.id K)) (h : IsOfFinOrder P) :
    IsOfFinOrder (baseChangeSpec K ≫ P) := by
  obtain ⟨n, hn, hPowEqOne⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, by rw [← MonObj.comp_pow, hPowEqOne, MonObj.comp_one]⟩

end TorsionPoints2.P.CMTorsionAction

open NumberFieldHeights4 CategoryTheory AlgebraicGeometry MonObj Matrix Multiplicative in
theorem TorsionPoints2.P.torsion_count_reduction_of_cm_action : TorsionPoints2.TorsionCountReduction := by
  unfold TorsionPoints2.TorsionCountReduction TorsionPoints2.ForAllAbelianVarietyPairs
  intro K _ A _ e g Φ k r c X Y hr hc hXY ht
  obtain ⟨m, hm⟩ : ∃ m : ℕ+, (m : ℕ) = X.factorial := ⟨⟨X.factorial, Nat.factorial_pos X⟩, rfl⟩
  obtain ⟨N, hNPos, hNX, hN⟩ := ht m
  have key : ∀ P : TorsionPoints2.GeometricPoint2 A, (∀ s : TorsionPoints2.absoluteGaloisGroup K, (∀ x, TorsionPoints2.IsCM2 x → s x = x) → TorsionPoints2.act2 s P = P) → ∀ n : ℕ+,
      P ^ (n : ℕ) = 1 → ∃ p, Φ.t n (ofAdd p) = P ∧
        ∀ s, TorsionPoints2.reduceMod4 n ((Φ.L.comap2 r).ρ (c s)) *ᵥ p = TorsionPoints2.reduceMod4 n ((Φ.L.comap2 r).ρ s) *ᵥ p := by
    intro P hfix n hn
    obtain ⟨p, hp⟩ := MonoidHom.mem_range.1 (((Φ.tEmbedding n).2 P).2 hn)
    have hp' : Φ.t n (ofAdd (toAdd p)) = P := by simpa using hp
    exact ⟨toAdd p, hp', TorsionPoints2.P.CMTorsionAction.mul_vec_eq_of_cm_fixed_torsion Φ e r c hr hc n _ (fun s hs => by rw [hp']; exact hfix s hs)⟩
  have hS : {P : TorsionPoints2.GeometricPoint2 A | IsOfFinOrder P ∧ ∀ s : TorsionPoints2.absoluteGaloisGroup K, (∀ x, TorsionPoints2.IsCM2 x → s x = x) → TorsionPoints2.act2 s P = P} ⊆
      (fun p => Φ.t m (ofAdd p)) ''
        ↑(Fintype.piFinset fun _ : Siegel2.SymplecticIndex g => Finset.univ.filter fun x : ZMod m => N • x = 0) := by
    rintro P ⟨hf, hfix⟩
    obtain ⟨n0, hn0Eq⟩ : ∃ n0 : ℕ+, (n0 : ℕ) = orderOf P := ⟨⟨orderOf P, hf.orderOf_pos⟩, rfl⟩
    obtain ⟨p0, hp0, hPowEq⟩ := key P hfix n0 (by rw [hn0Eq]; exact pow_orderOf_eq_one P)
    obtain ⟨orderExp, hOrderPos, hOrderLe, h0⟩ := ht n0
    have hP0 : P ^ orderExp = 1 := by rw [← hp0, ← map_pow, ← ofAdd_nsmul, h0 p0 hPowEq, ofAdd_zero, map_one]
    obtain ⟨j, hj⟩ := Nat.dvd_factorial hOrderPos hOrderLe
    obtain ⟨p, hp, hpSpec⟩ := key P hfix m (by rw [hm, hj, pow_mul, hP0, one_pow])
    refine ⟨p, Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩), hp⟩
    have := congrFun (hN p hpSpec) i
    simpa using this
  have hCardLe : ((Fintype.piFinset fun _ : Siegel2.SymplecticIndex g => Finset.univ.filter fun x : ZMod m => N • x = 0).card : ℕ∞) ≤ Y := by
    have : (Fintype.piFinset fun _ : Siegel2.SymplecticIndex g => Finset.univ.filter fun x : ZMod m => N • x = 0).card ≤
        N ^ Fintype.card (Siegel2.SymplecticIndex g) := by
      rw [Fintype.card_piFinset, ← Finset.card_univ]
      refine Finset.prod_le_pow_card _ _ _ fun _ _ => ?_
      convert IsAddCyclic.card_nsmul_eq_zero_le (α := ZMod m) hNPos using 2
    exact_mod_cast this.trans ((Nat.pow_le_pow_left hNX _).trans hXY)
  have h1 : {P : TorsionPoints2.GeometricPoint2 A | IsOfFinOrder P ∧ ∀ s : TorsionPoints2.absoluteGaloisGroup K, (∀ x, TorsionPoints2.IsCM2 x → s x = x) → TorsionPoints2.act2 s P = P}.encard
      ≤ Y :=
    (Set.encard_le_encard hS).trans ((Set.encard_image_le _ _).trans (by rw [Set.encard_coe_eq_coe_finsetCard]; exact hCardLe))
  refine ⟨h1, le_trans ?_ h1⟩
  have hinj : Set.InjOn (fun P : A.RationalPoint2 (RingHom.id K) => TorsionPoints2.P.CMTorsionAction.baseChangeSpec K ≫ P) {P | IsOfFinOrder P} :=
    fun _ _ _ _ h => TorsionPoints2.P.CMTorsionAction.base_change_points_injective h
  rw [← hinj.encard_image]
  refine Set.encard_le_encard ?_
  rintro _ ⟨P, hP, rfl⟩
  exact ⟨TorsionPoints2.P.CMTorsionAction.finite_order_base_change P hP, fun s _ => TorsionPoints2.P.CMTorsionAction.arithmetic_action_fixed_base_point s P⟩
