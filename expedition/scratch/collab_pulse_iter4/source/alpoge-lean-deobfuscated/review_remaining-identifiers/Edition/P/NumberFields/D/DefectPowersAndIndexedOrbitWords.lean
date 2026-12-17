/- Reading edition
Detects powers of the defect ideal by Witt evaluation. Adding these defects off coordinate zero
preserves geometric approximation of chain orbits, yielding the Teichmüller word congruence.
-/

import P.NumberFields.U.UniversalOddPrimeWordEstimates

open Filter
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels AuxiliaryTheory.PrimeCoordinates ArithmeticCore.NumberFields

namespace TeichmullerWordCongruence

section Witt
variable {A : Type} [CommRing A]

private def mulGroupRingEval (A : Type) [CommRing A] : MulGroupRing A →ₐ[ℤ] A :=
  MonoidAlgebra.lift ℤ A A (MonoidHom.id A)

private theorem augmentCol_monoElt (t : A) : mulGroupRingEval A (monoElt t) = t := by simp [mulGroupRingEval, monoElt]

private theorem add_hom_eq_of_monoElt {B : Type} [AddCommGroup B] (f g : MulGroupRing A →+ B)
    (h : ∀ t, f (monoElt t) = g (monoElt t))
    (χ : MulGroupRing A) : f χ = g χ := by
  induction χ using MonoidAlgebra.induction_on with
  | of t => exact h t
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul z _ hx => rw [map_zsmul, map_zsmul, hx]

private def monoEltQuotientHom (A : Type) [CommRing A] : A →+ MulGroupRing A ⧸ defectIdeal A :=
  AddMonoidHom.mk' (fun t => Ideal.Quotient.mk _ (monoElt t)) fun s t => by
    rw [← map_add, eq_comm, Ideal.Quotient.eq]
    exact additivityDefect_mem_defectIdeal s t

private theorem mem_defectIdeal_of_augment_eq_zero {χ : MulGroupRing A} (h : mulGroupRingEval A χ = 0) : χ ∈ defectIdeal A := by
  have key : Ideal.Quotient.mk (defectIdeal A) χ = monoEltQuotientHom A (mulGroupRingEval A χ) :=
    add_hom_eq_of_monoElt (Ideal.Quotient.mk (defectIdeal A) : MulGroupRing A →+ MulGroupRing A ⧸ defectIdeal A)
      ((monoEltQuotientHom A).comp (mulGroupRingEval A : MulGroupRing A →+ A)) (fun t => by
        change Ideal.Quotient.mk (defectIdeal A) (monoElt t) = monoEltQuotientHom A (mulGroupRingEval A (monoElt t))
        rw [augmentCol_monoElt]
        rfl) χ
  rw [← Ideal.Quotient.eq_zero_iff_mem, key, h, map_zero]

variable (p : ℕ) [Fact p.Prime] [CharP A p] [PerfectRing A p]

omit [Fact p.Prime] [PerfectRing A p] in
private theorem prime_mem_defect_ideal : (p : MulGroupRing A) ∈ defectIdeal A :=
  mem_defectIdeal_of_augment_eq_zero (by rw [map_natCast, CharP.cast_eq_zero])

private theorem defect_ideal_le_mul_self_sup_span_prime : defectIdeal A ≤ defectIdeal A * defectIdeal A ⊔
    Ideal.span {(p : MulGroupRing A)} := by
  have hp : p.Prime := Fact.out
  refine Ideal.span_le.2 ?_
  rintro _ ⟨s, t, rfl⟩
  obtain ⟨a, rfl⟩ := surjective_frobenius A p s
  obtain ⟨b, rfl⟩ := surjective_frobenius A p t
  obtain ⟨u, hu⟩ := exists_add_pow_prime_eq hp (monoElt a) (monoElt b)
  obtain ⟨v, hWitness⟩ := exists_add_pow_prime_eq hp (additivityDefect a b) (monoElt (a + b))
  have hsum : additivityDefect a b + monoElt (a + b) = monoElt a + monoElt b := by rw [additivityDefect, sub_add_cancel]
  have key : additivityDefect (frobenius A p a) (frobenius A p b) =
      additivityDefect a b ^ p + p * (additivityDefect a b * monoElt (a + b) * v - monoElt a * monoElt b * u) := by
    rw [additivityDefect, ← map_add]
    simp only [frobenius_def, monoElt_pow]
    rw [hsum] at hWitness
    linear_combination hWitness - hu
  rw [key]
  refine Submodule.add_mem_sup ?_ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  rw [← sq]
  exact Ideal.pow_le_pow_right hp.two_le (Ideal.pow_mem_pow (additivityDefect_mem_defectIdeal a b) p)

private theorem defect_ideal_le_pow_sup_span_prime (n : ℕ) : defectIdeal A ≤ defectIdeal A ^ n ⊔ Ideal.span {(p : MulGroupRing A)} := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (defect_ideal_le_mul_self_sup_span_prime p).trans (sup_le ((Ideal.mul_mono_left ih).trans ?_) le_sup_right)
    rw [Ideal.sup_mul, pow_succ]
    exact sup_le_sup_left Ideal.mul_le_left _

omit [CharP A p] [PerfectRing A p] in
private theorem coeff_zero_eq_mul_group_ring_eval (χ : MulGroupRing A) : (teichmullerAlgHom p A χ).coeff 0 = mulGroupRingEval A χ :=
  add_hom_eq_of_monoElt ((WittVector.constantCoeff : WittVector p A →+* A).toAddMonoidHom.comp
    (teichmullerAlgHom p A : MulGroupRing A →+ WittVector p A)) (mulGroupRingEval A : MulGroupRing A →+ A) (fun t => by
      change (teichmullerAlgHom p A (monoElt t)).coeff 0 = mulGroupRingEval A (monoElt t)
      rw [witt_monoElt, augmentCol_monoElt, WittVector.teichmuller_coeff_zero]) χ

private theorem prime_pow_dvd_of_mem_defect_ideal_pow {n : ℕ} {χ : MulGroupRing A} (h : χ ∈ defectIdeal A ^ n) :
    (p : WittVector p A) ^ n ∣ teichmullerAlgHom p A χ := by
  have h₁ : (defectIdeal A).map (teichmullerAlgHom p A) ≤ Ideal.span {(p : WittVector p A)} := by
    rw [Ideal.map_le_iff_le_comap]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨s, t, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, WittVector.mem_span_p_iff_coeff_zero_eq_zero,
        coeff_zero_eq_mul_group_ring_eval]
    simp [additivityDefect, augmentCol_monoElt]
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
  refine Ideal.pow_right_mono h₁ n ?_
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ h

theorem mem_defect_ideal_pow_of_prime_pow_dvd {n : ℕ} {χ : MulGroupRing A} (h : (p : WittVector p A) ^ n ∣ teichmullerAlgHom p A χ) :
    χ ∈ defectIdeal A ^ n := by
  induction n generalizing χ with
  | zero => simp
  | succ n ih =>
    have hχ : χ ∈ defectIdeal A := by
      refine mem_defectIdeal_of_augment_eq_zero ?_
      rw [← coeff_zero_eq_mul_group_ring_eval p, ← WittVector.mem_span_p_iff_coeff_zero_eq_zero,
          Ideal.mem_span_singleton]
      exact (dvd_pow_self _ n.succ_ne_zero).trans h
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (defect_ideal_le_pow_sup_span_prime p (n + 1) hχ)
    obtain ⟨ψ, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    rw [map_add, dvd_add_right (prime_pow_dvd_of_mem_defect_ideal_pow p ha), map_mul, map_natCast] at h
    obtain ⟨w, hw⟩ := h
    have hψ : teichmullerAlgHom p A ψ = (p : WittVector p A) ^ n * w := by
      refine sub_eq_zero.1 (WittVector.eq_zero_of_p_mul_eq_zero _ ?_)
      linear_combination hw
    refine add_mem ha ?_
    rw [pow_succ]
    exact Ideal.mul_mem_mul (ih ⟨w, hψ⟩) (prime_mem_defect_ideal p)

end Witt

section Swap
variable {p m : ℕ}

def swapGenerator (a b : ℕ) : LinearGroup p m :=
  ⟨Finsupp.domLCongr (Equiv.swap a b), (eventually_gt_atTop (max a b)).mono fun l hl => by
    rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single,
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]⟩

theorem swapGenerator_apply (a b : ℕ) (v : LevelVector p m) (l : ℕ) : (swapGenerator a b : LinearGroup p m).1 v l =
    v (Equiv.swap a b l) := by
  change Finsupp.equivMapDomain _ v l = _
  rw [Finsupp.equivMapDomain_apply, Equiv.symm_swap]

theorem swapGenerator_basisVector (a b l : ℕ) : (swapGenerator a b : LinearGroup p m).1 (basisVector l) =
    basisVector (Equiv.swap a b l) := by
  change Finsupp.equivMapDomain _ _ = _
  rw [Finsupp.equivMapDomain_single]

variable {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
include ha hb

theorem swap_eq_zero_iff (l : ℕ) : Equiv.swap a b l = 0 ↔ l = 0 := by
  constructor
  · intro h
    by_contra hl
    rcases eq_or_ne l a with rfl | h₁
    · rw [Equiv.swap_apply_left] at h; exact hb h
    rcases eq_or_ne l b with rfl | h₂
    · rw [Equiv.swap_apply_right] at h; exact ha h
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂] at h; exact hl h
  · rintro rfl
    exact Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm

theorem swapGenerator_apply_zero (v : LevelVector p m) : (swapGenerator a b : LinearGroup p m).1 v 0 = v 0 := by
  rw [swapGenerator_apply, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]

theorem swapGenerator_basisVector_zero : (swapGenerator a b : LinearGroup p m).1 (basisVector 0) = basisVector 0 := by
  rw [swapGenerator_basisVector, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]

theorem swapGenerator_mul_transvection (u : LevelVector p m) :
    swapGenerator a b * transvectionElem 0 u = transvectionElem 0 ((swapGenerator a b : LinearGroup p m).1 u) * swapGenerator a b := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  rw [Subgroup.coe_mul, Subgroup.coe_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply]
  have e : (swapGenerator a b : LinearGroup p m).1 (u.erase 0) = ((swapGenerator a b : LinearGroup p m).1 u).erase 0 := by
    ext l
    rw [swapGenerator_apply, Finsupp.erase_apply, Finsupp.erase_apply, swapGenerator_apply]
    by_cases hl : l = 0
    · rw [ite_eq_left hl, ite_eq_left ((swap_eq_zero_iff ha hb l).2 hl)]
    · rw [ite_eq_right hl, ite_eq_right (mt (swap_eq_zero_iff ha hb l).1 hl)]
  rw [transvectionElem_apply, transvectionElem_apply, map_add, map_smul, e, swapGenerator_apply_zero ha hb]

theorem swapGenerator_maps_zero_levels : mapsLevels (swapGenerator a b : LinearGroup p m) (Finsupp.single 0 1)
    (Finsupp.single 0 1) := fun c => by
  have e : (swapGenerator a b : LinearGroup p m).1.toLinearMap =
      Finsupp.lmapDomain (ZMod (p ^ (m + 1))) (ZMod (p ^ (m + 1))) (Equiv.swap a b) := by
    refine Finsupp.lhom_ext fun l r => ?_
    change Finsupp.equivMapDomain _ _ = _
    rw [Finsupp.equivMapDomain_single, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rw [modularAction, levelSet, e, Finsupp.lmapDomain_supported]
  congr 1
  ext l
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [← hk]
    by_cases h : k = 0
    · rw [h, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]
    · rw [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne (mt (swap_eq_zero_iff ha hb k).1 h)]
  · intro hl
    refine ⟨Equiv.swap a b l, ?_, Equiv.swap_apply_self _ _ _⟩
    rw [← hl]
    by_cases h : l = 0
    · rw [h, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]
    · rw [Finsupp.single_eq_of_ne (mt (swap_eq_zero_iff ha hb l).1 h), Finsupp.single_eq_of_ne h]
end Swap

section PairingTheory
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : EquivariantGaussianEmbedding m Ω κ) {ι : Type}
  {a b : ℕ}
  (ha : a ≠ 0) (hb : b ≠ 0)
include ha hb

theorem swap_action_mul_torusConjugate (u : LevelVector p m) (D : ℕ) (t : PrimeFieldClosure p) :
    X.a (swapGenerator a b) * X.torusConjugate 0 u D t =
        X.torusConjugate 0 ((swapGenerator a b : LinearGroup p m).1 u) D t * X.a (swapGenerator a b) := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · rw [EquivariantGaussianEmbedding.torusConjugate_zero, EquivariantGaussianEmbedding.torusConjugate_zero, mul_one, one_mul]
  · have c := IteratedTorusShears.commute_tor_of_preserves_grading X (swapGenerator_maps_zero_levels (p := p) (m := m) ha hb) D t
    have hS : X.a (swapGenerator a b) * X.a (transvectionElem 0 u) =
        X.a (transvectionElem 0 ((swapGenerator a b : LinearGroup p m).1 u)) * X.a (swapGenerator a b) := by
      rw [← map_mul, ← map_mul, swapGenerator_mul_transvection ha hb]
    rw [EquivariantGaussianEmbedding.torusConjugate, EquivariantGaussianEmbedding.torusConjugate, dite_eq_right t.ne_zero, dite_eq_right t.ne_zero, Units.mk0_val,
        map_inv]
    set A := X.a (swapGenerator a b)
    set T := unitAction2 ((X.coordGrading 0).tor p D t)
    have hATComm : A * T = T * A := c.eq
    have hATInvComm : A * T⁻¹ = T⁻¹ * A := c.inv_right.eq
    calc A * (T⁻¹ * X.a (transvectionElem 0 u) * T) = (A * T⁻¹) * X.a (transvectionElem 0 u) * T := by simp only [mul_assoc]
      _ = T⁻¹ * (A * X.a (transvectionElem 0 u)) * T := by rw [hATInvComm]; simp only [mul_assoc]
      _ = T⁻¹ * X.a (transvectionElem 0 ((swapGenerator a b : LinearGroup p m).1 u)) * (A * T) := by
        rw [hS]; simp only [mul_assoc]
      _ = T⁻¹ * X.a (transvectionElem 0 ((swapGenerator a b : LinearGroup p m).1 u)) * T * A := by
        rw [hATComm]; simp only [mul_assoc]

theorem swap_action_mul_levelProduct (D : ℕ) (w : List (LevelVector p m × PrimeFieldClosure p)) :
    X.a (swapGenerator a b) * X.levelProduct D w =
      X.levelProduct D (w.map fun l => ((swapGenerator a b : LinearGroup p m).1 l.1, l.2)) * X.a (swapGenerator a b) := by
  induction w with
  | nil => simp [EquivariantGaussianEmbedding.levelProduct]
  | cons l w ih =>
    simp only [EquivariantGaussianEmbedding.levelProduct, List.map_cons, List.prod_cons] at ih ⊢
    rw [← mul_assoc, swap_action_mul_torusConjugate X ha hb, mul_assoc, ih, mul_assoc]

theorem swap_action_fixes_zero_line : X.a (swapGenerator a b) • X.ζ (spanSingleton (basisVector 0)) = X.ζ (spanSingleton (basisVector 0)) := by
  rw [X.action_smul_zeta _ (admissible_line _), modularAction_span_singleton, swapGenerator_basisVector_zero ha hb]

theorem swap_action_orbitPoint (w : IndexedLevelList p m ι) (D : ℕ) (i : ι) :
    X.a (swapGenerator a b) • X.orbitPoint w D i = X.orbitPoint
        (w.map fun l => ((swapGenerator a b : LinearGroup p m).1 l.1, l.2)) D i := by
  rw [EquivariantGaussianEmbedding.orbitPoint, EquivariantGaussianEmbedding.orbitPoint, EquivariantGaussianEmbedding.levelOrbitPoint, EquivariantGaussianEmbedding.levelOrbitPoint, ← mul_smul,
      swap_action_mul_levelProduct X ha hb, mul_smul,
      swap_action_fixes_zero_line X ha hb]
  simp [IndexedLevelList.at, List.map_map, Function.comp_def]

omit ha hb in
theorem toFinsupp_map_swapGenerator (w : IndexedLevelList p m ι) :
    toFinsupp2 (w.map fun l => ((swapGenerator a b : LinearGroup p m).1 l.1, l.2)) =
      Finsupp.mapRange.addMonoidHom (swapGenerator a b : LinearGroup p m).1.toLinearMap.toAddMonoidHom
          (toFinsupp2 w) := by
  induction w with
  | nil => simp [toFinsupp2]
  | cons l w ih =>
    rw [List.map_cons, toFinsupp_cons, toFinsupp_cons, ih, map_add, Finsupp.mapRange.addMonoidHom_apply,
      Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single]
    rfl

theorem packed_projectiveNumerator_swap (x : CoeffChains p m ι) :
    UniformGeometricApprox p (fun D i => X.a (swapGenerator a b) • X.chainOrbitPoint x D i)
      (X.chainOrbitPoint (Finsupp.mapRange.addMonoidHom
          (swapGenerator a b : LinearGroup p m).1.toLinearMap.toAddMonoidHom x)) :=
  (UniformGeometricApprox.of_eq2 fun D i => by rw [EquivariantGaussianEmbedding.chainOrbitPoint, swap_action_orbitPoint X ha hb]).trans
    ((X.stable_chainOrbitPoint _).trans (UniformGeometricApprox.of_eq2 fun D i => by rw [toFinsupp_map_swapGenerator,
        toFinsupp_toList]))
end PairingTheory

theorem packed_defect_basis_zero {p m : ℕ} [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : EquivariantGaussianEmbedding m Ω κ)
    {ι : Type} {a : ℕ}
    (ha : a ≠ 0) {δ : MulGroupRing (ι → PrimeFieldClosure p)} (hδ : δ ∈ defectIdeal (ι → PrimeFieldClosure p) ^ (m + 1)) :
    UniformGeometricApprox p (X.chainOrbitPoint (scaleChain δ (basisVector a))) (X.chainOrbitPoint (0 : CoeffChains p m ι)) := by
  have hm : Finsupp.mapRange.addMonoidHom (swapGenerator 1 a : LinearGroup p m).1.toLinearMap.toAddMonoidHom
      (scaleChain δ (basisVector 1)) =
      scaleChain δ (basisVector a) := by
    ext1 t
    rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply, scaleChain_apply, scaleChain_apply]
    change (swapGenerator 1 a : LinearGroup p m).1 (δ.coeff t • basisVector 1) = _
    rw [map_zsmul, swapGenerator_basisVector, Equiv.swap_apply_left]
  have h₁ := (X.approx_chainOrbitPoint_of_sub_mem_pow (χ := δ) (χ' := 0) (by rwa [sub_zero])).smul fun _ _ =>
      X.a (swapGenerator 1 a)
  rw [scaleChain_zero] at h₁
  have h₂ := packed_projectiveNumerator_swap X one_ne_zero ha (scaleChain δ (basisVector 1))
  rw [hm] at h₂
  refine h₂.symm.trans (h₁.trans (UniformGeometricApprox.of_eq2 fun D i => ?_))
  rw [EquivariantGaussianEmbedding.chainOrbitPoint_zero, swap_action_fixes_zero_line X one_ne_zero ha]

section CMFieldProperties2
variable {p m : ℕ} [Fact p.Prime]

def inverseFrobeniusSequence (p : ℕ) [Fact p.Prime] : PrimeFieldClosure p →+* (ℕ → PrimeFieldClosure p) :=
  RingHom.pi fun i => ((iterateFrobeniusEquiv (PrimeFieldClosure p) p i).symm : PrimeFieldClosure p ≃+* PrimeFieldClosure p).toRingHom

def indexedFrobeniusLevelList (u : List (LevelVector p m × PrimeFieldClosure p)) : IndexedLevelList p m ℕ :=
    u.map fun l => (l.1, inverseFrobeniusSequence p l.2)

theorem tensorPow_eq_indexed_orbitPoint {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : EquivariantGaussianEmbedding m Ω κ) (D : ℕ)
    (u : List (LevelVector p m × PrimeFieldClosure p)) :
    X.levelOrbitPoint D (inverseFrobeniusWord D u) = X.orbitPoint (indexedFrobeniusLevelList u) D D := by
  simp only [EquivariantGaussianEmbedding.orbitPoint, IndexedLevelList.at, indexedFrobeniusLevelList, inverseFrobeniusWord,
      List.map_map, Function.comp_def]
  rfl

def wordCoordinateCoeff (a : ℕ) (u : List (LevelVector p m × PrimeFieldClosure p)) : MulGroupRing (ℕ → PrimeFieldClosure p) :=
  (u.map fun l => (((l.1 a).val : ℕ) : ℤ) • monoElt (inverseFrobeniusSequence p l.2)).sum

theorem sum_coord_smul_basisVector (S : Finset ℕ) (w : LevelVector p m) (hS : ∀ a, w a ≠ 0 → a ∈ S) :
    ∑ a ∈ S, (((w a).val : ℕ) : ℤ) • (basisVector a : LevelVector p m) = w := by
  ext k
  rw [Finsupp.finsetSum_apply]
  by_cases hk : k ∈ S
  · rw [Finset.sum_eq_single k (fun a _ hak => by
        rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (Ne.symm hak),
      smul_zero]) (fun h => absurd hk h), Finsupp.smul_apply, Finsupp.single_eq_same]
    simp
  · rw [Finset.sum_eq_zero fun a ha => by
      rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (fun e => hk (by rw [e]; exact ha)),
          smul_zero]]
    by_contra h
    exact hk (hS k (Ne.symm h))

theorem indexed_toFinsupp_eq_basis_sum (S : Finset ℕ) (u : List (LevelVector p m × PrimeFieldClosure p))
    (hS : ∀ l ∈ u, ∀ a, l.1 a ≠ 0 → a ∈ S) :
    toFinsupp2 (indexedFrobeniusLevelList u) = ∑ a ∈ S, scaleChain (wordCoordinateCoeff a u) (basisVector a) := by
  induction u with
  | nil => simp [indexedFrobeniusLevelList, toFinsupp2, wordCoordinateCoeff, scaleChain_zero]
  | cons l u ih =>
    have e : indexedFrobeniusLevelList (l :: u) = (l.1, inverseFrobeniusSequence p l.2) :: indexedFrobeniusLevelList u := rfl
    rw [e, toFinsupp_cons, ih fun l' hl' => hS l' (List.mem_cons_of_mem _ hl')]
    simp only [wordCoordinateCoeff, List.map_cons, List.sum_cons, scaleChain_add, Finset.sum_add_distrib, scaleChain_single]
    rw [← Finsupp.single_finsetSum, sum_coord_smul_basisVector S l.1 (hS l List.mem_cons_self)]

theorem witt_eval_wordCoordinateCoeff (a : ℕ) (u : List (LevelVector p m × PrimeFieldClosure p)) :
    teichmullerAlgHom p (ℕ → PrimeFieldClosure p) (wordCoordinateCoeff a u) =
        WittVector.map (inverseFrobeniusSequence p) (teichmullerWordSum u a) := by
  induction u with
  | nil => simp [wordCoordinateCoeff, teichmullerWordSum]
  | cons l u ih =>
    have e : teichmullerWordSum (l :: u) = WittVector.teichmuller p l.2 • liftLevelVector l.1 + teichmullerWordSum u := by
      simp [teichmullerWordSum]
    simp only [wordCoordinateCoeff, List.map_cons, List.sum_cons, map_add] at ih ⊢
    rw [ih, e, Finsupp.add_apply, map_add, map_zsmul, witt_monoElt, Finsupp.smul_apply, liftLevelVector,
        Finsupp.mapRange_apply,
      smul_eq_mul, map_mul, WittVector.map_teichmuller, map_natCast, zsmul_eq_mul, Int.cast_natCast,
          mul_comm]
end CMFieldProperties2

private theorem perfectRing_residue_sequences (p : ℕ) [Fact p.Prime] : PerfectRing (ℕ → PrimeFieldClosure p) p :=
  ⟨(PerfectRing.bijective_frobenius (R := PrimeFieldClosure p) (p := p)).comp_left⟩

theorem word_coeff_sub_mem_defect_pow {p m : ℕ} [Fact p.Prime] {u u' : List (LevelVector p m × PrimeFieldClosure p)}
    (h : (teichmullerWordSum u).CompatibleOrder (m + 1) (teichmullerWordSum u')) (a : ℕ) :
    wordCoordinateCoeff a u - wordCoordinateCoeff a u' ∈ defectIdeal (ℕ → PrimeFieldClosure p) ^ (m + 1) := by
  have := perfectRing_residue_sequences p
  refine mem_defect_ideal_pow_of_prime_pow_dvd p ?_
  obtain ⟨c, hc⟩ := h a
  refine ⟨WittVector.map (inverseFrobeniusSequence p) c, ?_⟩
  rw [map_sub, witt_eval_wordCoordinateCoeff, witt_eval_wordCoordinateCoeff, ← map_sub, hc, map_mul, map_pow, map_natCast]

section Sampling
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : EquivariantGaussianEmbedding m Ω κ) {ι : Type}

theorem packed_add_defect_basis (z : CoeffChains p m ι) {a : ℕ} (ha : a ≠ 0) {δ : MulGroupRing (ι → PrimeFieldClosure p)}
    (hδ : δ ∈ defectIdeal (ι → PrimeFieldClosure p) ^ (m + 1)) : UniformGeometricApprox p (X.chainOrbitPoint (z +
        scaleChain δ (basisVector a))) (X.chainOrbitPoint z) :=
  (X.stable_chainAction_add z _).symm.trans (((packed_defect_basis_zero X ha hδ).smul fun D i => X.chainAction z D i).trans
    ((X.stable_chainAction_add z 0).trans (UniformGeometricApprox.of_eq2 fun D i => by rw [add_zero])))

theorem packed_add_sum_defect_basis (z : CoeffChains p m ι) (S : Finset ℕ) (δ : ℕ → MulGroupRing (ι → PrimeFieldClosure p))
    (h : ∀ a ∈ S, a ≠ 0 ∧ δ a ∈ defectIdeal (ι → PrimeFieldClosure p) ^ (m + 1)) :
    UniformGeometricApprox p (X.chainOrbitPoint (z + ∑ a ∈ S, scaleChain (δ a) (basisVector a))) (X.chainOrbitPoint z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using UniformGeometricApprox.refl2 _
  | insert b S hb ih =>
    rw [Finset.sum_insert hb, add_comm (scaleChain _ _), ← add_assoc]
    obtain ⟨h₀, h₁⟩ := h b (Finset.mem_insert_self _ _)
    exact (packed_add_defect_basis X _ h₀ h₁).trans (ih fun a ha => h a (Finset.mem_insert_of_mem ha))
end Sampling

end TeichmullerWordCongruence

open TeichmullerWordCongruence in
theorem packed_of_teichmuller_word_congr : TeichmullerWordCongruence := by
  classical
  intro p _ m Ω κ X _ u u' hu hu' hc
  set S := ((u ++ u').toFinset.biUnion fun l => l.1.support).erase 0
  have hS : ∀ v : List (LevelVector p m × PrimeFieldClosure p), (∀ l ∈ v, l.1 0 = 0) → (∀ l ∈ v, l ∈ u ++ u') →
      ∀ l ∈ v, ∀ a, l.1 a ≠ 0 → a ∈ S := fun v h0 hWitness l hl a ha =>
    Finset.mem_erase.2 ⟨fun e => ha (e ▸ h0 l hl),
      Finset.mem_biUnion.2 ⟨l, List.mem_toFinset.2 (hWitness l hl), Finsupp.mem_support_iff.2 ha⟩⟩
  have e : toFinsupp2 (indexedFrobeniusLevelList u) = toFinsupp2 (indexedFrobeniusLevelList u') + ∑ a ∈ S,
      scaleChain (wordCoordinateCoeff a u - wordCoordinateCoeff a u') (basisVector a) := by
    rw [indexed_toFinsupp_eq_basis_sum S u (hS u hu fun l hl => List.mem_append_left _ hl),
      indexed_toFinsupp_eq_basis_sum S u' (hS u' hu' fun l hl => List.mem_append_right _ hl),
          ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sub_eq_add_neg, scaleChain_add, scaleChain_neg]
    abel
  have hSupportResult := packed_add_sum_defect_basis X (toFinsupp2 (indexedFrobeniusLevelList u')) S _ fun a ha =>
    ⟨Finset.ne_of_mem_erase ha, word_coeff_sub_mem_defect_pow hc a⟩
  rw [← e] at hSupportResult
  obtain ⟨c, hc⟩ := ((X.stable_chainOrbitPoint _).trans hSupportResult).trans (X.stable_chainOrbitPoint _).symm
  exact ⟨c, hc.mono fun D hD => by rw [tensorPow_eq_indexed_orbitPoint, tensorPow_eq_indexed_orbitPoint]; exact hD D⟩

end ArithmeticCore.NumberFields.AuxiliaryEstimates
