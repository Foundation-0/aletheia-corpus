/- Reading edition
Establishes finiteness, specialization monotonicity, basis extraction and additivity
inequalities for transcendence degrees of finite families, and assembles them into the
substitution and monomial transcendence degree package.
-/

import Mathlib
import P.AdditionalResults.U.UnitEquationBoundsAndPrimeDefect
import P.AdditionalResults.T.TorusRelationRankReductionChain
import P.AdditionalResults.A.AlgebraicMatroidTranscendenceDegree

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TorusUnlikelyIntersections.TranscendenceDegreeComparison

open ModularFiniteness.S.AlgebraicMatroidTrdeg AlgebraicIndependent

noncomputable section

theorem trDeg_ne_top {C F ι : Type} [Field C] [Field F] [Algebra C F] [Finite ι] (x : ι → F) :
    ModularFiniteness.growthRate C (Set.range x) ≠ ⊤ :=
  ne_top_of_le_ne_top (Set.finite_range x).encard_lt_top.ne
    ((AlgebraicIndependent.matroid C F).eRk_le_encard _)

theorem trDeg_toNat_cast {C F ι : Type} [Field C] [Field F] [Algebra C F] [Finite ι] (x : ι → F) :
    ((TorusUnlikelyIntersections.rangeTrDeg C x : ℕ) : ℕ∞) = ModularFiniteness.growthRate C (Set.range x) :=
  ENat.coe_toNat (trDeg_ne_top x)

theorem trDeg_le_of_vanishing {C E E' ι : Type} [Field C] [Field E] [Field E'] [Algebra C E] [Algebra C E']
    [Finite ι] (x : ι → E) (y : ι → E')
    (h : ∀ G : MvPolynomial ι C, MvPolynomial.aeval x G = 0 → MvPolynomial.aeval y G = 0) :
    TorusUnlikelyIntersections.rangeTrDeg C y ≤ TorusUnlikelyIntersections.rangeTrDeg C x := by
  have key : ModularFiniteness.growthRate C (Set.range y) ≤ ModularFiniteness.growthRate C (Set.range x) := by
    show (AlgebraicIndependent.matroid C E').eRk (Set.range y) ≤
      (AlgebraicIndependent.matroid C E).eRk (Set.range x)
    rw [← Set.image_univ, ← Set.image_univ, ← Matroid.eRk_comap, ← Matroid.eRk_comap]
    obtain ⟨I, hI⟩ := ((AlgebraicIndependent.matroid C E').comap y).exists_isBasis' Set.univ
    rw [← hI.encard_eq_eRk]
    have hy := (comap_matroid_indep_iff (C := C) y I).1 hI.indep
    rw [algebraicIndependent_subtype_iff] at hy
    have hind : ((AlgebraicIndependent.matroid C E).comap x).Indep I := by
      rw [comap_matroid_indep_iff, algebraicIndependent_subtype_iff]
      exact fun p hp => hy p (h _ hp)
    exact hind.encard_le_eRk_of_subset (Set.subset_univ I)
  have h2 : ((TorusUnlikelyIntersections.rangeTrDeg C y : ℕ) : ℕ∞) ≤ ((TorusUnlikelyIntersections.rangeTrDeg C x : ℕ) : ℕ∞) := by
    rw [trDeg_toNat_cast, trDeg_toNat_cast]; exact key
  exact_mod_cast h2

theorem exists_trBasis_subset : ∀ (C E ι : Type) [Field C] [Field E] [Algebra C E] [Fintype ι] (x : ι → E),
    ∃ I : Finset ι, I.card = TorusUnlikelyIntersections.rangeTrDeg C x ∧ AlgebraicIndependent C (fun i : I => x i) ∧
      ∀ i, IsAlgebraic (IntermediateField.adjoin C (Set.range fun i : I => x i)) (x i) := by
  intro C E ι _ _ _ _ x
  classical
  obtain ⟨I, hI⟩ := ((AlgebraicIndependent.matroid C E).comap x).exists_isBasis' Set.univ
  have hfin : I.Finite := Set.toFinite I
  rw [← hfin.coe_toFinset] at hI
  refine ⟨hfin.toFinset, ?_, ?_, ?_⟩
  · have h1 := hI.encard_eq_eRk
    rw [Matroid.eRk_comap, Set.image_univ, Set.encard_coe_eq_coe_finsetCard] at h1
    have h2 : ((hfin.toFinset.card : ℕ) : ℕ∞) = ((TorusUnlikelyIntersections.rangeTrDeg C x : ℕ) : ℕ∞) := by
      rw [trDeg_toNat_cast]; exact h1
    exact_mod_cast h2
  · exact (comap_matroid_indep_iff (C := C) x _).1 hI.indep
  · intro i
    have hi : i ∈ ((AlgebraicIndependent.matroid C E).comap x).closure (hfin.toFinset : Set ι) := by
      rw [hI.closure_eq_closure]
      exact ((AlgebraicIndependent.matroid C E).comap x).subset_closure Set.univ (by simp)
        (Set.mem_univ i)
    rw [Matroid.comap_closure_eq, Set.mem_preimage, ModularFiniteness.S.AlgebraicMatroidTrdeg.mem_closure_iff_isAlgebraic2] at hi
    have hr : (Set.range fun i : hfin.toFinset => x i) = x '' (hfin.toFinset : Set ι) := by
      ext z; simp
    rw [hr]; exact hi

theorem monomial_mem_adjoin {K E ι κ : Type} [Field K] [Field E] [Algebra K E] [Fintype ι]
    (y : ι → E) (b : κ → ι → ℤ) (l : κ) :
    TorusUnlikelyIntersections.scale2 b y l ∈ IntermediateField.adjoin K (Set.range y) := by
  unfold TorusUnlikelyIntersections.scale2 TorusUnlikelyIntersections.minorDet3
  exact prod_mem fun i _ => zpow_mem (IntermediateField.subset_adjoin K (Set.range y) (Set.mem_range_self i)) _

theorem trDeg_sum_le : ∀ (C E ι κ π : Type) [Field C] [Field E] [CharZero C] [CharZero E] [Algebra C E]
    [Fintype ι] [Fintype κ] [Fintype π] (p : π → E) (y : ι → E) (b : κ → ι → ℤ),
    (∀ l, TorusUnlikelyIntersections.scale2 b y l ∈ IntermediateField.adjoin C (Set.range p)) →
      TorusUnlikelyIntersections.rangeTrDeg C (Sum.elim p y) + TorusUnlikelyIntersections.rangeTrDeg ℚ (TorusUnlikelyIntersections.scale2 b y) ≤ TorusUnlikelyIntersections.rangeTrDeg C p + TorusUnlikelyIntersections.rangeTrDeg ℚ y := by
  intro C E ι κ π _ _ _ _ _ _ _ _ p y b hb
  obtain ⟨K1, hK1⟩ : ∃ K : IntermediateField ℚ E,
      K = IntermediateField.adjoin ℚ (Set.range (TorusUnlikelyIntersections.scale2 b y)) := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ K : IntermediateField C E, K = IntermediateField.adjoin C (Set.range p) :=
    ⟨_, rfl⟩
  have hsub : ∀ a : E, a ∈ K1 → a ∈ K2 := by
    intro a ha
    rw [hK1] at ha
    rw [hK2]
    have hle : (IntermediateField.adjoin ℚ (Set.range (TorusUnlikelyIntersections.scale2 b y)) : Set E) ⊆
        (IntermediateField.adjoin C (Set.range p) : Set E) := by
      rw [IntermediateField.adjoin_subset_adjoin_iff]
      refine ⟨?_, ?_⟩
      · rintro _ ⟨q, rfl⟩
        rw [eq_ratCast]
        exact SubfieldClass.ratCast_mem (IntermediateField.adjoin C (Set.range p)) q
      · rintro _ ⟨l, rfl⟩
        exact hb l
    exact hle ha
  let _i1 : Algebra K1 K2 := RingHom.toAlgebra
    { toFun := fun a => ⟨a.1, hsub a.1 a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have _i2 : IsScalarTower K1 K2 E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hc1 := trdeg_tower_formula_holds C E (Set.range y) (Set.range p)
  rw [← hK2] at hc1
  have hRangeSpec := trdeg_tower_formula_holds ℚ E (Set.range y) (Set.range (TorusUnlikelyIntersections.scale2 b y))
  rw [← hK1] at hRangeSpec
  have hb2 := trdeg_union_algebraic_holds ℚ E (Set.range (TorusUnlikelyIntersections.scale2 b y)) (Set.range y) (by
    rintro _ ⟨l, rfl⟩
    have hm := monomial_mem_adjoin (K := ℚ) y b l
    exact (isAlgebraic_algebraMap (⟨_, hm⟩ : IntermediateField.adjoin ℚ (Set.range y))))
  have hd := trdeg_base_extension_le_holds K1 K2 E (Set.range y)
  have hfin : ((TorusUnlikelyIntersections.rangeTrDeg C (Sum.elim p y) : ℕ) : ℕ∞) + ((TorusUnlikelyIntersections.rangeTrDeg ℚ (TorusUnlikelyIntersections.scale2 b y) : ℕ) : ℕ∞) ≤
      ((TorusUnlikelyIntersections.rangeTrDeg C p : ℕ) : ℕ∞) + ((TorusUnlikelyIntersections.rangeTrDeg ℚ y : ℕ) : ℕ∞) := by
    rw [trDeg_toNat_cast, trDeg_toNat_cast, trDeg_toNat_cast, trDeg_toNat_cast, Set.Sum.elim_range, Set.union_comm, hc1, ← hb2,
      Set.union_comm, hRangeSpec]
    calc ModularFiniteness.growthRate C (Set.range p) + ModularFiniteness.growthRate K2 (Set.range y) + ModularFiniteness.growthRate ℚ (Set.range (TorusUnlikelyIntersections.scale2 b y))
        ≤ ModularFiniteness.growthRate C (Set.range p) + ModularFiniteness.growthRate K1 (Set.range y) + ModularFiniteness.growthRate ℚ (Set.range (TorusUnlikelyIntersections.scale2 b y)) := by
          gcongr
      _ = ModularFiniteness.growthRate C (Set.range p) + (ModularFiniteness.growthRate ℚ (Set.range (TorusUnlikelyIntersections.scale2 b y)) + ModularFiniteness.growthRate K1 (Set.range y)) := by
          ring
  exact_mod_cast hfin

theorem exists_nat_mul_eq_intPoly {ι : Type} (G : MvPolynomial ι ℚ) : ∃ N : ℕ, 0 < N ∧
    ∃ G' : MvPolynomial ι ℤ, MvPolynomial.map (Int.castRingHom ℚ) G' = MvPolynomial.C (N : ℚ) * G := by
  classical
  refine ⟨∏ c ∈ G.support, (G.coeff c).den, Finset.prod_pos (fun c _ => (G.coeff c).den_pos), ?_⟩
  have hmem : MvPolynomial.C ((∏ c ∈ G.support, (G.coeff c).den : ℕ) : ℚ) * G ∈
      Set.range (MvPolynomial.map (Int.castRingHom ℚ) : MvPolynomial ι ℤ → MvPolynomial ι ℚ) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro q hq
    obtain ⟨c, hc, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hq
    rw [MvPolynomial.coeff_C_mul]
    by_cases h0 : G.coeff c = 0
    · exact ⟨0, by simp [h0]⟩
    · have hcs : c ∈ G.support := MvPolynomial.mem_support_iff.mpr h0
      obtain ⟨M, hM⟩ := Finset.dvd_prod_of_mem (fun c => (G.coeff c).den) hcs
      refine ⟨(M : ℤ) * (G.coeff c).num, ?_⟩
      rw [hM, eq_intCast]
      push_cast
      rw [← Rat.mul_den_eq_num (G.coeff c)]
      ring
  obtain ⟨G', hG'⟩ := hmem
  exact ⟨G', hG'⟩

theorem aeval_eq_zero_iff_rat {E E' ι : Type} [Field E] [Field E'] [CharZero E] [CharZero E']
    (x : ι → E) (y : ι → E')
    (h : ∀ G : MvPolynomial ι ℤ, MvPolynomial.aeval x G = 0 ↔ MvPolynomial.aeval y G = 0)
    (G : MvPolynomial ι ℚ) : MvPolynomial.aeval x G = 0 ↔ MvPolynomial.aeval y G = 0 := by
  obtain ⟨N, hN, G', hG'⟩ := exists_nat_mul_eq_intPoly G
  have ex : ∀ {F : Type} [Field F] [CharZero F] (z : ι → F),
      MvPolynomial.aeval z G = 0 ↔ MvPolynomial.aeval z G' = 0 := by
    intro F _ _ z
    have e1 : MvPolynomial.aeval z (MvPolynomial.map (Int.castRingHom ℚ) G') =
        MvPolynomial.aeval z G' := by
      rw [show (Int.castRingHom ℚ) = algebraMap ℤ ℚ from rfl, MvPolynomial.aeval_map_algebraMap]
    rw [hG', map_mul, MvPolynomial.aeval_C] at e1
    rw [← e1]
    have hN' : (algebraMap ℚ F (N : ℚ)) ≠ 0 := by
      rw [map_natCast]; exact_mod_cast hN.ne'
    constructor
    · intro h0; rw [h0, mul_zero]
    · intro h0; exact (mul_eq_zero.mp h0).resolve_left hN'
  rw [ex x, ex y]
  exact h G'

theorem trDeg_eq_of_same_relations : ∀ (E E' ι κ : Type) [Field E] [Field E'] [CharZero E] [CharZero E'] [Fintype ι]
    [Fintype κ] (x : ι → E) (y : ι → E') (b : κ → ι → ℤ),
    (∀ G : MvPolynomial ι ℤ, MvPolynomial.aeval x G = 0 ↔ MvPolynomial.aeval y G = 0) →
      TorusUnlikelyIntersections.rangeTrDeg ℚ (TorusUnlikelyIntersections.scale2 b x) = TorusUnlikelyIntersections.rangeTrDeg ℚ (TorusUnlikelyIntersections.scale2 b y) ∧ TorusUnlikelyIntersections.rangeTrDeg ℚ x = TorusUnlikelyIntersections.rangeTrDeg ℚ y := by
  intro E E' ι κ _ _ _ _ _ _ x y b h
  have hQ := aeval_eq_zero_iff_rat x y h
  let aevalX : MvPolynomial ι ℚ →ₐ[ℚ] E := MvPolynomial.aeval x
  let I : Ideal (MvPolynomial ι ℚ) := RingHom.ker aevalX
  haveI : I.IsPrime := RingHom.ker_isPrime aevalX
  let fx : (MvPolynomial ι ℚ ⧸ I) →ₐ[ℚ] E := Ideal.kerLiftAlg aevalX
  have hfx : Function.Injective fx := Ideal.kerLiftAlg_injective aevalX
  let quotLiftY : (MvPolynomial ι ℚ ⧸ I) →ₐ[ℚ] E' := Ideal.Quotient.liftₐ I (MvPolynomial.aeval y)
    (fun a ha => (hQ a).1 (RingHom.mem_ker.mp ha))
  have hEvalY3 : ∀ q : MvPolynomial ι ℚ, quotLiftY (Ideal.Quotient.mk I q) = MvPolynomial.aeval y q :=
    fun q => rfl
  have hEvalX : ∀ q : MvPolynomial ι ℚ, fx (Ideal.Quotient.mk I q) = MvPolynomial.aeval x q :=
    fun q => rfl
  have hfy : Function.Injective quotLiftY := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [hEvalY3] at hr
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (RingHom.mem_ker.mpr ((hQ q).2 hr))
  let K := FractionRing (MvPolynomial ι ℚ ⧸ I)
  let fracLiftX : K →ₐ[ℚ] E := IsFractionRing.liftAlgHom hfx
  let fracLiftY : K →ₐ[ℚ] E' := IsFractionRing.liftAlgHom hfy
  let t : ι → K := fun i => algebraMap (MvPolynomial ι ℚ ⧸ I) K (Ideal.Quotient.mk I (MvPolynomial.X i))
  have htx : ∀ i, fracLiftX (t i) = x i := by
    intro i
    simp only [fracLiftX, t, IsFractionRing.coe_liftAlgHom, IsFractionRing.lift_algebraMap]
    exact (hEvalX (MvPolynomial.X i)).trans (MvPolynomial.aeval_X x i)
  have hMapEqY : ∀ i, fracLiftY (t i) = y i := by
    intro i
    simp only [fracLiftY, t, IsFractionRing.coe_liftAlgHom, IsFractionRing.lift_algebraMap]
    exact (hEvalY3 (MvPolynomial.X i)).trans (MvPolynomial.aeval_X y i)
  have transfer : ∀ {ν : Type} (u : ν → K),
      ModularFiniteness.growthRate ℚ (Set.range fun l => fracLiftX (u l)) = ModularFiniteness.growthRate ℚ (Set.range fun l => fracLiftY (u l)) := by
    intro ν u
    have hr := ModularFiniteness.S.AlgebraicMatroidTrdeg.trdeg_invariant_under_relations_holds ℚ E E' ν (fun l => fracLiftX (u l)) (fun l => fracLiftY (u l)) (fun G => by
      rw [← MvPolynomial.comp_aeval_apply, ← MvPolynomial.comp_aeval_apply,
        map_eq_zero_iff fracLiftX fracLiftX.toRingHom.injective, map_eq_zero_iff fracLiftY fracLiftY.toRingHom.injective])
      Set.univ
    simpa only [Set.image_univ] using hr
  have hpx : TorusUnlikelyIntersections.scale2 b x = fun l => fracLiftX (TorusUnlikelyIntersections.scale2 b t l) := by
    funext l; simp only [TorusUnlikelyIntersections.scale2, TorusUnlikelyIntersections.minorDet3, map_prod, map_zpow₀, htx]
  have hpy : TorusUnlikelyIntersections.scale2 b y = fun l => fracLiftY (TorusUnlikelyIntersections.scale2 b t l) := by
    funext l; simp only [TorusUnlikelyIntersections.scale2, TorusUnlikelyIntersections.minorDet3, map_prod, map_zpow₀, hMapEqY]
  have hx' : x = fun i => fracLiftX (t i) := funext fun i => (htx i).symm
  have hy' : y = fun i => fracLiftY (t i) := funext fun i => (hMapEqY i).symm
  constructor
  · unfold TorusUnlikelyIntersections.rangeTrDeg; rw [hpx, hpy, transfer]
  · unfold TorusUnlikelyIntersections.rangeTrDeg; rw [hx', hy', transfer]

theorem dyadicDependence_holds : TorusUnlikelyIntersections.SubstitutionDerivativeSystem := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C E E' ι _ _ _ _ _ _ x y h
    exact trDeg_le_of_vanishing x y h
  · intro E E' ι κ _ _ _ _ _ _ x y b _ _ h
    exact trDeg_eq_of_same_relations E E' ι κ x y b h
  · exact trDeg_sum_le
  · exact exists_trBasis_subset

end

end TorusUnlikelyIntersections.TranscendenceDegreeComparison
