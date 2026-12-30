import Mathlib
import AbelianVarieties.IsogenyEstimate.Lifting.VeluNaturality
import AbelianVarieties.IsogenyEstimate.Lifting.FunctionFieldValuation
import AbelianVarieties.IsogenyEstimate.LegendreCurve.FieldMapOnPoints
import AbelianVarieties.IsogenyEstimate.LegendreCurve.ValuationBound
import AbelianVarieties.IsogenyEstimate.LegendreCurve.UnitSubgroup
import AbelianVarieties.IsogenyEstimate.LegendreCurve.GammaSumFormula
import AbelianVarieties.IsogenyEstimate.LegendreCurve.GammaFieldValuation
import AbelianVarieties.IsogenyEstimate.Velu.Main

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.L.TorsionDeformation

open Polynomial IntermediateField WeierstrassCurve.Affine

noncomputable section

section Deg

theorem natDegree_subst_le (G : MvPolynomial (Fin 2) ℚ) {K : Type} [Field K] [CharZero K] (c : K) :
    (MvPolynomial.aeval ![Polynomial.C c, Polynomial.X] G).natDegree ≤ G.totalDegree := by
  conv_lhs => rw [G.as_sum]
  rw [map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  refine (natDegree_mul_le).trans ?_
  have h1 : (algebraMap ℚ K[X] (G.coeff s)).natDegree = 0 := by
    rw [Polynomial.algebraMap_apply]; exact natDegree_C _
  have h2 : (Polynomial.C c ^ s 0 * X ^ s 1).natDegree ≤ s 1 := by
    rw [← C_pow]; exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)
  have h3 := MvPolynomial.le_totalDegree hs
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h3
  omega

theorem H_ne (G : MvPolynomial (Fin 2) ℚ) (hG : G ≠ 0) {K : Type} [Field K] [CharZero K] (c : K)
    (hc : Transcendental ℚ c) : MvPolynomial.aeval ![Polynomial.C c, Polynomial.X] G ≠ 0 := by
  intro h
  apply hG
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  set g : ℚ[X] := MvPolynomial.aeval ![Polynomial.X, Polynomial.C (x 1)] G
  have e1 : Polynomial.aeval c g = MvPolynomial.aeval ![c, ((x 1 : ℚ) : K)] G := by
    rw [show Polynomial.aeval c g = (Polynomial.aeval c : ℚ[X] →ₐ[ℚ] K) g from rfl,
      MvPolynomial.comp_aeval_apply]
    have hf : (fun i => (Polynomial.aeval c : ℚ[X] →ₐ[ℚ] K) (![Polynomial.X, Polynomial.C (x 1)] i)) =
        ![c, ((x 1 : ℚ) : K)] := by
      funext i; fin_cases i <;> simp
    rw [hf]
  have e2 : MvPolynomial.aeval ![c, ((x 1 : ℚ) : K)] G =
      ((Polynomial.aeval ((x 1 : ℚ) : K)).restrictScalars ℚ : K[X] →ₐ[ℚ] K)
        (MvPolynomial.aeval ![Polynomial.C c, Polynomial.X] G) := by
    rw [MvPolynomial.comp_aeval_apply]
    have hf : (fun i => ((Polynomial.aeval ((x 1 : ℚ) : K)).restrictScalars ℚ : K[X] →ₐ[ℚ] K)
        (![Polynomial.C c, Polynomial.X] i)) = ![c, ((x 1 : ℚ) : K)] := by
      funext i; fin_cases i <;> simp
    rw [hf]
  have hg : Polynomial.aeval c g = 0 := by rw [e1, e2, h, map_zero]
  have hg0 : g = 0 := (transcendental_iff_injective.1 hc) (hg.trans (map_zero _).symm)
  have e3 : MvPolynomial.eval x G = (Polynomial.aeval (x 0) : ℚ[X] →ₐ[ℚ] ℚ) g := by
    rw [MvPolynomial.comp_aeval_apply]
    have hf : (fun i => (Polynomial.aeval (x 0) : ℚ[X] →ₐ[ℚ] ℚ) (![Polynomial.X, Polynomial.C (x 1)] i)) =
        x := by
      funext i; fin_cases i <;> simp
    rw [hf]; rfl
  rw [e3, hg0, map_zero]

variable {F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] [Algebra F E]

theorem transc_rat {l : E} (hl : Transcendental F l) : Transcendental ℚ (AdjoinSimple.gen F l) := by
  intro h
  apply hl
  have h1 : IsAlgebraic ℚ l := by
    have := h.algHom (IsScalarTower.toAlgHom ℚ F⟮l⟯ E)
    simpa [AdjoinSimple.coe_gen] using this
  exact h1.tower_top F

theorem finrank_le_G {l : E} (hl : Transcendental F l) (G : MvPolynomial (Fin 2) ℚ) (hG : G ≠ 0)
    (v : E) (hv : MvPolynomial.aeval ![l, v] G = 0) :
    IsIntegral F⟮l⟯ v ∧ Module.finrank F⟮l⟯ F⟮l⟯⟮v⟯ ≤ G.totalDegree := by
  set H : F⟮l⟯[X] := MvPolynomial.aeval ![Polynomial.C (AdjoinSimple.gen F l), Polynomial.X] G
  have hH0 : H ≠ 0 := H_ne G hG _ (transc_rat hl)
  have hHv : Polynomial.aeval v H = 0 := by
    have := MvPolynomial.comp_aeval_apply (![Polynomial.C (AdjoinSimple.gen F l), Polynomial.X])
      ((Polynomial.aeval v : F⟮l⟯[X] →ₐ[F⟮l⟯] E).restrictScalars ℚ) G
    have hf : (fun i => ((Polynomial.aeval v : F⟮l⟯[X] →ₐ[F⟮l⟯] E).restrictScalars ℚ)
        (![Polynomial.C (AdjoinSimple.gen F l), Polynomial.X] i)) = ![l, v] := by
      funext i; fin_cases i <;> simp [AdjoinSimple.coe_gen]
    rw [hf] at this
    rw [← hv, ← this]; rfl
  have hint : IsIntegral F⟮l⟯ v := (show IsAlgebraic F⟮l⟯ v from ⟨H, hH0, hHv⟩).isIntegral
  refine ⟨hint, ?_⟩
  rw [IntermediateField.adjoin.finrank hint]
  exact (natDegree_le_of_dvd (minpoly.dvd _ _ hHv) hH0).trans (natDegree_subst_le G _)

end Deg

section Int

variable {F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] [DecidableEq E] [Algebra F E]

theorem val_F (V : ValuationSubring E) (hF : ∀ c : F, algebraMap F E c ∈ V) (c : F) (hc : c ≠ 0) :
    V.valuation (algebraMap F E c) = 1 := by
  have h1 := (V.valuation_le_one_iff _).2 (hF c)
  have h2 := (V.valuation_le_one_iff _).2 (hF c⁻¹)
  have hm : V.valuation (algebraMap F E c) * V.valuation (algebraMap F E c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  exact le_antisymm h1 (hm ▸ mul_le_of_le_one_right' h2)

theorem valuation_torsion_abscissa_le (V : ValuationSubring E) (hF : ∀ c : F, algebraMap F E c ∈ V) {l : E} (hl0 : l ≠ 0)
    (hl1 : l ≠ 1) (T : (Leg l).toAffine.Point) (n : ℕ) (hn : 0 < n) (hnT : n • T = 0) (hT : T ≠ 0) :
    V.valuation (xc T) ≤ max 1 (V.valuation l) := by
  have h := IsogenyEstimate.C.torsionAbscissaValuationBound_holds E V.ValueGroup V.valuation l hl0 hl1 T n hn hnT hT
  have hn1 : V.valuation (n : E) = 1 := by
    have := val_F V hF (n : F) (by exact_mod_cast hn.ne')
    simpa using this
  rwa [hn1, one_pow, mul_one] at h

theorem ordinate_mem_of_abscissa_mem (V : ValuationSubring E) {l : E} (hlV : l ∈ V) (T : (Leg l).toAffine.Point)
    (hx : xc T ∈ V) : IsogenyEstimate.V.yc T ∈ V := by
  cases T with
  | zero => exact V.zero_mem
  | some x y h =>
    have heq := h.1
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    simp only [Leg, a2, zero_mul, add_zero] at heq
    have hxV : x ∈ V := hx
    have hy2 : y ^ 2 ∈ V := by
      rw [heq]
      exact add_mem (add_mem (pow_mem hxV 3) (mul_mem (neg_mem (add_mem (one_mem V) hlV))
        (pow_mem hxV 2))) (mul_mem hlV hxV)
    have hv := (V.valuation_le_one_iff _).2 hy2
    rw [map_pow] at hv
    exact (V.valuation_le_one_iff _).1 (pow_le_one_iff_of_nonneg zero_le (by norm_num) |>.1 hv)

end Int

section Main

theorem fin_map {G H : Type} [AddGroup G] [AddGroup H] (C : AddSubgroup G) [Finite C] (m : G →+ H) :
    Finite (C.map m) :=
  Finite.of_surjective (fun x : C => (⟨m x, AddSubgroup.mem_map_of_mem m x.2⟩ : C.map m))
    (by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩)

theorem desc_core {Ω : Type} [Field Ω] [CharZero Ω] [DecidableEq Ω] {l1 l2 : Ω} (h : l1 = l2)
    (hl0 : l2 ≠ 0) (hl1 : l2 ≠ 1) (C1 C01 : AddSubgroup (Leg l1).toAffine.Point) [Finite C1]
    (h01 : C01 ≤ C1) (T2 : (Leg l2).toAffine.Point) [Finite (AddSubgroup.zmultiples T2)]
    (C02 : AddSubgroup (Leg l2).toAffine.Point) (h02 : C02 ≤ AddSubgroup.zmultiples T2)
    (hord : ord l1 C1 = ord l2 (AddSubgroup.zmultiples T2))
    (hvel : vel l1 C1 = vel l2 (AddSubgroup.zmultiples T2))
    (hc : Nat.card C01 = Nat.card C02) :
    KernelXPolynomial l1 C1 = KernelXPolynomial l2 (AddSubgroup.zmultiples T2) ∧ KernelXPolynomial l1 C01 = KernelXPolynomial l2 C02 := by
  subst h
  have hC := IsogenyEstimate.V.V4_holds Ω l1 hl0 hl1 C1 (AddSubgroup.zmultiples T2) hord hvel
  subst hC
  exact ⟨rfl, by rw [sub_cyclic_eq T2 C01 C02 h01 h02 hc]⟩

variable {F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] [DecidableEq E] [Algebra F E]

theorem two_e0 {l : E} (hl0 : l ≠ 0) : 2 • e0 l hl0 = 0 := by
  have hneg : -e0 l hl0 = e0 l hl0 := by
    rw [e0, Point.neg_some]
    congr 1
    simp [negY, Leg]
  rw [two_nsmul]
  nth_rewrite 1 [← hneg]
  exact neg_add_cancel _

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem L3_abs {l : E} (hl : Transcendental F l) (T : (Leg l).toAffine.Point) (N M : ℕ)
    (hN : addOrderOf T = N) (hN0 : 0 < N) (hT0 : T ≠ 0)
    (hgen : IntermediateField.adjoin F {l, xc T, IsogenyEstimate.V.yc T} = ⊤)
    (hG : ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧
      G.totalDegree ≤ M ∧ MvPolynomial.aeval ![l, vel l (AddSubgroup.zmultiples T) i] G = 0) :
    N ≤ 16 * M ^ 9 := by
  classical
  have hl0 := transc_ne_zero hl
  have hl1 := transc_ne_one hl
  set C := AddSubgroup.zmultiples T with hCdef
  have hNT : N • T = 0 := hN ▸ addOrderOf_nsmul_eq_zero T
  haveI : Finite C :=
    (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, hN0, hNT⟩).finite_zmultiples
  have hordC : ord l C = N := by rw [ord, Nat.card_zmultiples, hN]
  obtain ⟨G2, hG2, hd2, hv2⟩ := hG 2 (by decide)
  obtain ⟨G3, hG3, hd3, hv3⟩ := hG 3 (by decide)
  obtain ⟨G4, hG4, hd4, hv4⟩ := hG 4 (by decide)
  obtain ⟨-, hf2⟩ := finrank_le_G hl G2 hG2 _ hv2
  obtain ⟨-, hf3⟩ := finrank_le_G hl G3 hG3 _ hv3
  obtain ⟨-, hf4⟩ := finrank_le_G hl G4 hG4 _ hv4
  set Fz : IntermediateField F⟮l⟯ E := F⟮l⟯⟮vel l C 2⟯ ⊔ F⟮l⟯⟮vel l C 3⟯ ⊔ F⟮l⟯⟮vel l C 4⟯ with hFz
  have hδ : Module.finrank F⟮l⟯ Fz ≤ M ^ 3 := by
    refine (IntermediateField.finrank_sup_le _ _).trans ?_
    refine (Nat.mul_le_mul_right _ (IntermediateField.finrank_sup_le _ _)).trans ?_
    calc _ ≤ M * M * M := Nat.mul_le_mul (Nat.mul_le_mul (hf2.trans hd2) (hf3.trans hd3)) (hf4.trans hd4)
      _ = M ^ 3 := by ring
  have hlFz : l ∈ Fz := by
    have := Fz.algebraMap_mem (AdjoinSimple.gen F l)
    simpa [AdjoinSimple.coe_gen] using this
  have hvelFz : ∀ i, vel l C i ∈ Fz := by
    intro i
    fin_cases i
    · simpa [vel] using hlFz
    · simp only [vel, a, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact div_mem (one_mem _) (mul_mem (mul_mem (ofNat_mem _ 2) hlFz) (sub_mem hlFz (one_mem _)))
    · exact (le_sup_left.trans le_sup_left : F⟮l⟯⟮vel l C 2⟯ ≤ Fz) (mem_adjoin_simple_self _ _)
    · exact (le_sup_right.trans le_sup_left : F⟮l⟯⟮vel l C 3⟯ ≤ Fz) (mem_adjoin_simple_self _ _)
    · exact (le_sup_right : F⟮l⟯⟮vel l C 4⟯ ≤ Fz) (mem_adjoin_simple_self _ _)
  have hxV : ∀ V : ValuationSubring E, (∀ c : F, algebraMap F E c ∈ V) → l ∈ V → xc T ∈ V := by
    intro V hF hlV
    have h := valuation_torsion_abscissa_le V hF hl0 hl1 T N hN0 hNT hT0
    rw [max_eq_left ((V.valuation_le_one_iff l).2 hlV)] at h
    exact (V.valuation_le_one_iff _).1 h
  have hxI : IsIntegral F⟮l⟯ (xc T) := (int_of_val hxV).tower_top
  have hyI : IsIntegral F⟮l⟯ (IsogenyEstimate.V.yc T) :=
    (int_of_val fun V hF hlV => ordinate_mem_of_abscissa_mem V hlV T (hxV V hF hlV)).tower_top
  haveI hfin : FiniteDimensional F⟮l⟯ E := by
    have h1 : FiniteDimensional F⟮l⟯ (IntermediateField.adjoin F⟮l⟯ ({xc T, IsogenyEstimate.V.yc T} : Set E)) :=
      IntermediateField.finiteDimensional_adjoin (by
        intro x hx
        rcases hx with rfl | rfl
        · exact hxI
        · exact hyI)
    have h2 : IntermediateField.adjoin F⟮l⟯ ({xc T, IsogenyEstimate.V.yc T} : Set E) = ⊤ := by
      apply IntermediateField.restrictScalars_injective F
      rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top, Set.singleton_union]
      exact hgen
    rw [h2] at h1
    exact (IntermediateField.topEquiv (F := F⟮l⟯) (E := E)).toLinearEquiv.finiteDimensional
  obtain ⟨w, π0, hw, hwpos⟩ := exists_w hl hfin
  obtain ⟨z, hz⟩ := val_coe (w := w) hl0
  have hz0 : 0 < z := by rw [hz] at hwpos; exact_mod_cast hwpos
  set wl := z.toNat
  have hwl : w l = ((wl : ℤ) : WithTop ℤ) := by rw [hz, Int.toNat_of_nonneg hz0.le]
  have hwl0 : 0 < wl := by omega
  obtain ⟨e, he0, hval, π, hπK, hπ0, hπ⟩ := exists_e hw hwl hwl0 Fz
  have hdesc : ∀ C0 : AddSubgroup (Leg l).toAffine.Point, C0 ≤ C →
      ∀ i, (KernelXPolynomial l C).coeff i ∈ Fz ∧ (KernelXPolynomial l C0).coeff i ∈ Fz := by
    intro C0 hC0 i
    haveI : Algebra.IsAlgebraic F⟮l⟯ E := Algebra.IsAlgebraic.of_finite F⟮l⟯ E
    haveI : Algebra.IsAlgebraic F⟮l⟯ (AlgebraicClosure E) :=
      Algebra.IsAlgebraic.trans F⟮l⟯ E (AlgebraicClosure E)
    haveI : IsAlgClosure F⟮l⟯ (AlgebraicClosure E) := ⟨inferInstance, inferInstance⟩
    haveI : IsGalois F⟮l⟯ (AlgebraicClosure E) := IsAlgClosure.isGalois F⟮l⟯ (AlgebraicClosure E)
    let ι : E →+* AlgebraicClosure E := algebraMap E (AlgebraicClosure E)
    let Fz' : IntermediateField F⟮l⟯ (AlgebraicClosure E) :=
      Fz.map (IsScalarTower.toAlgHom F⟮l⟯ E (AlgebraicClosure E))
    obtain ⟨mι, hιinj, hιpt⟩ := IsogenyEstimate.C.legendre_fieldMap_injective_addHom E (AlgebraicClosure E) ι l
    haveI : Finite C0 := Finite.Set.subset (C : Set _) hC0
    have key : ∀ p : E[X], (∀ σ : AlgebraicClosure E ≃ₐ[F⟮l⟯] AlgebraicClosure E,
        σ ∈ Fz'.fixingSubgroup → (p.map ι).map (σ : AlgebraicClosure E →+* AlgebraicClosure E) =
          p.map ι) → ∀ j, p.coeff j ∈ Fz := by
      intro p hp j
      have hmem : ι (p.coeff j) ∈ Fz' := by
        rw [← InfiniteGalois.fixedField_fixingSubgroup Fz', IntermediateField.mem_fixedField_iff]
        intro σ hσ
        have := congrArg (fun q => q.coeff j) (hp σ hσ)
        simpa [Polynomial.coeff_map] using this
      obtain ⟨y, hy, hyeq⟩ := (IntermediateField.mem_map Fz).1 hmem
      have : y = p.coeff j := ι.injective (by simpa using hyeq)
      exact this ▸ hy
    have hσ : ∀ σ : AlgebraicClosure E ≃ₐ[F⟮l⟯] AlgebraicClosure E, σ ∈ Fz'.fixingSubgroup →
        ((KernelXPolynomial l C).map ι).map (σ : AlgebraicClosure E →+* AlgebraicClosure E) = (KernelXPolynomial l C).map ι ∧
        ((KernelXPolynomial l C0).map ι).map (σ : AlgebraicClosure E →+* AlgebraicClosure E) = (KernelXPolynomial l C0).map ι := by
      intro σ hσ
      have hfix : ∀ z ∈ Fz, σ (ι z) = ι z := fun z hz =>
        (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ _ ((IntermediateField.mem_map Fz).2 ⟨z, hz, rfl⟩)
      obtain ⟨mσ, hσinj, hσpt⟩ := IsogenyEstimate.C.legendre_fieldMap_injective_addHom (AlgebraicClosure E) (AlgebraicClosure E)
        (σ : AlgebraicClosure E →+* AlgebraicClosure E) (ι l)
      have hσl : (σ : AlgebraicClosure E →+* AlgebraicClosure E) (ι l) = ι l := hfix l hlFz
      have hιl0 : ι l ≠ 0 := (map_ne_zero ι).2 hl0
      have hιl1 : ι l ≠ 1 := fun h => hl1 (ι.injective (by rw [h, map_one]))
      haveI : Finite (C.map mι) := fin_map C mι
      haveI : Finite ((C.map mι).map mσ) := fin_map _ mσ
      haveI : Finite (C0.map mι) := fin_map C0 mι
      haveI : Finite ((C0.map mι).map mσ) := fin_map _ mσ
      have hCΩ : C.map mι = AddSubgroup.zmultiples (mι T) := AddMonoidHom.map_zmultiples mι T
      haveI : Finite (AddSubgroup.zmultiples (mι T)) := hCΩ ▸ fin_map C mι
      have hord : ord ((σ : AlgebraicClosure E →+* AlgebraicClosure E) (ι l)) ((C.map mι).map mσ) =
          ord (ι l) (AddSubgroup.zmultiples (mι T)) := by
        rw [ord_map _ _ mσ hσinj, hCΩ]
      have hvel : vel ((σ : AlgebraicClosure E →+* AlgebraicClosure E) (ι l)) ((C.map mι).map mσ) =
          vel (ι l) (AddSubgroup.zmultiples (mι T)) := by
        funext i
        rw [veluData_map _ _ mσ hσpt hσinj, ← hCΩ, veluData_map _ _ mι hιpt hιinj]
        exact hfix _ (hvelFz i)
      have hcard : Nat.card ((C0.map mι).map mσ) = Nat.card (C0.map mι) :=
        AddSubgroup.card_map_of_injective hσinj
      obtain ⟨h1, h2⟩ := desc_core hσl hιl0 hιl1 ((C.map mι).map mσ) ((C0.map mι).map mσ)
        (AddSubgroup.map_mono (AddSubgroup.map_mono hC0)) (mι T) (C0.map mι)
        (hCΩ ▸ AddSubgroup.map_mono hC0) hord hvel hcard
      rw [← hCΩ, dn_map _ _ mσ hσpt hσinj, dn_map _ _ mι hιpt hιinj] at h1
      rw [dn_map _ _ mσ hσpt hσinj, dn_map _ _ mι hιpt hιinj] at h2
      exact ⟨h1, h2⟩
    exact ⟨key _ (fun σ hσ' => (hσ σ hσ').1) i, key _ (fun σ hσ' => (hσ σ hσ').2) i⟩
  have hw2N : w (2 * (ord l C : E)) = 0 := by
    have := hw.1 (2 * (N : F)) (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 hN0.ne'))
    rw [map_mul, map_ofNat, map_natCast] at this
    rw [hordC]; exact this
  obtain ⟨C0, hC0, he0C0, hNe⟩ := IsogenyEstimate.C.C5_holds E w l hl0 hl1 C Fz.toSubfield e wl hw2N hwl
    hwl0 hlFz (fun i => (hdesc ⊥ bot_le i).1) hval
  have hsubgroupLe : C0 ≤ C := fun T' hT' => ((hC0 T').1 hT').1
  haveI : Finite C0 := Finite.Set.subset (C : Set _) hsubgroupLe
  set γ := IsogenyEstimate.V.gam l C0
  have hγK : γ ∈ Fz := IsogenyEstimate.C.C6b_holds E l hl0 hl1 C0 he0C0 Fz.toSubfield hlFz
    (fun i => (hdesc C0 hsubgroupLe i).2)
  have hwγ : w γ = ord l C0 • w l := IsogenyEstimate.C.C6c_holds E w l hl0 hl1 C0
    (fun T' hT' => ((hC0 T').1 hT'.1).2.resolve_left hT'.2)
  have hwγ' : w γ = (((ord l C0 * wl : ℕ) : ℤ) : WithTop ℤ) := by
    rw [hwγ, hwl, ← WithTop.coe_nsmul, nsmul_eq_mul]; norm_cast
  have hγ0 : γ ≠ 0 := by
    intro h; rw [h, AddValuation.map_zero] at hwγ'; exact WithTop.top_ne_coe hwγ'
  have hγeq : γ = _ := IsogenyEstimate.C.gamma_sum_formula E l hl0 hl1 C0 he0C0
  have hstar : ∀ T' ∈ Cstar l C0, T' + e0 l hl0 ≠ 0 ∧ (2 * N) • (T' + e0 l hl0) = 0 := by
    intro T' hT'
    have hNT' : N • T' = 0 := by
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 (hsubgroupLe hT'.1)
      rw [smul_comm, hNT, smul_zero]
    refine ⟨fun h => he0C0 ?_, ?_⟩
    · rw [eq_neg_of_add_eq_zero_right h]; exact neg_mem hT'.1
    · rw [smul_add, ← smul_smul, hNT', smul_zero, zero_add, mul_comm, ← smul_smul, two_e0, smul_zero]
  have hN2 : 0 < 2 * N := by omega
  have hint : IsIntegral (Algebra.adjoin F {l}) γ := by
    refine int_of_val fun V hF hlV => ?_
    have hxs : ∀ T' ∈ Cstar l C0, xc (T' + e0 l hl0) ∈ V := by
      intro T' hT'
      have h := valuation_torsion_abscissa_le V hF hl0 hl1 _ (2 * N) hN2 (hstar T' hT').2 (hstar T' hT').1
      rw [max_eq_left ((V.valuation_le_one_iff l).2 hlV)] at h
      exact (V.valuation_le_one_iff _).1 h
    rw [hγeq]
    refine add_mem (mul_mem (by simpa using hF (ord l C0 : F)) hlV) ?_
    refine finsum_mem_induction (· ∈ V) (zero_mem V) (fun _ _ => add_mem) fun T' hT' => ?_
    have ha2 : a2 l ∈ V := by simpa [a2] using neg_mem (add_mem (one_mem V) hlV)
    exact add_mem (mul_mem (mul_mem (ofNat_mem V 2) ha2) (hxs T' hT'))
      (mul_mem (ofNat_mem V 3) (pow_mem (hxs T' hT') 2))
  have hint' : IsIntegral (Algebra.adjoin F {l⁻¹}) (l⁻¹ ^ 2 * γ) := by
    refine int_of_val fun V hF hliV => ?_
    have hvli := (V.valuation_le_one_iff _).2 hliV
    have hprod : V.valuation l * V.valuation l⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hl0, map_one]
    have hxs : ∀ T' ∈ Cstar l C0, xc (T' + e0 l hl0) * l⁻¹ ∈ V := by
      intro T' hT'
      have h := valuation_torsion_abscissa_le V hF hl0 hl1 _ (2 * N) hN2 (hstar T' hT').2 (hstar T' hT').1
      refine (V.valuation_le_one_iff _).1 ?_
      rw [map_mul]
      calc V.valuation (xc (T' + e0 l hl0)) * V.valuation l⁻¹
          ≤ max 1 (V.valuation l) * V.valuation l⁻¹ := by gcongr
        _ ≤ 1 := by
          rcases le_total 1 (V.valuation l) with h' | h'
          · rw [max_eq_right h', hprod]
          · rw [max_eq_left h', one_mul]; exact hvli
    have ha2 : a2 l * l⁻¹ ∈ V := by
      have : a2 l * l⁻¹ = -(l⁻¹ + 1) := by rw [a2]; field_simp
      rw [this]; exact neg_mem (add_mem hliV (one_mem V))
    have hfin0 := cstar_fin l C0
    have e2 : l⁻¹ ^ 2 * γ = (ord l C0 : E) * l⁻¹ + ∑ᶠ T' ∈ Cstar l C0,
        (2 * (a2 l * l⁻¹) * (xc (T' + e0 l hl0) * l⁻¹) + 3 * (xc (T' + e0 l hl0) * l⁻¹) ^ 2) := by
      rw [hγeq, mul_add, mul_finsum_mem]
      congr 1
      · field_simp
      · refine finsum_mem_congr rfl fun T' _ => ?_
        field_simp
    rw [e2]
    refine add_mem (mul_mem (by simpa using hF (ord l C0 : F)) hliV) ?_
    refine finsum_mem_induction (· ∈ V) (zero_mem V) (fun _ _ => add_mem) fun T' hT' => ?_
    exact add_mem (mul_mem (mul_mem (ofNat_mem V 2) ha2) (hxs T' hT'))
      (mul_mem (ofNat_mem V 3) (pow_mem (hxs T' hT') 2))
  have hα := gam_le hl hw hwl hwl0 γ hγ0 hint hint' (ord l C0) hwγ'
  have hmin : (minpoly F⟮l⟯ γ).natDegree ≤ Module.finrank F⟮l⟯ Fz := by
    have := minpoly.natDegree_le (A := F⟮l⟯) (B := Fz) ⟨γ, hγK⟩
    rwa [IntermediateField.minpoly_eq] at this
  have hwle := valuation_parameter_le hw hwl hwl0 Fz e he0 hval π hπK hπ0 hπ
  set δ := Module.finrank F⟮l⟯ Fz
  have hα' : ord l C0 ≤ 2 * δ := hα.trans (by omega)
  have h1 : N * e ≤ 16 * δ ^ 3 * e := by
    calc N * e = ord l C * e := by rw [hordC]
      _ ≤ 4 * wl * Nat.card C0 ^ 2 := hNe
      _ ≤ 4 * (e * δ) * (2 * δ) ^ 2 := by
        gcongr
        exact hα'
      _ = 16 * δ ^ 3 * e := by ring
  have h2 : N ≤ 16 * δ ^ 3 := Nat.le_of_mul_le_mul_right h1 he0
  calc N ≤ 16 * δ ^ 3 := h2
    _ ≤ 16 * (M ^ 3) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hδ 3)
    _ = 16 * M ^ 9 := by ring

end Main

end

end IsogenyEstimate.L.TorsionDeformation
