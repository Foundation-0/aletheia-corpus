import Mathlib
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Assembly
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.LatticeOfPoint
import AbelianVarieties.IsogenyEstimate.Assembly.VeluMap
import AbelianVarieties.IsogenyEstimate.Assembly.TorsionGaloisInvarianceOfAdditivity
import AbelianVarieties.IsogenyEstimate.LegendreCurve.Frame
import AbelianVarieties.IsogenyEstimate.LegendreCurve.FieldMapOnPoints

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.LegendreLatticeField

open Polynomial WeierstrassCurve.Affine IsogenyEstimate.F IsogenyEstimate.F.DivisionPolyDescent

noncomputable section

section LegFrame

variable {K : Type} [Field K] [CharZero K]

local notation "Kb" => AlgebraicClosure K

theorem legFrame (W : WeierstrassCurve K) [W.IsElliptic] (l : Kb) (hl : IsLeg W l) :
    ∃ fr : Frame W, fr.lam = l := by
  obtain ⟨Cv, hCv⟩ := hl
  have hB2 := congrArg WeierstrassCurve.b₂ hCv
  have hB4 := congrArg WeierstrassCurve.b₄ hCv
  have hB6 := congrArg WeierstrassCurve.b₆ hCv
  have hD := congrArg WeierstrassCurve.Δ hCv
  rw [WeierstrassCurve.variableChange_b₂,
    show (W.baseChange Kb).b₂ = algebraMap K Kb W.b₂ from WeierstrassCurve.map_b₂ ..,
    show (Leg l).b₂ = -4 * (1 + l) by simp [WeierstrassCurve.b₂, Leg, a2]; ring] at hB2
  rw [WeierstrassCurve.variableChange_b₄,
    show (W.baseChange Kb).b₂ = algebraMap K Kb W.b₂ from WeierstrassCurve.map_b₂ ..,
    show (W.baseChange Kb).b₄ = algebraMap K Kb W.b₄ from WeierstrassCurve.map_b₄ ..,
    show (Leg l).b₄ = 2 * l by simp [WeierstrassCurve.b₄, Leg, a2]] at hB4
  rw [WeierstrassCurve.variableChange_b₆,
    show (W.baseChange Kb).b₂ = algebraMap K Kb W.b₂ from WeierstrassCurve.map_b₂ ..,
    show (W.baseChange Kb).b₄ = algebraMap K Kb W.b₄ from WeierstrassCurve.map_b₄ ..,
    show (W.baseChange Kb).b₆ = algebraMap K Kb W.b₆ from WeierstrassCurve.map_b₆ ..,
    show (Leg l).b₆ = 0 by simp [WeierstrassCurve.b₆, Leg, a2]] at hB6
  rw [WeierstrassCurve.variableChange_Δ,
    show (W.baseChange Kb).Δ = algebraMap K Kb W.Δ from WeierstrassCurve.map_Δ ..,
    show (Leg l).Δ = 16 * l ^ 2 * (l - 1) ^ 2 by
      simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        WeierstrassCurve.b₈, Leg, a2]; ring] at hD
  rw [Units.val_inv_eq_inv_val] at hB2 hB4 hB6 hD
  have hu : (Cv.u : Kb) ≠ 0 := Units.ne_zero _
  have hb2 : algebraMap K Kb W.b₂ = -4 * (1 + l) * (Cv.u : Kb) ^ 2 - 12 * Cv.r := by
    field_simp at hB2; linear_combination hB2
  have hb4 : algebraMap K Kb W.b₄ =
      2 * l * (Cv.u : Kb) ^ 4 - Cv.r * algebraMap K Kb W.b₂ - 6 * Cv.r ^ 2 := by
    field_simp at hB4; linear_combination hB4
  have hb6 : algebraMap K Kb W.b₆ = -(2 * Cv.r * algebraMap K Kb W.b₄) -
      Cv.r ^ 2 * algebraMap K Kb W.b₂ - 4 * Cv.r ^ 3 := by
    field_simp at hB6; linear_combination hB6
  have hΔW : algebraMap K Kb W.Δ ≠ 0 :=
    (map_ne_zero (algebraMap K Kb)).mpr W.isUnit_Δ.ne_zero
  have hDne : 16 * l ^ 2 * (l - 1) ^ 2 ≠ 0 := by
    rw [← hD]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hu)) hΔW
  have hl0 : l ≠ 0 := fun h => hDne (by rw [h]; ring)
  have hl1 : l - 1 ≠ 0 := fun h => hDne (by rw [h]; ring)
  have hu2 : (Cv.u : Kb) ^ 2 ≠ 0 := pow_ne_zero _ hu
  have h01 : Cv.r ≠ Cv.r + (Cv.u : Kb) ^ 2 := fun h => hu2 (by linear_combination -h)
  have h02 : Cv.r ≠ Cv.r + (Cv.u : Kb) ^ 2 * l :=
    fun h => mul_ne_zero hu2 hl0 (by linear_combination -h)
  have h12 : Cv.r + (Cv.u : Kb) ^ 2 ≠ Cv.r + (Cv.u : Kb) ^ 2 * l :=
    fun h => mul_ne_zero hu2 hl1 (by linear_combination -h)
  refine ⟨⟨![Cv.r, Cv.r + (Cv.u : Kb) ^ 2, Cv.r + (Cv.u : Kb) ^ 2 * l], (Cv.u : Kb), ?_, ?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i <;> simp [WeierstrassCurve.twoTorsionPolynomial, Cubic.toPoly, map_ofNat]
    · linear_combination hb6 + 2 * (Cv.r - Cv.r) * hb4 + (Cv.r - Cv.r) ^ 2 * hb2
    · linear_combination hb6 + 2 * (Cv.u : Kb) ^ 2 * hb4 + ((Cv.u : Kb) ^ 2) ^ 2 * hb2
    · linear_combination hb6 + 2 * ((Cv.u : Kb) ^ 2 * l) * hb4 + ((Cv.u : Kb) ^ 2 * l) ^ 2 * hb2
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;>
      first | exact hl0 h | exact hl0 h.symm | exact hl1 (sub_eq_zero.mpr h)
  · simp
  · simp [Frame.lam]

end LegFrame

theorem finrank_adjoin_rootSet_le {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E]
    [IsAlgClosed E] (p : F[X]) (hp : p.natDegree ≤ 3) :
    Module.finrank F (IntermediateField.adjoin F (p.rootSet E)) ≤ 6 := by
  have hsplit : (p.map (algebraMap F E)).Splits := IsAlgClosed.splits _
  have : Fact (p.map (algebraMap F E)).Splits := ⟨hsplit⟩
  have : p.IsSplittingField F (IntermediateField.adjoin F (p.rootSet E)) :=
    IntermediateField.adjoin_rootSet_isSplittingField hsplit
  have : Normal F p.SplittingField := Normal.of_isSplittingField p
  have : IsGalois F p.SplittingField := {}
  have h1 : Nat.card p.Gal = Module.finrank F p.SplittingField := IsGalois.card_aut_eq_finrank F _
  have h2 : Module.finrank F (IntermediateField.adjoin F (p.rootSet E)) =
      Module.finrank F p.SplittingField :=
    (IsSplittingField.algEquiv (IntermediateField.adjoin F (p.rootSet E)) p).toLinearEquiv.finrank_eq
  have h3 : Nat.card p.Gal ≤ Nat.card (Equiv.Perm (p.rootSet E)) :=
    Nat.card_le_card_of_injective _ (Gal.galActionHom_injective p E)
  have h4 : Nat.card (p.rootSet E) ≤ 3 := by
    rw [Nat.card_coe_set_eq]
    exact (Polynomial.ncard_rootSet_le _ _).trans hp
  have h5 : Nat.card (Equiv.Perm (p.rootSet E)) ≤ 6 := by
    rw [Nat.card_perm]
    exact (Nat.factorial_le h4).trans (by decide)
  omega

section Main

variable {K : Type} [Field K] [NumberField K]

local notation "Kb" => AlgebraicClosure K

theorem ptAdd : PtAdd := fun K _ _ W _ fr => (IsogenyEstimate.C.frameMapsToLegendre_holds K W fr).2.1

theorem mem_twoTorsionField_of_fixed {W : WeierstrassCurve K} (fr : Frame W) (x : Kb)
    (h : ∀ σ : Kb ≃ₐ[K] Kb, (∀ i, σ (fr.e i) = fr.e i) → σ x = x) : x ∈ TwoTorsionField W := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup (TwoTorsionField W), IntermediateField.mem_fixedField_iff]
  intro σ hσ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  exact h σ (fun j => hσ _ (fr.e_mem j))

theorem sum_fixed {W : WeierstrassCurve K} [W.IsElliptic] {N : ℕ} {T : Pt W} (hS : Setting W N T)
    (fr : Frame W) (σ : Kb ≃ₐ[K] Kb) (he : ∀ i, σ (fr.e i) = fr.e i) (p : Kb[X])
    (hp : p.map (σ : Kb →+* Kb) = p) :
    σ (∑ᶠ Q ∈ Cstar fr.lam (fr.CyclicSubgroupTorsion N T N), p.eval (xc Q)) =
      ∑ᶠ Q ∈ Cstar fr.lam (fr.CyclicSubgroupTorsion N T N), p.eval (xc Q) := by
  have hfin := cstar_cn_finite ptAdd hS fr (dvd_refl N)
  have e1 := AddEquiv.map_finsum_mem (σ : Kb ≃+* Kb).toAddEquiv (fun Q => p.eval (xc Q)) hfin
  refine Eq.trans e1 ?_
  apply finsum_mem_eq_of_bijOn (conj σ (fix_lam fr σ he)) (conj_bijOn_cstar ptAdd hS fr N σ he)
  intro Q _
  rw [xc_conj_eq_map]
  have e2 : (σ : Kb →+* Kb) (p.eval (xc Q)) = (p.map (σ : Kb →+* Kb)).eval ((σ : Kb →+* Kb) (xc Q)) := by
    rw [Polynomial.eval_map, Polynomial.eval₂_hom]
  rw [hp] at e2
  exact e2

theorem existsLatticeOfCyclicSubgroup_aux : IsogenyEstimate.TranscendenceArgument.IsogenyAssembly.ExistsLatticeOfCyclicSubgroup := by
  intro K _ _ W _ N l hleg hst hN
  obtain ⟨T, hT, hσT⟩ := hst
  have hS : Setting W N T := ⟨hN, hT, hσT⟩
  obtain ⟨fr, rfl⟩ := legFrame W l hleg
  have hptInj : Function.Injective (AddMonoidHom.mk' fr.pt (ptAdd K W fr)) :=
    (IsogenyEstimate.C.frameMapsToLegendre_holds K W fr).2.2.1
  have hTLord : addOrderOf (fr.pt T) = N := by
    rw [← hT]; exact addOrderOf_injective (AddMonoidHom.mk' fr.pt (ptAdd K W fr)) hptInj T
  have hCn : fr.CyclicSubgroupTorsion N T N = AddSubgroup.zmultiples (fr.pt T) := by
    simp [Frame.CyclicSubgroupTorsion, Nat.div_self (by omega : 0 < N)]
  have hfmap : ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, σ fr.lam = fr.lam →
      (f fr.lam).map (σ : AlgebraicClosure K →+* AlgebraicClosure K) = f fr.lam := by
    intro σ hl; simp [f, hl]
  have ht1 : t1 fr.lam (fr.CyclicSubgroupTorsion N T N) ∈ TwoTorsionField W := by
    apply mem_twoTorsionField_of_fixed fr
    intro σ he
    exact sum_fixed hS fr σ he _ (by rw [← Polynomial.derivative_map, hfmap σ (fix_lam fr σ he)])
  have ht2 : t2 fr.lam (fr.CyclicSubgroupTorsion N T N) ∈ TwoTorsionField W := by
    have e : t2 fr.lam (fr.CyclicSubgroupTorsion N T N) = ∑ᶠ Q ∈ Cstar fr.lam (fr.CyclicSubgroupTorsion N T N),
        (C 2 * f fr.lam + X * derivative (f fr.lam)).eval (xc Q) := by
      unfold t2; apply finsum_mem_congr rfl; intro Q _; simp
    rw [e]
    apply mem_twoTorsionField_of_fixed fr
    intro σ he
    exact sum_fixed hS fr σ he _ (by
      simp [Polynomial.map_add, Polynomial.map_mul, ← Polynomial.derivative_map,
        hfmap σ (fix_lam fr σ he), map_ofNat])

  set C0 := fr.CyclicSubgroupTorsion N T N with hC0
  have hl : fr.lam ∈ TwoTorsionField W := fr.lamInTwoTorsionField.2
  have hnat : ∀ n : ℕ, ((n : AlgebraicClosure K)) ∈ TwoTorsionField W := fun n => natCast_mem (TwoTorsionField W) n
  have h4 : (4 : AlgebraicClosure K) ∈ TwoTorsionField W := by exact_mod_cast hnat 4
  have h5 : (5 : AlgebraicClosure K) ∈ TwoTorsionField W := by exact_mod_cast hnat 5
  have h7 : (7 : AlgebraicClosure K) ∈ TwoTorsionField W := by exact_mod_cast hnat 7
  have hc2 : a2 fr.lam ∈ TwoTorsionField W := by unfold a2; exact neg_mem (add_mem (one_mem _) hl)
  have hc1 : fr.lam - 5 * t1 fr.lam C0 ∈ TwoTorsionField W := sub_mem hl (mul_mem h5 ht1)
  have hc0 : -4 * a2 fr.lam * t1 fr.lam C0 - 7 * t2 fr.lam C0 ∈ TwoTorsionField W :=
    sub_mem (mul_mem (mul_mem (neg_mem h4) hc2) ht1) (mul_mem h7 ht2)
  let gK : (TwoTorsionField W)[X] := X ^ 3 + C (⟨a2 fr.lam, hc2⟩ : TwoTorsionField W) * X ^ 2 +
    C (⟨fr.lam - 5 * t1 fr.lam C0, hc1⟩ : TwoTorsionField W) * X + C (⟨_, hc0⟩ : TwoTorsionField W)
  have hgK : gK.map (algebraMap (TwoTorsionField W) (AlgebraicClosure K)) = g fr.lam C0 := by
    simp [gK, g]
  have hgKdeg : gK.natDegree = 3 := by simp only [gK]; compute_degree!
  have hgKmon : gK.Monic := by simp only [gK]; monicity!
  have hgK0 : gK ≠ 0 := hgKmon.ne_zero
  set P := g fr.lam C0 with hPdef
  have hPmon : P.Monic := by rw [← hgK]; exact hgKmon.map _
  have hPdeg : P.natDegree = 3 := by rw [← hgK, Polynomial.natDegree_map, hgKdeg]
  have hPsplit : P.Splits := IsAlgClosed.splits _
  have hcard : P.roots.card = 3 := by rw [splits_iff_card_roots.mp hPsplit, hPdeg]
  obtain ⟨a, b, c, habc⟩ := Multiset.card_eq_three.mp hcard
  have hP : P = (X - C a) * ((X - C b) * (X - C c)) := by
    rw [Splits.eq_prod_roots_of_monic hPsplit hPmon, habc]
    simp

  let K1 : IntermediateField (TwoTorsionField W) (AlgebraicClosure K) := IntermediateField.adjoin (TwoTorsionField W) (gK.rootSet (AlgebraicClosure K))
  have hroot : ∀ x : AlgebraicClosure K, P.eval x = 0 → x ∈ K1 := by
    intro x hx
    apply IntermediateField.subset_adjoin
    rw [Polynomial.mem_rootSet]
    refine ⟨hgK0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hgK]
    exact hx
  have ha : a ∈ K1 := hroot a (by rw [hP]; simp)
  have hb : b ∈ K1 := hroot b (by rw [hP]; simp)
  have hc : c ∈ K1 := hroot c (by rw [hP]; simp)
  have hlK1 : fr.lam ∈ K1 := IntermediateField.algebraMap_mem K1 (⟨fr.lam, hl⟩ : TwoTorsionField W)
  have hfd : FiniteDimensional (TwoTorsionField W) K1 := by
    apply IntermediateField.finiteDimensional_adjoin
    intro x hx
    obtain ⟨h0, h1⟩ := Polynomial.mem_rootSet.mp hx
    exact (IsAlgebraic.isIntegral ⟨gK, h0, h1⟩)
  have hfdQ : FiniteDimensional ℚ K1 := Module.Finite.trans (TwoTorsionField W) K1
  have hNF : NumberField K1 :=
    { to_charZero := charZero_of_injective_algebraMap (algebraMap (TwoTorsionField W) K1).injective
      to_finiteDimensional := hfdQ }
  have hdeg : Module.finrank ℚ K1 ≤ 36 * Module.finrank ℚ K := by
    have h1 := Module.finrank_mul_finrank ℚ (TwoTorsionField W) K1
    have h2 := IsogenyEstimate.F.twoTorsionFieldDegreeLe_holds₂ K W
    have h3 := finrank_adjoin_rootSet_le (E := AlgebraicClosure K) gK (le_of_eq hgKdeg)
    rw [← h1]
    calc Module.finrank ℚ (TwoTorsionField W) * Module.finrank (TwoTorsionField W) K1 ≤ (6 * Module.finrank ℚ K) * 6 :=
          Nat.mul_le_mul h2 h3
      _ = 36 * Module.finrank ℚ K := by ring
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) := Algebra.IsAlgebraic.trans ℚ K _
  let ι : AlgebraicClosure K →+* ℂ :=
    (IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := AlgebraicClosure K)).toRingHom
  obtain ⟨m, hminj, hm⟩ := IsogenyEstimate.C.legendre_fieldMap_injective_addHom (AlgebraicClosure K) ℂ ι fr.lam
  have hfinC : Finite C0 := by
    rw [hCn]
    have hfo : IsOfFinAddOrder (fr.pt T) := addOrderOf_pos_iff.mp (by omega)
    exact hfo.finite_zmultiples
  obtain ⟨_, _, _, _, hgmap⟩ := IsogenyEstimate.F.veluDataCommutesFieldMap_holds (AlgebraicClosure K) ℂ ι fr.lam m hm C0
  have hmap : C0.map m = AddSubgroup.zmultiples (m (fr.pt T)) := by
    rw [hCn, AddMonoidHom.map_zmultiples]
  have hmord : addOrderOf (m (fr.pt T)) = N := by
    rw [addOrderOf_injective m hminj, hTLord]
  have hlam := IsogenyEstimate.C.frameParameterNeZeroOne_holds K W fr
  have hl0 : ι fr.lam ≠ 0 := (map_ne_zero ι).mpr hlam.1
  have hl1 : ι fr.lam ≠ 1 := fun h => hlam.2 (ι.injective (h.trans (map_one ι).symm))
  obtain ⟨Λ, hΛN, hΛfc⟩ := latOfPoint (ι fr.lam) hl0 hl1 (m (fr.pt T)) N hN hmord
  refine ⟨ι, Λ, hΛN, K1, inferInstance, hNF, ι.comp (algebraMap K1 (AlgebraicClosure K)),
    ⟨fr.lam, hlK1⟩, ![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩], rfl, ?_, hdeg⟩
  rw [hΛfc, ← hmap, hgmap, ← hPdef, hP]
  simp [Fin.prod_univ_three, Polynomial.map_mul, mul_assoc]

end Main

end

end IsogenyEstimate.TranscendenceArgument.LegendreLatticeField

namespace IsogenyEstimate.TranscendenceArgument

theorem existsLatticeOfCyclicSubgroup_holds : IsogenyEstimate.TranscendenceArgument.IsogenyAssembly.ExistsLatticeOfCyclicSubgroup := LegendreLatticeField.existsLatticeOfCyclicSubgroup_aux

end IsogenyEstimate.TranscendenceArgument
