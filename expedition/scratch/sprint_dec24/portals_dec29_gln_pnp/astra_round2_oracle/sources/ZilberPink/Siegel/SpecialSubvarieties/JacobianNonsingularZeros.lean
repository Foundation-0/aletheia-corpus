import Mathlib
import ZilberPink.Siegel.ModularFormStatements
import ZilberPink.Siegel.AuxiliaryStatements
set_option autoImplicit false

open MvPolynomial

private theorem derivation_aeval_eq_sum {E K M : Type} [CommRing E] [CommRing K] [Algebra E K]
    [AddCommGroup M] [Module K M] [Module E M] [IsScalarTower E K M] (D : Derivation E K M)
    {n : ℕ} (t : Fin n → K) (P : MvPolynomial (Fin n) E) :
    D (aeval t P) = ∑ j, aeval t (pderiv j P) • D (t j) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, pderiv_X, map_add, smul_eq_mul,
      add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul, Pi.single_apply]
    simp

theorem SiegelZilberPink.WeaklySpecialDomains.jacobianCriterionAlgebraic_holds : SiegelZilberPink.JacobianCriterionAlgebraic := by
  intro E Ω _ _ _ _ n s P hP hJ i
  set K := IntermediateField.adjoin E (Set.range s)
  have hsK : ∀ j, s j ∈ K := fun j => IntermediateField.subset_adjoin E _ (Set.mem_range_self j)
  let t : Fin n → K := fun j => ⟨s j, hsK j⟩
  have hval : ∀ Q : MvPolynomial (Fin n) E, ((aeval t Q : K) : Ω) = aeval s Q := by
    intro Q
    exact comp_aeval_apply t K.val Q
  have hPt : ∀ i, aeval t (P i) = 0 := fun i => Subtype.ext (by simpa [hval] using hP i)
  set A : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => aeval t (pderiv j (P i)) with hA
  have hdet : A.det ≠ 0 := by
    intro h
    apply hJ
    have hmap := RingHom.map_det (algebraMap K Ω) A
    rw [h, map_zero] at hmap
    rw [hmap]
    congr 1
    ext i j
    exact (hval _).symm
  have hgen : ∀ j, KaehlerDifferential.D E K (t j) = 0 := by
    intro k
    have hrow : ∀ i, ∑ j, A i j • KaehlerDifferential.D E K (t j) = 0 := by
      intro i
      have := derivation_aeval_eq_sum (KaehlerDifferential.D E K) t (P i)
      rw [hPt i, map_zero] at this
      simpa [hA] using this.symm
    have : A.det • KaehlerDifferential.D E K (t k) = 0 := by
      calc A.det • KaehlerDifferential.D E K (t k)
          = ∑ j, (A.adjugate * A) k j • KaehlerDifferential.D E K (t j) := by
            simp [Matrix.adjugate_mul, Matrix.one_apply]
        _ = 0 := by
            simp only [Matrix.mul_apply, Finset.sum_smul, mul_smul]
            rw [Finset.sum_comm]
            simp [← Finset.smul_sum, hrow]
    exact (smul_eq_zero.mp this).resolve_left hdet
  have hall : ∀ x : K, KaehlerDifferential.D E K x = 0 := by
    rintro ⟨x, hx⟩
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact hgen j
    | algebraMap a => exact (KaehlerDifferential.D E K).map_algebraMap a
    | add x y hx hy ihx ihy =>
      have := congrArg₂ (· + ·) ihx ihy
      simpa [← map_add] using this
    | inv x hx ih =>
      have := (KaehlerDifferential.D E K).leibniz_inv ⟨x, hx⟩
      rw [ih, smul_zero] at this
      exact this
    | mul x y hx hy ihx ihy =>
      have := (KaehlerDifferential.D E K).leibniz ⟨x, hx⟩ ⟨y, hy⟩
      rw [ihx, ihy, smul_zero, smul_zero, add_zero] at this
      exact this
  have hsub : Subsingleton Ω[K⁄E] := by
    refine ⟨fun a b => ?_⟩
    have htop := KaehlerDifferential.span_range_derivation E K
    have hbot : Submodule.span K (Set.range (KaehlerDifferential.D E K)) = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro _ ⟨x, rfl⟩
      exact hall x
    have ha : a ∈ (⊥ : Submodule K Ω[K⁄E]) := hbot ▸ htop ▸ Submodule.mem_top
    have hb : b ∈ (⊥ : Submodule K Ω[K⁄E]) := hbot ▸ htop ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at ha hb
    rw [ha, hb]
  have : Algebra.FormallyUnramified E K := ⟨hsub⟩
  have : Algebra.EssFiniteType E K :=
    IntermediateField.essFiniteType_iff.mpr (IntermediateField.fg_adjoin_of_finite (Set.finite_range s))
  have : Algebra.IsSeparable E K := Algebra.FormallyUnramified.isSeparable E K
  have halg : IsAlgebraic E (t i) := Algebra.IsAlgebraic.isAlgebraic (t i)
  exact (IntermediateField.isAlgebraic_iff).mp halg
