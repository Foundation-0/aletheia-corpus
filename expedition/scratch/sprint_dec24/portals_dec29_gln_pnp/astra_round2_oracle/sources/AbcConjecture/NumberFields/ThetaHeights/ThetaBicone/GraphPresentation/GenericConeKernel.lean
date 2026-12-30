module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.LinearNoether
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsHeight.PolynomialZeroSetNull
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial MeasureTheory

variable {ι : Type}

private def KernelMeetsTrivially {m : ℕ} [Fintype ι] (C : Set (ι → ℂ)) (c : Fin m → ι → ℂ) :
    Prop :=
  ∀ v ∈ C, (∀ j, ∑ i, c j i * v i = 0) → v = 0

private lemma eval_smul_of_isHomogeneous {σ : Type} {φ : MvPolynomial σ ℂ} {n : ℕ}
    (hφ : φ.IsHomogeneous n) (t : ℂ) (x : σ → ℂ) : eval (t • x) φ = t ^ n * eval x φ := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hdeg : ∑ i ∈ s.support, s i = n := by
    have h := hφ (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdeg]
  ring

private lemma eval_aeval_eq {σ τ : Type} (x : τ → ℂ) (φ : σ → MvPolynomial τ ℂ)
    (q : MvPolynomial σ ℂ) : eval x (aeval φ q) = eval (fun j => eval x (φ j)) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, MvPolynomial.algebraMap_eq, eval_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, aeval_X, eval_X, hp]

private lemma homogeneousComponent_totalDegree_ne_zero {σ : Type} {G : MvPolynomial σ ℂ}
    (hG : G ≠ 0) : homogeneousComponent G.totalDegree G ≠ 0 := by
  intro h0
  obtain ⟨s, hs, hsdeg⟩ := Finset.exists_mem_eq_sup G.support (support_nonempty.mpr hG)
    fun s => s.sum fun _ e => e
  have h := congrArg (fun p : MvPolynomial σ ℂ => p.coeff s) h0
  have hdeg : Finsupp.degree s = G.totalDegree := by
    rw [totalDegree, hsdeg, Finsupp.degree_apply]; rfl
  simp only [coeff_homogeneousComponent, hdeg, ite_true] at h
  exact mem_support_iff.mp hs (by simpa using h)

private lemma smul_mem_leadingFormCone {P : Ideal (MvPolynomial ι ℂ)} {v : ι → ℂ}
    (hv : v ∈ leadingFormCone P) (t : ℂ) : t • v ∈ leadingFormCone P := by
  intro f hf
  rw [eval_smul_of_isHomogeneous (homogeneousComponent_isHomogeneous _ _), hv f hf, mul_zero]

private lemma isClosed_leadingFormCone (P : Ideal (MvPolynomial ι ℂ)) :
    IsClosed (leadingFormCone P) := by
  have : leadingFormCone P =
      ⋂ f ∈ P, {v : ι → ℂ | eval v (homogeneousComponent f.totalDegree f) = 0} := by
    ext v; simp [leadingFormCone]
  rw [this]
  exact isClosed_biInter fun f _ => isClosed_eq (continuous_eval _) continuous_const

private lemma isClosed_setOf_not_kernelMeetsTrivially [Fintype ι] {C : Set (ι → ℂ)}
    (hC : IsClosed C) (hcone : ∀ v ∈ C, ∀ t : ℂ, t • v ∈ C) (m : ℕ) :
    IsClosed {c : Fin m → ι → ℂ | ¬ KernelMeetsTrivially C c} := by
  set K : Set (ι → ℂ) := Metric.sphere 0 1 ∩ C
  have hK : IsCompact K := (isCompact_sphere 0 1).inter_right hC
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hS : IsClosed {p : (Fin m → ι → ℂ) × K | ∀ j, ∑ i, p.1 j i * (p.2 : ι → ℂ) i = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_eq (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp ((continuous_apply j).comp continuous_fst)).mul
        ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))) continuous_const
  have heq : {c : Fin m → ι → ℂ | ¬ KernelMeetsTrivially C c} =
      Prod.fst '' {p : (Fin m → ι → ℂ) × K | ∀ j, ∑ i, p.1 j i * (p.2 : ι → ℂ) i = 0} := by
    ext c
    constructor
    · intro hc
      simp only [Set.mem_ofPred_eq, KernelMeetsTrivially] at hc
      push Not at hc
      obtain ⟨v, hvC, hv0, hvne⟩ := hc
      have hmem : (‖v‖ : ℂ)⁻¹ • v ∈ K := by
        refine ⟨?_, hcone v hvC _⟩
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real, norm_norm]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hvne)
      refine ⟨(c, ⟨_, hmem⟩), fun j => ?_, rfl⟩
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [show (∑ i, c j i * ((‖v‖ : ℂ)⁻¹ * v i)) = (‖v‖ : ℂ)⁻¹ * ∑ i, c j i * v i by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring, hv0 j, mul_zero]
    · rintro ⟨⟨c', w⟩, hw, rfl⟩ hgood
      have h0 := hgood w w.2.2 hw
      have h1 := w.2.1
      rw [h0, mem_sphere_zero_iff_norm, norm_zero] at h1
      exact zero_ne_one h1
  rw [heq]
  exact isClosedMap_fst_of_compactSpace _ hS

private lemma isIntegral_quotient_adjoin [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    (hP : P.IsPrime) {d : ℕ} (coord : Fin d → MvPolynomial ι ℂ)
    (hint : ∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      ∀ x ∈ zeroLocus ℂ P, evalPair E (fun j => eval x (coord j)) (x i) = 0) :
    Algebra.IsIntegral (Algebra.adjoin ℂ (Set.range fun j => Ideal.Quotient.mk P (coord j)))
      (MvPolynomial ι ℂ ⧸ P) := by
  set S := Algebra.adjoin ℂ (Set.range fun j => Ideal.Quotient.mk P (coord j))
  let ψ : MvPolynomial (Fin d) ℂ →ₐ[ℂ] S :=
    aeval fun j => ⟨Ideal.Quotient.mk P (coord j), Algebra.subset_adjoin ⟨j, rfl⟩⟩
  have hcomp : (algebraMap S (MvPolynomial ι ℂ ⧸ P)).comp ψ.toRingHom =
      (Ideal.Quotient.mk P).comp (aeval coord).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun j => ?_)
    · simp [ψ]
      rfl
    · simp [ψ]
  have hX : ∀ i, IsIntegral S (Ideal.Quotient.mk P (X i)) := by
    intro i
    obtain ⟨E, hmon, hE⟩ := hint i
    refine ⟨E.map ψ.toRingHom, hmon.map _, ?_⟩
    rw [Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂, Ideal.Quotient.eq_zero_iff_mem]
    have hrad : vanishingIdeal ℂ (zeroLocus ℂ P) = P := by
      rw [vanishingIdeal_zeroLocus_eq_radical, hP.radical]
    rw [← hrad, mem_vanishingIdeal_iff]
    intro x hx
    change MvPolynomial.eval x _ = 0
    have hx' := hE x hx
    rw [evalPair, Polynomial.eval_map] at hx'
    rw [Polynomial.hom_eval₂, eval_X]
    convert hx' using 2
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun j => ?_)
    · simp
    · simp
  refine ⟨fun a => ?_⟩
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : Ideal.Quotient.mk P (C a) =
        algebraMap S (MvPolynomial ι ℂ ⧸ P) (algebraMap ℂ S a) := rfl
    rw [this]
    exact isIntegral_algebraMap
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp => rw [map_mul]; exact hp.mul (hX i)

private lemma not_algebraicIndependent_of_lt [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    (hP : P.IsPrime) {d : ℕ} (coord : Fin d → MvPolynomial ι ℂ)
    (hint : ∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      ∀ x ∈ zeroLocus ℂ P, evalPair E (fun j => eval x (coord j)) (x i) = 0)
    {m : ℕ} (hm : d < m) (x : Fin m → MvPolynomial ι ℂ ⧸ P) :
    ¬ AlgebraicIndependent ℂ x := by
  intro hx
  have := hP
  set s : Set (MvPolynomial ι ℂ ⧸ P) := Set.range fun j => Ideal.Quotient.mk P (coord j)
  have : Algebra.IsIntegral (Algebra.adjoin ℂ s) (MvPolynomial ι ℂ ⧸ P) :=
    isIntegral_quotient_adjoin hP coord hint
  have : Algebra.IsAlgebraic (Algebra.adjoin ℂ s) (MvPolynomial ι ℂ ⧸ P) := inferInstance
  have h1 := hx.cardinalMk_le_trdeg
  have h2 := Algebra.IsAlgebraic.trdeg_le_cardinalMk ℂ s
  have h3 : Cardinal.mk s ≤ d := by
    calc Cardinal.mk s ≤ Cardinal.mk (Fin d) := Cardinal.mk_range_le
      _ = d := by simp
  have h4 : (m : Cardinal.{0}) ≤ d := by simpa using h1.trans (h2.trans h3)
  exact absurd (by exact_mod_cast h4) (not_le.mpr hm)

private lemma exists_isHomogeneous_vanishing [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    {h : MvPolynomial ι ℂ} {d : ℕ} {𝒢 : GraphData ι d} (hP : P.IsPrime)
    (hpres : 𝒢.IsPresentation P h) {m : ℕ} (hm : d < m) (c : Fin m → ι → ℂ) :
    ∃ (e : ℕ) (f : MvPolynomial (Fin m) ℂ), f ≠ 0 ∧ f.IsHomogeneous e ∧
      ∀ v ∈ leadingFormCone P, eval (fun j => ∑ i, c j i * v i) f = 0 := by
  obtain ⟨G, hGP, hG0⟩ :
      ∃ G : MvPolynomial (Fin m) ℂ, aeval (linearCoord c) G ∈ P ∧ G ≠ 0 := by
    have hnot := not_algebraicIndependent_of_lt hP 𝒢.coord hpres.2.2.2.2.1 hm
      (fun j => Ideal.Quotient.mk P (linearCoord c j))
    rw [algebraicIndependent_iff] at hnot
    push Not at hnot
    obtain ⟨G, hG, hG0⟩ := hnot
    refine ⟨G, ?_, hG0⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hmk := comp_aeval_apply (f := linearCoord c) (Ideal.Quotient.mkₐ ℂ P) G
    simp only [Ideal.Quotient.mkₐ_eq_mk] at hmk
    rw [hmk]
    exact hG
  have hℓ : ∀ j, (linearCoord c j).IsHomogeneous 1 := fun j =>
    IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _
  set e := G.totalDegree
  set F := aeval (linearCoord c) G
  have hjhom : ∀ k, (aeval (linearCoord c) (homogeneousComponent k G)).IsHomogeneous k := by
    intro k
    simpa using (homogeneousComponent_isHomogeneous k G).aeval (linearCoord c) hℓ
  have hF :
      F = ∑ k ∈ Finset.range (e + 1), aeval (linearCoord c) (homogeneousComponent k G) := by
    simp only [F]
    conv_lhs => rw [← sum_homogeneousComponent G]
    rw [map_sum]
  have hcomp :
      ∀ k, homogeneousComponent k F = aeval (linearCoord c) (homogeneousComponent k G) := by
    intro k
    rw [hF, map_sum]
    simp_rw [fun j => homogeneousComponent_of_mem (m := k) (hjhom j)]
    rw [Finset.sum_ite_eq]
    split_ifs with hk
    · rfl
    · rw [homogeneousComponent_eq_zero, map_zero]
      simp only [Finset.mem_range, not_lt] at hk
      omega
  refine ⟨e, homogeneousComponent e G, homogeneousComponent_totalDegree_ne_zero hG0,
    homogeneousComponent_isHomogeneous _ _, fun v hv => ?_⟩
  have heval : ∀ q : MvPolynomial (Fin m) ℂ,
      eval v (aeval (linearCoord c) q) = eval (fun j => ∑ i, c j i * v i) q := by
    intro q
    have hval : (fun j => eval v (linearCoord c j)) = fun j => ∑ i, c j i * v i := by
      funext j
      simp [linearCoord]
    rw [eval_aeval_eq, hval]
  rw [← heval]
  by_cases hzero : aeval (linearCoord c) (homogeneousComponent e G) = 0
  · rw [hzero, map_zero]
  have hdeg : F.totalDegree = e := by
    apply le_antisymm
    · rw [hF]
      refine totalDegree_finsetSum_le fun k hk => ?_
      simp only [Finset.mem_range] at hk
      exact (hjhom k).totalDegree_le.trans (by omega)
    · by_contra hlt
      push Not at hlt
      apply hzero
      rw [← hcomp e]
      exact homogeneousComponent_eq_zero _ _ hlt
  have := hv F hGP
  rwa [hdeg, hcomp] at this

private lemma volume_zeroSet_eq_zero {κ : Type} [Fintype κ] (Q : MvPolynomial κ ℂ) (hQ : Q ≠ 0) :
    volume {z : κ → ℂ | eval z Q = 0} = 0 := by
  set e := Fintype.equivFin κ
  have hQ' : rename e Q ≠ 0 := fun h =>
    hQ (rename_injective _ e.injective (h.trans (map_zero _).symm))
  have hpre : {z : κ → ℂ | eval z Q = 0} =
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card κ) => ℂ) e) ⁻¹'
        {w | eval w (rename e Q) = 0} := by
    ext z
    have hz : (MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card κ) => ℂ) e z) ∘ e = z := by
      funext a
      exact Equiv.piCongrLeft_apply_apply (fun _ : Fin (Fintype.card κ) => ℂ) e z a
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, eval_rename, hz]
  rw [hpre, (volume_measurePreserving_piCongrLeft (fun _ => ℂ) e).measure_preimage_equiv]
  exact polynomialZeroSetNull_holds _ _ hQ'

private lemma measurePreserving_curry_symm (m n : Type) [Fintype m] [Fintype n] :
    MeasurePreserving (MeasurableEquiv.curry m n ℂ).symm volume volume := by
  refine ⟨(MeasurableEquiv.curry m n ℂ).symm.measurable, ?_⟩
  refine (Measure.pi_eq fun s _ => ?_).symm
  rw [MeasurableEquiv.map_apply]
  have hbox : (MeasurableEquiv.curry m n ℂ).symm ⁻¹' Set.univ.pi s =
      Set.univ.pi fun k => Set.univ.pi fun i => s (k, i) := by
    ext c
    simp [MeasurableEquiv.coe_curry_symm]
  rw [hbox, volume_pi_pi]
  simp_rw [volume_pi_pi]
  rw [Fintype.prod_prod_type]

private lemma ae_kernel_eq_bot_square {ι : Type} [Fintype ι] :
    ∀ᵐ c : Fin (Fintype.card ι) → ι → ℂ, ∀ v : ι → ℂ, (∀ j, ∑ i, c j i * v i = 0) → v = 0 := by
  classical
  set e := Fintype.equivFin ι
  let Q : MvPolynomial (Fin (Fintype.card ι) × ι) ℂ := (Matrix.of fun k l => X (k, e.symm l)).det
  have heval : ∀ z : Fin (Fintype.card ι) × ι → ℂ,
      eval z Q = (Matrix.of fun k l => z (k, e.symm l)).det := by
    intro z
    rw [RingHom.map_det]
    congr 1
    ext k l
    simp
  have hQ : Q ≠ 0 := by
    intro h
    have h0 := heval (fun p => if e p.2 = p.1 then 1 else 0)
    have h1 : (Matrix.of fun k l => (fun p : Fin (Fintype.card ι) × ι =>
        if e p.2 = p.1 then (1 : ℂ) else 0) (k, e.symm l)) = 1 := by
      ext k l
      simp [Matrix.one_apply, eq_comm]
    rw [h, map_zero, h1, Matrix.det_one] at h0
    exact zero_ne_one h0
  have hnull : volume {c : Fin (Fintype.card ι) → ι → ℂ | eval (Function.uncurry c) Q = 0} = 0 := by
    have := (measurePreserving_curry_symm (Fin (Fintype.card ι)) ι).measure_preimage_equiv
      {z | eval z Q = 0}
    rw [volume_zeroSet_eq_zero Q hQ] at this
    exact this
  rw [ae_iff]
  refine measure_mono_null (fun c hc => ?_) hnull
  simp only [Set.mem_ofPred_eq] at hc ⊢
  push Not at hc
  obtain ⟨v, hv, hv0⟩ := hc
  rw [heval, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨v ∘ e.symm, fun h => hv0 (funext fun i => ?_), funext fun k => ?_⟩
  · simpa using congrFun h (e i)
  · simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Function.comp_apply,
      Function.uncurry_apply_pair, Pi.zero_apply]
    rw [Equiv.sum_comp e.symm (fun i => c k i * v i)]
    exact hv k


private lemma volume_setOf_eval_snoc_eq_zero {m e : ℕ} {f : MvPolynomial (Fin (m + 1)) ℂ}
    (hf : f ≠ 0) (hfh : f.IsHomogeneous e) :
    volume {β : Fin m → ℂ | eval (Fin.snoc β 1 : Fin (m + 1) → ℂ) f = 0} = 0 := by
  set g : MvPolynomial (Fin m) ℂ :=
    aeval (Fin.snoc (fun j => X j) 1 : Fin (m + 1) → MvPolynomial (Fin m) ℂ) f
  have hg : ∀ β : Fin m → ℂ, eval β g = eval (Fin.snoc β 1 : Fin (m + 1) → ℂ) f := by
    intro β
    have hval : (fun j => eval β
        ((Fin.snoc (fun j => X j) 1 : Fin (m + 1) → MvPolynomial (Fin m) ℂ) j)) =
        (Fin.snoc β 1 : Fin (m + 1) → ℂ) := by
      funext j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp
      · simp
    rw [eval_aeval_eq, hval]
  have hg0 : g ≠ 0 := by
    intro hg0
    apply hf
    have hXf : (X (Fin.last m) * f : MvPolynomial (Fin (m + 1)) ℂ) = 0 := by
      apply MvPolynomial.funext
      intro y
      rw [map_mul, eval_X, map_zero]
      by_cases ht : y (Fin.last m) = 0
      · rw [ht, zero_mul]
      · have hy : y = y (Fin.last m) •
            (Fin.snoc (fun j => y (Fin.castSucc j) / y (Fin.last m)) 1 : Fin (m + 1) → ℂ) := by
          funext j
          refine Fin.lastCases ?_ (fun j => ?_) j
          · simp
          · simp only [Pi.smul_apply, Fin.snoc_castSucc, smul_eq_mul]
            field_simp
        have hy0 : eval y f = 0 := by
          rw [hy, eval_smul_of_isHomogeneous hfh, ← hg, hg0, map_zero, mul_zero]
        rw [hy0, mul_zero]
    exact (mul_eq_zero.mp hXf).resolve_left (X_ne_zero _)
  have hset : {β : Fin m → ℂ | eval (Fin.snoc β 1 : Fin (m + 1) → ℂ) f = 0} =
      {β | eval β g = 0} := by
    ext β
    simp only [Set.mem_ofPred_eq, hg]
  rw [hset]
  exact polynomialZeroSetNull_holds m g hg0

private lemma ae_kernelMeetsTrivially_of_succ [Fintype ι] {C : Set (ι → ℂ)} (hC : IsClosed C)
    (hcone : ∀ v ∈ C, ∀ t : ℂ, t • v ∈ C) {m : ℕ}
    (hkey : ∀ c : Fin (m + 1) → ι → ℂ, ∃ (e : ℕ) (f : MvPolynomial (Fin (m + 1)) ℂ), f ≠ 0 ∧
      f.IsHomogeneous e ∧ ∀ v ∈ C, eval (fun j => ∑ i, c j i * v i) f = 0)
    (hae : ∀ᵐ c : Fin (m + 1) → ι → ℂ, KernelMeetsTrivially C c) :
    ∀ᵐ c : Fin m → ι → ℂ, KernelMeetsTrivially C c := by
  set B := {c : Fin m → ι → ℂ | ¬ KernelMeetsTrivially C c}
  have hBc : IsClosed B := isClosed_setOf_not_kernelMeetsTrivially hC hcone m
  let shift : (ι → ℂ) × (Fin m → ℂ) → Fin m → ι → ℂ := fun q j i => -(q.2 j * q.1 i)
  have hshift : Continuous shift := by
    refine continuous_pi fun j => continuous_pi fun i => ?_
    exact (((continuous_apply j).comp continuous_snd).mul
      ((continuous_apply i).comp continuous_fst)).neg
  set T : Set (((ι → ℂ) × (Fin m → ι → ℂ)) × (Fin m → ℂ)) :=
    {p | p.1.2 + shift (p.1.1, p.2) ∈ B}
  have hTc : IsClosed T := hBc.preimage ((continuous_snd.comp continuous_fst).add
    (hshift.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))
  set E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ι → ℂ) (Fin.last m)
  have hE : MeasurePreserving E volume
      ((volume : Measure (ι → ℂ)).prod (volume : Measure (Fin m → ι → ℂ))) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ι → ℂ) (Fin.last m)
  have hae' : ∀ᵐ x ∂((volume : Measure (ι → ℂ)).prod (volume : Measure (Fin m → ι → ℂ))),
      KernelMeetsTrivially C (E.symm x) :=
    (MeasurePreserving.symm E hE).quasiMeasurePreserving.ae hae
  have hT0 : ((volume : Measure (ι → ℂ)).prod (volume : Measure (Fin m → ι → ℂ))).prod
      (volume : Measure (Fin m → ℂ)) T = 0 := by
    rw [Measure.measure_prod_null hTc.measurableSet]
    filter_upwards [hae'] with x hx
    obtain ⟨r, c'⟩ := x
    set cfull := E.symm (r, c')
    have hlast : cfull (Fin.last m) = r := by
      simp [cfull, E, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hcast : ∀ k, cfull (Fin.castSucc k) = c' k := by
      intro k
      simp [cfull, E, MeasurableEquiv.piFinSuccAbove_symm_apply]
    obtain ⟨e, f, hf0, hfh, hfv⟩ := hkey cfull
    refine measure_mono_null (fun β hβ => ?_) (volume_setOf_eval_snoc_eq_zero hf0 hfh)
    simp only [Set.mem_preimage, T, B, Set.mem_ofPred_eq, KernelMeetsTrivially] at hβ
    push Not at hβ
    obtain ⟨v, hvC, hv0, hvne⟩ := hβ
    set s := ∑ i, r i * v i
    have hsum : ∀ j, ∑ i, c' j i * v i = β j * s := by
      intro j
      rw [← sub_eq_zero, ← hv0 j, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.add_apply, shift]
      ring
    by_cases hs : s = 0
    · exfalso
      refine hvne (hx v hvC fun j => ?_)
      refine Fin.lastCases ?_ (fun k => ?_) j
      · rw [hlast]; exact hs
      · rw [hcast, hsum, hs, mul_zero]
    · have hw := hcone v hvC s⁻¹
      have himage :
          (fun j => ∑ i, cfull j i * (s⁻¹ • v) i) = (Fin.snoc β 1 : Fin (m + 1) → ℂ) := by
        have exists_pow_mul_mem₂ : ∀ y : ι → ℂ, ∑ i, y i * (s⁻¹ • v) i = s⁻¹ * ∑ i, y i * v i := by
          intro y
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
        funext j
        refine Fin.lastCases ?_ (fun k => ?_) j
        · rw [exists_pow_mul_mem₂, hlast, Fin.snoc_last]
          exact inv_mul_cancel₀ hs
        · rw [exists_pow_mul_mem₂, hcast, hsum, Fin.snoc_castSucc]
          field_simp
      have := hfv _ hw
      rw [himage] at this
      exact this
  set T' : Set (((ι → ℂ) × (Fin m → ℂ)) × (Fin m → ι → ℂ)) := {q | q.2 + shift q.1 ∈ B}
  have hT'c : IsClosed T' := hBc.preimage (continuous_snd.add (hshift.comp continuous_fst))
  have hA : MeasurePreserving (MeasurableEquiv.prodAssoc :
      ((ι → ℂ) × (Fin m → ι → ℂ)) × (Fin m → ℂ) ≃ᵐ (ι → ℂ) × (Fin m → ι → ℂ) × (Fin m → ℂ))
      (((volume : Measure (ι → ℂ)).prod (volume : Measure (Fin m → ι → ℂ))).prod volume)
      ((volume : Measure (ι → ℂ)).prod ((volume : Measure (Fin m → ι → ℂ)).prod volume)) :=
    ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩
  have hA' : MeasurePreserving (MeasurableEquiv.prodAssoc :
      ((ι → ℂ) × (Fin m → ℂ)) × (Fin m → ι → ℂ) ≃ᵐ (ι → ℂ) × (Fin m → ℂ) × (Fin m → ι → ℂ))
      (((volume : Measure (ι → ℂ)).prod (volume : Measure (Fin m → ℂ))).prod volume)
      ((volume : Measure (ι → ℂ)).prod ((volume : Measure (Fin m → ℂ)).prod volume)) :=
    ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩
  have hS : MeasurePreserving (Prod.map id Prod.swap :
      (ι → ℂ) × (Fin m → ι → ℂ) × (Fin m → ℂ) → (ι → ℂ) × (Fin m → ℂ) × (Fin m → ι → ℂ))
      ((volume : Measure (ι → ℂ)).prod ((volume : Measure (Fin m → ι → ℂ)).prod volume))
      ((volume : Measure (ι → ℂ)).prod ((volume : Measure (Fin m → ℂ)).prod volume)) :=
    (MeasurePreserving.id _).prod Measure.measurePreserving_swap
  have hφ := (MeasurePreserving.symm _ hA').comp (hS.comp hA)
  have hpre : (⇑MeasurableEquiv.prodAssoc.symm ∘ Prod.map id Prod.swap ∘ ⇑MeasurableEquiv.prodAssoc)
      ⁻¹' T' = T := by
    ext ⟨⟨r, c'⟩, β⟩
    rfl
  have hT'0 : ((volume : Measure (ι → ℂ)).prod (volume : Measure (Fin m → ℂ))).prod
      (volume : Measure (Fin m → ι → ℂ)) T' = 0 := by
    rw [← hφ.measure_preimage hT'c.measurableSet.nullMeasurableSet, hpre, hT0]
  have hsec := Measure.measure_ae_null_of_prod_null hT'0
  have hB0 : ∀ᵐ x ∂((volume : Measure (ι → ℂ)).prod (volume : Measure (Fin m → ℂ))),
      volume B = 0 := by
    filter_upwards [hsec] with x hx
    have hx' : volume ((fun c' => c' + shift x) ⁻¹' B) = 0 := hx
    rwa [measure_preimage_add_right] at hx'
  have hne : ((volume : Measure (ι → ℂ)).prod (volume : Measure (Fin m → ℂ))) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun μ : Measure ((ι → ℂ) × (Fin m → ℂ)) => μ Set.univ) h0
    simp only [Measure.coe_zero, Pi.zero_apply] at h1
    rw [← Set.univ_prod_univ, Measure.prod_prod] at h1
    exact mul_ne_zero (Measure.measure_univ_ne_zero.mpr (NeZero.ne _))
      (Measure.measure_univ_ne_zero.mpr (NeZero.ne _)) h1
  have : (ae ((volume : Measure (ι → ℂ)).prod (volume : Measure (Fin m → ℂ)))).NeBot :=
    ae_neBot.mpr hne
  obtain ⟨_, hB⟩ := hB0.exists
  rw [ae_iff]
  exact hB

private lemma ae_kernelMeetsTrivially_square [Fintype ι] (C : Set (ι → ℂ)) :
    ∀ᵐ c : Fin (Fintype.card ι) → ι → ℂ, KernelMeetsTrivially C c := by
  filter_upwards [ae_kernel_eq_bot_square] with c hc v _ hv using hc v hv

private lemma le_card_of_isPresentation [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    {h : MvPolynomial ι ℂ} {d : ℕ} {𝒢 : GraphData ι d} (hP : P.IsPrime)
    (hpres : 𝒢.IsPresentation P h) : d ≤ Fintype.card ι := by
  by_contra hlt
  push Not at hlt
  set e := Fintype.equivFin ι
  refine not_algebraicIndependent_of_lt hP (fun k => X (e.symm k)) (fun i => ?_) hlt
    (fun j => Ideal.Quotient.mk P (𝒢.coord j)) ?_
  · refine ⟨Polynomial.X - Polynomial.C (X (e i)), Polynomial.monic_X_sub_C _, fun x _ => ?_⟩
    simp [evalPair]
  · rw [algebraicIndependent_iff]
    intro R hR
    by_contra hR0
    apply hpres.2.2.2.1 R hR0
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hmk := comp_aeval_apply (f := 𝒢.coord) (Ideal.Quotient.mkₐ ℂ P) R
    simp only [Ideal.Quotient.mkₐ_eq_mk] at hmk
    rw [hmk]
    exact hR

public theorem coneKernelGeneric_holds : ConeKernelGeneric := by
  intro ι _ P h d 𝒢 hP hpres
  have hC := isClosed_leadingFormCone P
  have hcone : ∀ v ∈ leadingFormCone P, ∀ t : ℂ, t • v ∈ leadingFormCone P :=
    fun v hv t => smul_mem_leadingFormCone hv t
  have hdn := le_card_of_isPresentation hP hpres
  have key : ∀ k, k ≤ Fintype.card ι - d →
      ∀ᵐ c : Fin (Fintype.card ι - k) → ι → ℂ, KernelMeetsTrivially (leadingFormCone P) c := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.sub_zero]
      exact ae_kernelMeetsTrivially_square _
    | succ k ih =>
      intro hk
      have h1 : Fintype.card ι - k = (Fintype.card ι - (k + 1)) + 1 := by omega
      have h2 := ih (by omega)
      rw [h1] at h2
      exact ae_kernelMeetsTrivially_of_succ hC hcone
        (fun c => exists_isHomogeneous_vanishing hP hpres (by omega) c) h2
  have h3 := key (Fintype.card ι - d) le_rfl
  rw [show Fintype.card ι - (Fintype.card ι - d) = d by omega] at h3
  exact h3

end AbcNumberFields.ThetaHeights
