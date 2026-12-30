module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Jets
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Jets.NormalOrderLemmas

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four
open MvPolynomial WittJetsTheory AbcFoundations.WittJets.WittPolynomials AbcNumberFields.SharpDiscriminant.Aux AbcNumberFields.SharpDiscriminant.Forms AbcNumberFields.V.EffectiveHeightInequalities
open AbcNumberFields.SharpDiscriminant.Rat (Jet wittEval)
open AbcNumberFields.SharpDiscriminant.Core (Eqn)
open AbcNumberFields.V.Four.NormalOrderAux

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
private theorem mem_aboveIdeal_iff {κ S : Type} [CommRing S] {t : ℕ} {P : O S fun _ : κ => m + 1} :
    P ∈ aboveIdeal p m κ S t ↔ Above p m t P :=
  Iff.rfl

omit [Fact p.Prime] in
private theorem scaleRight_rename {μ ν Ω : Type} [Field Ω] (q : O Ω fun _ : μ => m + 1) :
    scaleRight p m μ ν Ω (rename (varInl (m := m) (ν := ν)) q) =
      Polynomial.C (rename (varInl (m := m) (ν := ν)) q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [scaleRight]
  | add q r hq hr => simp only [map_add, hq, hr]
  | mul_X q v hq =>
    rw [map_mul, map_mul, hq, rename_X, map_mul]
    congr 1
    rw [scaleRight, aeval_X]
    simp [varInl]

private theorem map_scaleRight_uni {μ ν Ω : Type} [Field Ω] (k : ν) :
    WittVector.map (scaleRight p m μ ν Ω).toRingHom
        (AbcFoundations.WittJets.WittPolynomials.uni p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k)) =
      WittVector.teichmuller p Polynomial.X *
        WittVector.map Polynomial.C
          (AbcFoundations.WittJets.WittPolynomials.uni p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k)) := by
  ext n
  rw [WittJetsTheory.teich_mul_coeff, WittVector.map_coeff, WittVector.map_coeff]
  simp only [AbcFoundations.WittJets.WittPolynomials.uni, WittVector.coeff_mk]
  split_ifs with h
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, scaleRight]
    erw [aeval_X]
    rfl
  · simp

private theorem map_comp_map {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B)
    (g : B →+* C) :
    (WittVector.map (p := p) g).comp (WittVector.map f) = WittVector.map (g.comp f) := by
  ext w n
  simp [WittVector.map_coeff]

private theorem map_wittEval {K ι A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A]
    [Algebra K B] (φ : A →+* B) (hφ : φ.comp (algebraMap K A) = algebraMap K B) (z : Pt p ι A)
    (f : MvPolynomial ι (WittVector p K)) :
    WittVector.map φ (wittEval p K z f) = wittEval p K (fun l => WittVector.map φ (z l)) f := by
  simp only [wittEval, coe_eval₂Hom]
  rw [eval₂_comp_left, map_comp_map, hφ]
  rfl


omit [Fact p.Prime] in
private theorem scaleRight_monomial {μ ν Ω : Type} [Field Ω] (b : Mon fun _ : μ ⊕ ν => m + 1)
    (c : Ω) :
    scaleRight p m μ ν Ω (monomial b c) = Polynomial.monomial (rightDeg p m b) (monomial b c) := by
  classical
  rw [scaleRight, aeval_monomial, monomial_eq, rightDeg, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, smul_eq_mul]
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_prod]
  simp only [map_pow, Polynomial.algebraMap_apply, algebraMap_eq]
  rw [Finset.sum_congr rfl fun i _ => mul_comm _ _]
  ring

omit [Fact p.Prime] in
private theorem coeff_coeff_scaleRight {μ ν Ω : Type} [Field Ω] (P : O Ω fun _ : μ ⊕ ν => m + 1)
    (k : ℕ)
    (a : Mon fun _ : μ ⊕ ν => m + 1) :
    ((scaleRight p m μ ν Ω P).coeff k).coeff a = if rightDeg p m a = k then P.coeff a else 0 := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial b c =>
    rw [scaleRight_monomial, Polynomial.coeff_monomial, coeff_monomial]
    by_cases hab : b = a
    · subst hab
      by_cases hk : rightDeg p m b = k <;> simp [hk]
    · split_ifs <;> simp_all
  | add P P' hP hP' =>
    simp only [map_add, Polynomial.coeff_add] at hP hP' ⊢
    split_ifs with hk <;> simp_all

private theorem coeff_mem_highIdeal {K μ ν ι Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Fintype ν]
    (f : MvPolynomial ι (WittVector p K)) (x₀ : Pt p ι (O Ω fun _ : μ => m + 1)) (c' : ι → ν → Ω)
    (t j : ℕ) (hj : j ≤ m) (hx₀ : ∀ r ≤ m, Above p m t ((wittEval p K x₀ f).coeff r)) :
    (wittEval p K (fun l => WittVector.map (rename (varInl (m := m) (ν := ν))).toRingHom (x₀ l) +
      ∑ k : ν, WittVector.teichmuller p (C (c' l k)) *
        uni p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k)) f).coeff j ∈
      highIdeal p m μ ν Ω t (p ^ j) := by
  classical
  set R := O Ω fun _ : μ ⊕ ν => m + 1
  set ren : (O Ω fun _ : μ => m + 1) →ₐ[Ω] R := rename (varInl (m := m) (ν := ν))
  set x₁ : Pt p ι R := fun l => WittVector.map ren.toRingHom (x₀ l) with hx₁
  set y : Pt p ι R := fun l => ∑ k : ν, WittVector.teichmuller p (C (c' l k)) *
    uni p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k) with hy
  have hΦK : (scaleRight p m μ ν Ω).toRingHom.comp (algebraMap K R) =
      algebraMap K (Polynomial R) := by
    refine RingHom.ext fun a => ?_
    change scaleRight p m μ ν Ω (algebraMap K R a) = _
    rw [IsScalarTower.algebraMap_apply K Ω R, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
  have hCK : (Polynomial.C : R →+* Polynomial R).comp (algebraMap K R) =
      algebraMap K (Polynomial R) := by
    ext a
    simp [Polynomial.algebraMap_apply]
  have hRK : ren.toRingHom.comp (algebraMap K (O Ω fun _ : μ => m + 1)) = algebraMap K R := by
    ext a
    simp [ren, IsScalarTower.algebraMap_apply K Ω R]
  have hpt : (fun l => WittVector.map (scaleRight p m μ ν Ω).toRingHom (x₁ l + y l)) =
      (fun l => WittVector.map Polynomial.C (x₁ l)) +
        fun l => WittVector.teichmuller p Polynomial.X * WittVector.map Polynomial.C (y l) := by
    funext l
    rw [map_add, Pi.add_apply]
    congr 1
    · refine WittVector.ext fun n => ?_
      simp only [x₁, WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact scaleRight_rename _
    · simp only [y, map_sum, map_mul, WittVector.map_teichmuller, map_scaleRight_uni,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hc : (scaleRight p m μ ν Ω).toRingHom (C (c' l k)) = Polynomial.C (C (c' l k)) := by
        simp [scaleRight, Polynomial.algebraMap_apply]
      rw [hc, mul_left_comm]
  set A : WittVector p (Polynomial R) :=
    eval₂ (WittVector.map (algebraMap K (Polynomial R)))
      (fun l => WittVector.map Polynomial.C (x₁ l)) f
  set B : WittVector p (Polynomial R) :=
    WittVector.map (scaleRight p m μ ν Ω).toRingHom (wittEval p K (x₁ + y) f)
  have hB : B = eval₂ (WittVector.map (algebraMap K (Polynomial R)))
      ((fun l => WittVector.map Polynomial.C (x₁ l)) +
        fun l => WittVector.teichmuller p Polynomial.X * WittVector.map Polynomial.C (y l)) f := by
    simp only [B]
    rw [map_wittEval _ hΦK, ← hpt]
    rfl
  have hdiff : B - A ∈ Ideal.span {WittVector.teichmuller p (Polynomial.X : Polynomial R)} := by
    rw [hB]
    exact eval₂_add_sub_mem _ _ _ _
      (fun l => Ideal.mem_span_singleton'.2 ⟨_, mul_comm _ _⟩) f
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.1 hdiff
  have hA : A = WittVector.map Polynomial.C
      (WittVector.map ren.toRingHom (wittEval p K x₀ f)) := by
    rw [map_wittEval _ hRK, map_wittEval _ hCK]
    rfl
  set I := Ideal.map (Polynomial.C : R →+* Polynomial R) (aboveIdeal p m (μ ⊕ ν) Ω t)
  have hAq : ∀ r ≤ j, (WittVector.map (Ideal.Quotient.mk I) A).coeff r = 0 := by
    intro r hr
    rw [hA, WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem _ (mem_aboveIdeal_iff.2 (above_rename (hx₀ r (hr.trans hj))))
  have hBq : Ideal.Quotient.mk I (B.coeff j) =
      Ideal.Quotient.mk I (Polynomial.X ^ p ^ j * g.coeff j) := by
    have hBA : B = A + WittVector.teichmuller p Polynomial.X * g := by
      rw [mul_comm, hg]; ring
    rw [← WittVector.map_coeff, hBA, map_add, coeff_add_of_coeff_eq_zero _ _ _ hAq,
      WittVector.map_coeff, WittJetsTheory.teich_mul_coeff]
  have hmem : B.coeff j - Polynomial.X ^ p ^ j * g.coeff j ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hBq, sub_self]
  have hBP : B.coeff j = scaleRight p m μ ν Ω ((wittEval p K (x₁ + y) f).coeff j) := by
    simp only [B, WittVector.map_coeff]
    rfl
  rw [mem_highIdeal_iff]
  intro a ha
  rcases le_or_gt (p ^ j) (rightDeg p m a) with hle | hlt
  · exact Or.inl hle
  right
  have hc := coeff_coeff_scaleRight (p := p) ((wittEval p K (x₁ + y) f).coeff j) (rightDeg p m a) a
  simp only [ite_true] at hc
  have hk : (scaleRight p m μ ν Ω ((wittEval p K (x₁ + y) f).coeff j)).coeff (rightDeg p m a) =
      (B.coeff j - Polynomial.X ^ p ^ j * g.coeff j).coeff (rightDeg p m a) := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', hBP]
    simp [not_le.2 hlt]
  have hab : Above p m t ((B.coeff j - Polynomial.X ^ p ^ j * g.coeff j).coeff (rightDeg p m a)) :=
    mem_aboveIdeal_iff.1 (Ideal.mem_map_C_iff.1 hmem _)
  refine hab a ?_
  rw [mem_support_iff, ← hk, hc]
  exact mem_support_iff.1 ha


private theorem aeval_map_constantCoeff {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
    (x : Pt p ι Ω) (P : MvPolynomial ι (WittVector p K)) :
    aeval (fun l => (x l).coeff 0)
        ((P.map (WittVector.map (algebraMap K Ω))).map WittVector.constantCoeff) =
      (wittEval p K x P).coeff 0 := by
  rw [aeval_def, eval₂_map, eval₂_map, ← WittVector.constantCoeff_apply, wittEval, coe_eval₂Hom,
    eval₂_comp_left, Algebra.algebraMap_self, RingHom.id_comp]
  rfl

private theorem etaleAt_of_jacobian {K Ω σ ν : Type} [Field K] [Field Ω] [Algebra K Ω] [Fintype σ]
    [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : Pt p (σ ⊕ ν) Ω) (h0 : ∀ i, (wittEval p K x (ρ i)).coeff 0 = 0)
    (hJ : (wittEval p K x (jacobian ρ)).coeff 0 ≠ 0) :
    EtaleAt (Finset.univ.map Function.Embedding.inl)
      (fun i => (squareUp (Ω := Ω) ρ i).map WittVector.constantCoeff) fun l => (x l).coeff 0 := by
  refine ⟨fun i hi => ?_, fun v hv hsum => ?_⟩
  · cases i with
    | inl s => exact absurd (by simp) hi
    | inr i => simpa [squareUp, aeval_map_constantCoeff] using h0 i
  · let φ : MvPolynomial (σ ⊕ ν) (WittVector p K) →+* Ω :=
      WittVector.constantCoeff.comp (wittEval p K x)
    let N : Matrix ν ν Ω := Matrix.of fun i j => φ (pderiv (.inr j) (ρ i))
    have hdet : N.det ≠ 0 := by
      have h1 : φ (jacobian ρ) = N.det := by
        rw [jacobian, RingHom.map_det]
        rfl
      rw [← h1]
      simpa [φ, WittVector.constantCoeff_apply] using hJ
    have hN : N.mulVec (fun j => v (.inr j)) = 0 := by
      funext i
      have h := hsum (.inr i) (by simp)
      simp only [squareUp, Sum.elim_inr, pderiv_map, Fintype.sum_sum_type,
        aeval_map_constantCoeff] at h
      have hl : ∀ s, v (.inl s) = 0 := fun s => hv _ (by simp)
      simp only [hl, zero_mul, Finset.sum_const_zero, zero_add] at h
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, N, φ, RingHom.coe_comp,
        Function.comp_apply, WittVector.constantCoeff_apply, Pi.zero_apply]
      rw [← h]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hz := Matrix.eq_zero_of_mulVec_eq_zero hdet hN
    funext l
    cases l with
    | inl s => exact hv _ (by simp)
    | inr j => exact congrFun hz j


private theorem one_le_levelWeight {μ ν : Type} (v : Var fun _ : μ ⊕ ν => m + 1) :
    1 ≤ levelWeight p m v.1.2 := by
  have h2 : v.1.2 < m + 1 := v.2
  have hp := (Fact.out : p.Prime).pos
  unfold levelWeight
  exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (pow_pos hp _).ne' (by omega))

private theorem one_le_weight_of_ne_zero {μ ν : Type} {b : Mon fun _ : μ ⊕ ν => m + 1}
    (hb : b ≠ 0) :
    1 ≤ Finsupp.weight (fun v : Var fun _ : μ ⊕ ν => m + 1 => levelWeight p m v.1.2) b := by
  obtain ⟨v, hv⟩ := Finsupp.ne_iff.mp hb
  have hv0 : b v ≠ 0 := by simpa using hv
  have hv' : v ∈ b.support := Finsupp.mem_support_iff.mpr hv0
  rw [Finsupp.weight_apply, Finsupp.sum]
  calc 1 ≤ b v • levelWeight p m v.1.2 := by
        simp only [smul_eq_mul]
        exact Nat.one_le_iff_ne_zero.mpr
          (Nat.mul_ne_zero hv0 (Nat.pos_iff_ne_zero.mp (one_le_levelWeight v)))
    _ ≤ ∑ x ∈ b.support, b x • levelWeight p m x.1.2 :=
        Finset.single_le_sum (f := fun x => b x • levelWeight p m x.1.2)
          (fun _ _ => Nat.zero_le _) hv'

private theorem support_part_subset {μ ν Ω : Type} [Field Ω] {w d E : ℕ}
    (F u : O Ω fun _ : μ ⊕ ν => m + 1) (hF : Above p m w F) (hu : constantCoeff u ≠ 0)
    (h : u ^ E * F ∈ highIdeal p m μ ν Ω (w + 1) d) :
    ∀ a ∈ (part p m w F).support, d ≤ rightDeg p m a := by
  classical
  intro a ha
  set wt : Mon (fun _ : μ ⊕ ν => m + 1) →+ ℕ :=
    Finsupp.weight (fun v : Var fun _ : μ ⊕ ν => m + 1 => levelWeight p m v.1.2) with hwt
  have hmem : ∀ b ∈ (u ^ E * F).support, d ≤ rightDeg p m b ∨ w + 1 ≤ levelDeg p m b := h
  have hpa := mem_support_iff.mp ha
  rw [part, coeff_weightedHomogeneousComponent] at hpa
  have hwa :
      (Finsupp.weight fun v : Var fun _ : μ ⊕ ν => m + 1 => levelWeight p m v.1.2) a = w := by
    by_contra hc
    exact hpa (ite_eq_right hc)
  rw [ite_eq_left hwa] at hpa
  have hcoeff : (u ^ E * F).coeff a = constantCoeff u ^ E * F.coeff a := by
    rw [coeff_mul, Finset.sum_eq_single (0, a)]
    · change (u ^ E).coeff 0 * F.coeff a = _
      rw [← map_pow]
      rfl
    · rintro ⟨b, c⟩ hbc hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hbc
      simp only at hbc
      by_cases hc : F.coeff c = 0
      · simp [hc]
      · exfalso
        have hb : b ≠ 0 := by
          rintro rfl
          rw [zero_add] at hbc
          exact hne (by rw [hbc])
        have h1 : 1 ≤ wt b := one_le_weight_of_ne_zero (p := p) hb
        have h2 : w ≤ wt c := hF c (mem_support_iff.mpr hc)
        have h3 : wt a = wt b + wt c := by rw [← hbc, map_add]
        have h4 : wt a = w := hwa
        omega
    · intro h0
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add a)) h0
  have hne : (u ^ E * F).coeff a ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero (pow_ne_zero _ hu) hpa
  rcases hmem a (mem_support_iff.mpr hne) with h1 | h1
  · exact h1
  · exfalso
    have h4 : levelDeg p m a = w := hwa
    omega

private theorem eval_map_wittEval {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω] (x : Pt p ι Ω)
    (P : MvPolynomial ι (WittVector p K)) :
    eval x (P.map (WittVector.map (algebraMap K Ω))) = wittEval p K x P := by
  rw [MvPolynomial.eval_map]
  rfl

private theorem eval₂_map_wittEval {K Ω ι κ : Type} [Field K] [Field Ω] [Algebra K Ω]
    (y : Pt p ι (O Ω fun _ : κ => m + 1)) (P : MvPolynomial ι (WittVector p K)) :
    eval₂ (WittVector.map C) y (P.map (WittVector.map (algebraMap K Ω))) = wittEval p K y P := by
  rw [MvPolynomial.eval₂_map, map_comp_map]
  change _ = eval₂ (WittVector.map (algebraMap K _)) y P
  rw [IsScalarTower.algebraMap_eq K Ω (O Ω fun _ : κ => m + 1), MvPolynomial.algebraMap_eq]

theorem normalOrderOf_holds : NormalOrderOf := by
  intro hLL hIF hED p _ m θ K Ω σ ν μ _ _ _ _ _ _ _ _ _ _ ρ Q x v c w hV hEq hJac hTan hAb I hI
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have h0 : ∀ i, (wittEval p K x (ρ i)).coeff 0 = 0 := fun i =>
    (hEq i 0 (Nat.succ_pos m)).trans (WittVector.zero_coeff _ _ _)
  obtain ⟨x₀, hlin₀, hsmall⟩ := hED p m (w + 1) Ω (σ ⊕ ν) μ (Finset.univ.map Function.Embedding.inl)
    (squareUp (Ω := Ω) ρ) x v (by
      rintro (s | i) hi
      · exact absurd (by simp) hi
      · simp only [squareUp, Sum.elim_inr, eval_map_wittEval]
        exact hEq i)
    (etaleAt_of_jacobian ρ x h0 hJac) (by
      rintro (s | i) hi k
      · exact absurd (by simp) hi
      · simp only [squareUp, Sum.elim_inr, MvPolynomial.pderiv_map, eval_map_wittEval]
        exact hTan i k)
  have hsmall' : ∀ i, ∀ r ≤ m, Above p m (w + 1) ((wittEval p K x₀ (ρ i)).coeff r) := by
    intro i r hr
    have := hsmall (.inr i) (by simp) r hr
    simp only [squareUp, Sum.elim_inr, eval₂_map_wittEval] at this
    exact this
  let J₁ : σ ⊕ ν → μ ⊕ ν → Ω := fun l => Sum.elim 0 fun k => if l = .inr k then c k else 0
  have hlinY := (hLL p m Ω (σ ⊕ ν) (μ ⊕ ν) 0 J₁).1
  have hlin := linear_add hLL x (fun l => Sum.elim (v l) (0 : ν → Ω)) J₁ _ _
    (linear_rename (ν := ν) x v x₀ hlin₀) hlinY
  let x'' : Pt p (σ ⊕ ν) (O Ω fun _ : μ ⊕ ν => m + 1) := fun l =>
    WittVector.map (rename (varInl (m := m) (ν := ν))).toRingHom (x₀ l) +
      ∑ k : ν, WittVector.teichmuller p (C (if l = .inr k then c k else 0)) *
        uni p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k)
  have hx'' : ((fun l => WittVector.map (rename (varInl (m := m) (ν := ν))).toRingHom (x₀ l)) +
      fun l => WittVector.map C ((0 : Pt p (σ ⊕ ν) Ω) l) +
        ∑ k, WittVector.teichmuller p (C (J₁ l k)) *
        uni p (fun _ : μ ⊕ ν => m + 1) Ω k) = x'' := by
    funext l
    simp [x'', J₁, Fintype.sum_sum_type]
  have hJ : ((fun l => Sum.elim (v l) (0 : ν → Ω)) + J₁) =
      fun l => Sum.elim (v l) fun k => if l = .inr k then c k else 0 := by
    funext l k
    rcases k with a | k <;> simp [J₁]
  rw [hx'', hJ] at hlin
  obtain ⟨hAbF, hpart⟩ := hIF p m K Ω (σ ⊕ ν) (μ ⊕ ν) Q x _ x'' w hAb hlin
  rw [← hpart] at hI
  obtain ⟨E, hE⟩ := hV
  have hE' := Ideal.mem_map_of_mem (ev K (fun _ : σ ⊕ ν => m + 1) x'') hE
  rw [Ideal.map_span] at hE'
  have hsub : Ideal.span (⇑(ev K (fun _ : σ ⊕ ν => m + 1) x'') ''
      (⇑(ev K (fun _ : ν => m + 1)
          fun i => wittEval p K (uni p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) ''
        {P | P ∈ weightedDegreeGE p (fun _ : ν => m + 1) K 1 θ})) ≤ highIdeal p m μ ν Ω (w + 1) (θ * p ^ m) := by
    rw [Ideal.span_le]
    rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
    have hcomp : ev K (fun _ : σ ⊕ ν => m + 1) x''
        (ev K (fun _ : ν => m + 1)
          (fun i => wittEval p K (uni p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) P) =
        aeval (fun u : Var fun _ : ν => m + 1 => (wittEval p K x'' (ρ u.1.1)).coeff u.1.2) P := by
      have hev : ev K (fun _ : ν => m + 1)
          (fun i => wittEval p K (uni p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) P = aeval (fun u :
            Var fun _ : ν => m + 1 =>
              (wittEval p K (uni p (fun _ : σ ⊕ ν => m + 1) K) (ρ u.1.1)).coeff u.1.2) P := rfl
      rw [hev, MvPolynomial.comp_aeval_apply]
      refine congrArg (fun g => aeval g P) (funext fun u => ?_)
      exact ev_coeff_wittEval_uni x'' (ρ u.1.1) (Nat.lt_succ_iff.mp u.2)
    rw [hcomp]
    exact aeval_mem_highIdeal _ (fun u => coeff_mem_highIdeal (ρ u.1.1) x₀ _ (w + 1) u.1.2
      (Nat.lt_succ_iff.mp u.2) (hsmall' u.1.1)) hP
  have hmem := hsub hE'
  rw [map_mul, map_pow, ev_coeff_wittEval_uni x'' (jacobian ρ) (Nat.zero_le m)] at hmem
  have hu : constantCoeff ((wittEval p K x'' (jacobian ρ)).coeff 0) ≠ 0 := by
    rw [constantCoeff_coeff_zero x _ x'' hlin]
    exact hJac
  have := support_part_subset _ _ hAbF hu hmem I hI
  rwa [rightDeg_eq] at this

end AbcNumberFields.V.Four
