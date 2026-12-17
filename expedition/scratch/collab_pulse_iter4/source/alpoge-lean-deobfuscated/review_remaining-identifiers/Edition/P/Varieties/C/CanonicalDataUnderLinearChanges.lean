/- Reading edition
Transports canonical tangent data and model properties along invertible linear coordinate
changes, using power expansions of coordinates and a Cauchy–Binet expansion of transformed
minors.
-/

import P.Varieties.P.ProjectiveIdealSaturationAndSmoothness

set_option autoImplicit false

noncomputable section

open MvPolynomial

namespace ProjectiveVarieties2.LinearSubstitutionAndCauchyBinet

variable {N : ℕ} {A : Type} [CommRing A]

theorem eval_subst6 {k : Type} [CommRing k] (φ : A →+* k) (g : Matrix (Fin N) (Fin N) A) (x : Fin N → k)
    (f : MvPolynomial (Fin N) A) : eval₂ φ x (SmoothHypersurfaces2.subst g f) = eval₂ φ ((g.map φ).mulVec x) f := by
  unfold SmoothHypersurfaces2.subst
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, eval₂_add, hp, hq, eval₂_add]
  | mul_X p i hp =>
    rw [map_mul, eval₂_mul, hp, aeval_X, eval₂_mul, eval₂_X]
    simp [Matrix.mulVec, dotProduct, eval₂_sum]

theorem subst_inv_subst2 (hS : SmoothHypersurfaces2.SubstitutionLaws) (g : GL (Fin N) A) (f : MvPolynomial (Fin N) A) :
    SmoothHypersurfaces2.subst g.val (SmoothHypersurfaces2.subst (g⁻¹).val f) = f ∧ SmoothHypersurfaces2.subst (g⁻¹).val (SmoothHypersurfaces2.subst g.val f) = f := by
  refine ⟨?_, ?_⟩
  · rw [(hS N A f).2.1, Units.inv_mul, (hS N A f).1]
  · rw [(hS N A f).2.1, Units.mul_inv, (hS N A f).1]

theorem homogeneousComponent_mul_of_isHomogeneous7 (r p : MvPolynomial (Fin N) A) {e E : ℕ} (hp : p.IsHomogeneous e) (h : e ≤ E) :
    homogeneousComponent E (r * p) = homogeneousComponent (E - e) r * p := by
  classical
  let _ := MvPolynomial.gradedAlgebra (σ := Fin N) (R := A)
  have := DirectSum.coe_decompose_mul_of_right_mem_of_le (𝒜 := homogeneousSubmodule (Fin N) A) (a := r)
    ((mem_homogeneousSubmodule e p).mpr hp) h
  erw [decomposition.decompose'_apply, decomposition.decompose'_apply] at this
  exact this

theorem exists_pow_eq_sum_subst_pow (hS : SmoothHypersurfaces2.SubstitutionLaws) (g : GL (Fin N) A) (e : ℕ) (l : Fin N) :
    ∃ q : Fin N → MvPolynomial (Fin N) A, (∀ l', (q l').IsHomogeneous (N * e + 1 - e)) ∧
      X l ^ (N * e + 1) = ∑ l', q l' * SmoothHypersurfaces2.subst g.val (X l') ^ e := by
  classical
  have hN : e ≤ N * e + 1 := by have := l.pos; nlinarith
  have hX : X l = ∑ l', C ((g⁻¹ : GL (Fin N) A).val l l') * SmoothHypersurfaces2.subst g.val (X l') := by
    conv_lhs => rw [← (subst_inv_subst2 hS g (X l)).1]
    simp only [SmoothHypersurfaces2.subst, aeval_X, map_sum, map_mul, aeval_C, algebraMap_eq]
  have hmem := Ideal.sum_pow_mem_span_pow Finset.univ
    (fun l' => C ((g⁻¹ : GL (Fin N) A).val l l') * SmoothHypersurfaces2.subst g.val (X l')) e
  rw [← hX, Finset.card_univ, Fintype.card_fin, Finset.coe_univ, Set.image_univ] at hmem
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hmem
  refine ⟨fun l' => homogeneousComponent (N * e + 1 - e)
    (c l' * C ((g⁻¹ : GL (Fin N) A).val l l') ^ (e + 1) * SmoothHypersurfaces2.subst g.val (X l')),
    fun l' => homogeneousComponent_isHomogeneous _ _, ?_⟩
  have hy : ∀ l', (SmoothHypersurfaces2.subst g.val (X l') ^ e).IsHomogeneous e := fun l' => by
    simpa using ((hS N A (X l')).2.2.1 g.val 1 (isHomogeneous_X A l')).pow e
  have h1 : X l ^ (N * e + 1) = ∑ l', (c l' * C ((g⁻¹ : GL (Fin N) A).val l l') ^ (e + 1) *
      SmoothHypersurfaces2.subst g.val (X l')) * SmoothHypersurfaces2.subst g.val (X l') ^ e := by
    rw [← hc]; refine Finset.sum_congr rfl fun l' _ => ?_; simp only [smul_eq_mul]; ring
  have h2 : homogeneousComponent (N * e + 1) (X l ^ (N * e + 1) : MvPolynomial (Fin N) A) = X l ^ (N * e + 1) := by
    have hm : (X l ^ (N * e + 1) : MvPolynomial (Fin N) A) ∈ homogeneousSubmodule (Fin N) A (N * e + 1) := by
      rw [mem_homogeneousSubmodule]; simpa using (isHomogeneous_X A l).pow (N * e + 1)
    rw [homogeneousComponent_of_mem hm, ite_eq_left rfl]
  rw [← h2, h1, map_sum]
  exact Finset.sum_congr rfl fun l' _ => homogeneousComponent_mul_of_isHomogeneous7 _ _ (hy l') hN

theorem det_mulVec_rows_cauchyBinet {k : Type} [CommRing k] {n : ℕ} (M : Matrix (Fin N) (Fin N) k) (v : Fin (n + 1) → Fin N → k)
    (S : Fin (n + 1) → Fin N) : (Matrix.of fun i j => (M.mulVec (v i)) (S j)).det =
      ∑ S' : Fin (n + 1) → Fin N, (∏ j, M (S j) (S' j)) * (Matrix.of fun i j => v i (S' j)).det := by
  classical
  have h1 : (Matrix.of fun i j => (M.mulVec (v i)) (S j)).det =
      Matrix.detRowAlternating (fun j => ∑ m, M (S j) m • fun i => v i m) := by
    rw [← Matrix.det_transpose]
    show Matrix.detRowAlternating _ = _
    congr 1
    ext j i
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply]
  rw [h1]
  have h2 := (Matrix.detRowAlternating : (Fin (n + 1) → k) [⋀^Fin (n + 1)]→ₗ[k] k).toMultilinearMap.map_sum
    (fun j m => M (S j) m • fun i => v i m)
  simp only [AlternatingMap.coe_multilinearMap] at h2
  rw [h2]
  refine Finset.sum_congr rfl fun S' _ => ?_
  have h3 := (Matrix.detRowAlternating : (Fin (n + 1) → k) [⋀^Fin (n + 1)]→ₗ[k] k).toMultilinearMap.map_smul_univ
    (fun j => M (S j) (S' j)) (fun j i => v i (S' j))
  simp only [AlternatingMap.coe_multilinearMap] at h3
  rw [h3, smul_eq_mul, ← Matrix.det_transpose]
  rfl

def glActFamily {n a : ℕ} (g : GL (Fin N) A) (q : Fin N → Fin N → MvPolynomial (Fin N) A) (γ : ChartPolynomialFamily N n a A) :
    ChartPolynomialFamily N n a A :=
  fun l S => ∑ l', ∑ S'' : Fin a → Fin (n + 1) → Fin N,
    q l l' * C (∏ t, ∏ j, (g⁻¹ : GL (Fin N) A).val (S t j) (S'' t j)) * SmoothHypersurfaces2.subst g.val (γ l' S'')

theorem val_transport {n a e E : ℕ} (g : GL (Fin N) A) (q : Fin N → Fin N → MvPolynomial (Fin N) A)
    (hq : ∀ l, X l ^ E = ∑ l', q l l' * SmoothHypersurfaces2.subst g.val (X l') ^ e) (γ : ChartPolynomialFamily N n a A) {k : Type} [Field k]
    (φ : A →+* k) (x : Fin N → k) (w : Fin (n + 1) → Fin N → k) (c : k)
    (h : Val e γ φ ((g.val.map φ).mulVec x) (fun i => (g.val.map φ).mulVec (w i)) c) :
    Val E (glActFamily g q γ) φ x w c := by
  classical
  have h' : ∀ l S, eval₂ φ ((g.val.map φ).mulVec x) (γ l S) = c * ((g.val.map φ).mulVec x) l ^ e *
      ∏ t, (Matrix.of fun i j => (g.val.map φ).mulVec (w i) (S t j)).det := h
  intro l S
  have hw : ∀ i, ((g⁻¹ : GL (Fin N) A).val.map φ).mulVec ((g.val.map φ).mulVec (w i)) = w i := by
    intro i
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ φ.map_zero φ.map_one,
      Matrix.one_mulVec]
  have hd : ∀ t, (Matrix.of fun i j => w i (S t j)).det = ∑ S' : Fin (n + 1) → Fin N,
      (∏ j, φ ((g⁻¹ : GL (Fin N) A).val (S t j) (S' j))) *
        (Matrix.of fun i j => (g.val.map φ).mulVec (w i) (S' j)).det := by
    intro t
    have := det_mulVec_rows_cauchyBinet ((g⁻¹ : GL (Fin N) A).val.map φ) (fun i => (g.val.map φ).mulVec (w i)) (S t)
    simp only [hw] at this
    simp only [this, Matrix.map_apply]
  have hx : x l ^ E = ∑ l', eval₂ φ x (q l l') * ((g.val.map φ).mulVec x l') ^ e := by
    have := congrArg (eval₂ φ x) (hq l)
    simpa [eval₂_sum, eval_subst6] using this
  simp only [glActFamily, eval₂_sum, eval₂_mul, eval₂_C, eval_subst6, h', hx, hd]
  simp only [map_prod]
  rw [Fintype.prod_sum]
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l' _ => Finset.sum_congr rfl fun S'' _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

theorem isCanonical_move (hS : SmoothHypersurfaces2.SubstitutionLaws) (hM : MoveLaws) {n a b e : ℕ} (I : Ideal (Poly2 N A)) (g : GL (Fin N) A)
    (γ : ChartPolynomialFamily N n a A) (hγ : DeterminantChartData n a b e I γ) : ∃ e' γ', DeterminantChartData n a b e' (move g I) γ' ∧
      ∀ (k : Type) [Field k] (φ : A →+* k) x (w : Fin (n + 1) → Fin N → k) c,
        Val e γ φ ((g.val.map φ).mulVec x) (fun i => (g.val.map φ).mulVec (w i)) c → Val e' γ' φ x w c := by
  classical
  choose q hHomog22 hq using fun l => exists_pow_eq_sum_subst_pow hS g e l
  refine ⟨N * e + 1, glActFamily g q γ, ⟨?_, ?_⟩, fun k _ φ x w c h => val_transport g q hq γ φ x w c h⟩
  · intro l S
    refine IsHomogeneous.sum _ _ _ fun l' _ => IsHomogeneous.sum _ _ _ fun S'' _ => ?_
    have h1 := ((hHomog22 l l').mul (isHomogeneous_C (Fin N) (∏ t, ∏ j, (g⁻¹ : GL (Fin N) A).val (S t j) (S'' t j)))).mul
      ((hS N A (γ l' S'')).2.2.1 g.val _ (hγ.1 l' S''))
    have hN : e ≤ N * e + 1 := by have := l.pos; nlinarith
    have hExpEq : N * e + 1 - e + 0 + (e + a * (n + 1) + b) = N * e + 1 + a * (n + 1) + b := by
      generalize a * (n + 1) = m
      generalize N * e = p at hN ⊢
      omega
    rw [hExpEq] at h1
    exact h1
  · intro k _ φ x hx0 hxI
    obtain ⟨hy0, hyI⟩ := ((hM N A I g).2.2.2.2.2.2.1 k φ x).1.mp ⟨hx0, hxI⟩
    obtain ⟨baseIdx, c, hli, hcProp, hc, hv2⟩ := hγ.2 k φ _ hy0 hyI
    have hgh : (g.val.map φ) * ((g⁻¹ : GL (Fin N) A).val.map φ) = 1 := by
      rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ φ.map_zero φ.map_one]
    have hMapInvMul : ((g⁻¹ : GL (Fin N) A).val.map φ) * (g.val.map φ) = 1 := by
      rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ φ.map_zero φ.map_one]
    have hMulVecInvRight : ∀ u, (g.val.map φ).mulVec (((g⁻¹ : GL (Fin N) A).val.map φ).mulVec u) = u := fun u => by
      rw [Matrix.mulVec_mulVec, hgh, Matrix.one_mulVec]
    have hMulVecInvLeft : ∀ u, ((g⁻¹ : GL (Fin N) A).val.map φ).mulVec ((g.val.map φ).mulVec u) = u := fun u => by
      rw [Matrix.mulVec_mulVec, hMapInvMul, Matrix.one_mulVec]
    have htan := ((hM N A I g).2.2.2.2.2.2.1 k φ x).2
    refine ⟨fun i => ((g⁻¹ : GL (Fin N) A).val.map φ).mulVec (baseIdx i), c, ?_, ?_, hc, ?_⟩
    · have hinj : Function.Injective ((g⁻¹ : GL (Fin N) A).val.map φ).mulVec := fun u u' huEq => by
        calc u = (g.val.map φ).mulVec (((g⁻¹ : GL (Fin N) A).val.map φ).mulVec u) := (hMulVecInvRight u).symm
          _ = (g.val.map φ).mulVec (((g⁻¹ : GL (Fin N) A).val.map φ).mulVec u') := by rw [huEq]
          _ = u' := hMulVecInvRight u'
      exact hli.map' (Matrix.mulVecLin _) (LinearMap.ker_eq_bot.mpr hinj)
    · have hr : Set.range (fun i => ((g⁻¹ : GL (Fin N) A).val.map φ).mulVec (baseIdx i)) =
          Matrix.mulVecLin ((g⁻¹ : GL (Fin N) A).val.map φ) '' Set.range baseIdx := by
        rw [← Set.range_comp]; rfl
      ext v
      rw [SetLike.mem_coe, hr, Submodule.span_image, Submodule.mem_map, htan]
      constructor
      · rintro ⟨u, hu, rfl⟩
        rw [Matrix.mulVecLin_apply, hMulVecInvRight, ← hcProp]
        exact hu
      · intro hv'
        refine ⟨(g.val.map φ).mulVec v, ?_, by rw [Matrix.mulVecLin_apply, hMulVecInvLeft]⟩
        rw [← SetLike.mem_coe, hcProp]
        exact hv'
    · apply val_transport g q hq γ φ x
      unfold Val
      simpa only [hMulVecInvRight] using hv2

theorem isModel_move (hS : SmoothHypersurfaces2.SubstitutionLaws) (hM : MoveLaws) {n d a b : ℕ} (I : Ideal (Poly2 N A)) (g : GL (Fin N) A)
    (hI : importedIsModel n d a b I) : importedIsModel n d a b (move g I) := by
  classical
  refine ⟨fun f => ?_, fun k _ φ => ?_, ?_⟩
  · let H : Set (Poly2 N A) := {h | h ∈ I ∧ h.IsHomogeneous d}
    have hIs : I = hom_isSaturated (Ideal.span H) := by ext f; exact hI.cut f
    have hHomogRange : {h | h ∈ move g I ∧ h.IsHomogeneous d} = Set.range (fun j : H => SmoothHypersurfaces2.subst g.val j.val) := by
      ext h
      constructor
      · rintro ⟨hm, hh⟩
        refine ⟨⟨SmoothHypersurfaces2.subst (g⁻¹).val h, ?_, (hS N A h).2.2.1 _ d hh⟩, (subst_inv_subst2 hS g h).1⟩
        exact ((hM N A I g).2.1 _).mp (by rw [(subst_inv_subst2 hS g h).1]; exact hm)
      · rintro ⟨⟨f, hf, hfd⟩, rfl⟩
        exact ⟨((hM N A I g).2.1 f).mpr hf, (hS N A f).2.2.1 _ d hfd⟩
    have hSpanMove : Ideal.span {h | h ∈ move g I ∧ h.IsHomogeneous d} = move g (Ideal.span H) := by
      rw [hHomogRange]
      have h5 := (hM N A I g).2.2.2.2.1 H (fun j => j.val)
      simpa only [gen, Subtype.range_coe] using h5
    show f ∈ move g I ↔ f ∈ hom_isSaturated (Ideal.span {h | h ∈ move g I ∧ h.IsHomogeneous d})
    rw [hSpanMove, (hM N A (Ideal.span H) g).2.2.2.1, ← hIs]
  · obtain ⟨P, hP, hPProp, hP1⟩ := hI.integral k φ
    have := hP
    have hSubstMap2 : ∀ f : Poly2 N k, SmoothHypersurfaces2.subst (Matrix.GeneralLinearGroup.map φ g).val
        (SmoothHypersurfaces2.subst ((Matrix.GeneralLinearGroup.map φ g)⁻¹).val f) = f :=
      fun f => (subst_inv_subst2 hS (Matrix.GeneralLinearGroup.map φ g) f).1
    refine ⟨P.comap (aeval fun i => ∑ j, C (((Matrix.GeneralLinearGroup.map φ g)⁻¹).val i j) * X j),
      inferInstance, fun f => ?_, fun f hf hf1 => ?_⟩
    · rw [Ideal.mem_comap, hPProp]
      show SmoothHypersurfaces2.subst ((Matrix.GeneralLinearGroup.map φ g)⁻¹).val f ∈ hom_isSaturated (I.map (map φ)) ↔
        f ∈ hom_isSaturated ((move g I).map (map φ))
      rw [(hM N A I g).2.2.2.2.2.1 k φ, (hM N k _ (Matrix.GeneralLinearGroup.map φ g)).2.2.2.1,
        ← (hM N k (hom_isSaturated (I.map (map φ))) (Matrix.GeneralLinearGroup.map φ g)).2.1
          (SmoothHypersurfaces2.subst ((Matrix.GeneralLinearGroup.map φ g)⁻¹).val f), hSubstMap2]
    · have h0 : SmoothHypersurfaces2.subst ((Matrix.GeneralLinearGroup.map φ g)⁻¹).val f = 0 :=
        hP1 _ (Ideal.mem_comap.mp hf) ((hS N k f).2.2.1 _ 1 hf1)
      rw [← hSubstMap2 f, h0]
      simp [SmoothHypersurfaces2.subst]
  · obtain ⟨e, γ, hγ⟩ := hI.canonical
    obtain ⟨e', γ', h', -⟩ := isCanonical_move hS hM I g γ hγ
    exact ⟨e', γ', h'⟩

end ProjectiveVarieties2.LinearSubstitutionAndCauchyBinet

namespace ProjectiveVarieties2

theorem canonicalMoveTransfer_holds : SmoothHypersurfaces2.SubstitutionLaws → SaturationLaws → MoveLaws → CanonicalMoveTransfer := by
  intro hS _ hM N n a b A _ I g
  exact ⟨fun e γ hγ => LinearSubstitutionAndCauchyBinet.isCanonical_move hS hM I g γ hγ, fun d hI => LinearSubstitutionAndCauchyBinet.isModel_move hS hM I g hI⟩

end ProjectiveVarieties2
