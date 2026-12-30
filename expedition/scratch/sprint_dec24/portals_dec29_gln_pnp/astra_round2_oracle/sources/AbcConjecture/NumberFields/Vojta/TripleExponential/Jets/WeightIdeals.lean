module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Jets

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four.GenericSlides
open MvPolynomial AbcFoundations.WittJets.WittPolynomials AbcNumberFields.V.EffectiveHeightInequalities
open AbcNumberFields.SharpDiscriminant.Rat (Jet wittEval)
open AbcNumberFields.SharpDiscriminant.Core (Eqn)

section Weight
variable {p : ℕ} {m : ℕ} {ι S : Type} [CommRing S]

theorem above_zero_weight (P : O S fun _ : ι => m + 1) : Above p m 0 P :=
  fun _ _ => Nat.zero_le _

theorem Above.mono {w w' : ℕ} {P : O S fun _ : ι => m + 1} (h : w ≤ w')
    (hP : Above p m w' P) : Above p m w P :=
  fun a ha => h.trans (hP a ha)

theorem Above.add {w : ℕ} {P Q : O S fun _ : ι => m + 1} (hP : Above p m w P)
    (hQ : Above p m w Q) : Above p m w (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.1 (MvPolynomial.support_add ha) with h | h
  exacts [hP a h, hQ a h]

theorem Above.mul {w w' : ℕ} {P Q : O S fun _ : ι => m + 1} (hP : Above p m w P)
    (hQ : Above p m w' Q) : Above p m (w + w') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul P Q ha)
  rw [map_add]
  exact add_le_add (hP b hb) (hQ c hc)

theorem Above.neg {w : ℕ} {P : O S fun _ : ι => m + 1} (hP : Above p m w P) :
    Above p m w (-P) := by
  intro a ha
  exact hP a (by simpa using ha)

def aboveIdeal (w : ℕ) : Ideal (O S fun _ : ι => m + 1) where
  carrier := {P | Above p m w P}
  add_mem' := Above.add
  zero_mem' := fun a ha => by simp at ha
  smul_mem' c P hP := by
    simpa using Above.mul (above_zero_weight (p := p) c) hP

theorem one_le_weight [Fact p.Prime] {a : Var (fun _ : ι => m + 1) →₀ ℕ} (ha : a ≠ 0) :
    1 ≤ Finsupp.weight (fun v : Var (fun _ : ι => m + 1) => levelWeight p m v.1.2) a := by
  obtain ⟨v, hv⟩ := Finsupp.ne_iff.1 ha
  have hw : 1 ≤ levelWeight p m v.1.2 := by
    have : v.1.2 < m + 1 := v.2
    unfold levelWeight
    exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
      (by omega))
  have := Finsupp.le_weight (fun v : Var (fun _ : ι => m + 1) => levelWeight p m v.1.2)
    (s := v) (by omega) a
  have hv' : a v ≠ 0 := by simpa using hv
  omega

theorem above_one_of_constantCoeff [Fact p.Prime] {P : O S fun _ : ι => m + 1}
    (h : constantCoeff P = 0) : Above p m 1 P := by
  intro a ha
  refine one_le_weight (p := p) fun h0 => ?_
  subst h0
  exact (MvPolynomial.mem_support_iff.1 ha) (by simpa [constantCoeff_eq] using h)

theorem constantCoeff_of_above {w : ℕ} (hw : 0 < w) {P : O S fun _ : ι => m + 1}
    (hP : Above p m w P) : constantCoeff P = 0 := by
  rw [constantCoeff_eq]
  by_contra h
  have := hP 0 (MvPolynomial.mem_support_iff.2 h)
  simp at this
  omega

end Weight

section Unit
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {ι Ω : Type} [Field Ω]

theorem Above.of_mul {t : ℕ} {s q : O Ω fun _ : ι => m + 1} (hs : constantCoeff s ≠ 0)
    (h : Above p m t (s * q)) : Above p m t q := by
  set c := constantCoeff s
  set n := s - C c
  have hn : Above p m 1 n := above_one_of_constantCoeff (by simp [n, c])
  have hq : q = C c⁻¹ * (s * q) - C c⁻¹ * (n * q) := by
    simp only [n]
    rw [← mul_sub, sub_mul, sub_sub_cancel, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hs, C_1, one_mul]
  suffices ∀ k ≤ t, Above p m k q from this t le_rfl
  intro k
  induction k with
  | zero => exact fun _ => above_zero_weight q
  | succ k ih =>
    intro hk
    have h1 : Above p m (k + 1) (C c⁻¹ * (s * q)) := by
      simpa using Above.mul (above_zero_weight (p := p) (C c⁻¹)) (Above.mono hk h)
    have h2 : Above p m (k + 1) (C c⁻¹ * (n * q)) := by
      have := Above.mul (above_zero_weight (p := p) (C c⁻¹)) (Above.mul hn (ih (by omega)))
      simpa [add_comm] using this
    rw [hq, sub_eq_add_neg]
    exact Above.add h1 (Above.neg h2)

end Unit

section Local
variable {Ω V : Type} [Field Ω]

theorem sub_C_eval_mem_span (a : V → Ω) (q : MvPolynomial V Ω) :
    q - C (eval a q) ∈ Ideal.span (Set.range fun w => X w - C (a w)) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp
  | add q r hq hr =>
    rw [map_add, C_add, add_sub_add_comm]
    exact Ideal.add_mem _ hq hr
  | mul_X q v hq =>
    have e : q * X v - C (eval a (q * X v)) =
        (q - C (eval a q)) * X v + C (eval a q) * (X v - C (a v)) := by
      simp only [map_mul, eval_X]
      ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hq)
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, rfl⟩))

theorem exists_mul_mem_span_of_det [Fintype V] [DecidableEq V] (E : V → MvPolynomial V Ω)
    (a : V → Ω) (hE : ∀ v, eval a (E v) = 0)
    (hdet : (Matrix.of fun v w => eval a (pderiv w (E v))).det ≠ 0) :
    ∃ s, eval a s ≠ 0 ∧ ∀ q, eval a q = 0 → s * q ∈ Ideal.span (Set.range E) := by
  set D : V → MvPolynomial V Ω := fun w => X w - C (a w)
  have hD : ∀ q, eval a q = 0 → q ∈ Ideal.span (Set.range D) := fun q hq => by
    simpa [hq] using sub_C_eval_mem_span a q
  choose G hG using fun v => (Ideal.mem_span_range_iff_exists_fun).1 (hD (E v) (hE v))
  have hGa : ∀ v u, eval a (pderiv u (E v)) = eval a (G v u) := by
    intro v u
    rw [← hG v, map_sum, map_sum]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, D, map_sub, pderiv_X, pderiv_C,
      sub_zero, eval_X, eval_C, sub_self]
    rw [Finset.sum_eq_single u]
    · simp
    · intro w _ hw
      simp [hw.symm]
    · simp
  refine ⟨(Matrix.of G).det, ?_, fun q hq => ?_⟩
  · rw [RingHom.map_det]
    convert hdet using 2
    ext v w
    simp [hGa]
  · have hDE : ∀ w, (Matrix.of G).det * D w ∈ Ideal.span (Set.range E) := by
      intro w
      have e : (Matrix.of G).det * D w =
          ∑ v, (Matrix.of G).adjugate w v * E v := by
        have h1 : (Matrix.of G).adjugate.mulVec ((Matrix.of G).mulVec D) =
            (Matrix.of G).det • D := by
          rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
        have h2 := congrFun h1 w
        have h3 : (Matrix.of G).mulVec D = E := by
          funext v
          simp [Matrix.mulVec, dotProduct, hG v]
        rw [h3] at h2
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h2
        exact h2.symm
      rw [e]
      exact Ideal.sum_mem _ fun v _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, rfl⟩)
    obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 (hD q hq)
    rw [← hc, Finset.mul_sum]
    refine Ideal.sum_mem _ fun w _ => ?_
    rw [mul_left_comm]
    exact Ideal.mul_mem_left _ _ (hDE w)

end Local

section Eval
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K ι : Type} [Field K]

theorem ev_coeff_wittEval_uni {S : Type} [CommRing S] [Algebra K S] (x : Pt p ι S)
    (F : MvPolynomial ι (WittVector p K)) {j : ℕ} (hj : j < m + 1) :
    ev K (fun _ : ι => m + 1) x ((wittEval p K (uni p (fun _ : ι => m + 1) K) F).coeff j) =
      (wittEval p K x F).coeff j := by
  set evx := (ev K (fun _ : ι => m + 1) x).toRingHom
  have h1 : ev K (fun _ : ι => m + 1) x ((wittEval p K (uni p (fun _ : ι => m + 1) K) F).coeff j) =
      (WittVector.map evx (wittEval p K (uni p (fun _ : ι => m + 1) K) F)).coeff j := by
    rw [WittVector.map_coeff]; rfl
  rw [h1]
  have hf : ((WittVector.truncate (p := p) (m + 1)).comp (WittVector.map evx)).comp
      (WittVector.map (algebraMap K (O K fun _ : ι => m + 1))) =
      (WittVector.truncate (p := p) (m + 1)).comp (WittVector.map (algebraMap K S)) := by
    refine RingHom.ext fun w => TruncatedWittVector.ext fun i => ?_
    simp only [RingHom.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff]
    exact (ev K (fun _ : ι => m + 1) x).commutes _
  have hg : (WittVector.truncate (p := p) (m + 1)).comp (WittVector.map evx) ∘
      uni p (fun _ : ι => m + 1) K = (WittVector.truncate (p := p) (m + 1)) ∘ x := by
    funext l
    refine TruncatedWittVector.ext fun i => ?_
    simp only [Function.comp_apply, RingHom.comp_apply, WittVector.coeff_truncate,
      WittVector.map_coeff, uni, WittVector.coeff_mk, dite_eq_left i.2]
    exact aeval_X _ _
  have key : WittVector.truncate (p := p) (m + 1) (WittVector.map evx
      (wittEval p K (uni p (fun _ : ι => m + 1) K) F)) =
      WittVector.truncate (m + 1) (wittEval p K x F) := by
    simp only [wittEval, coe_eval₂Hom]
    rw [← RingHom.comp_apply, MvPolynomial.eval₂_comp_left, hf, hg, MvPolynomial.eval₂_comp_left]
  have := congrArg (fun w => w.coeff (⟨j, hj⟩ : Fin (m + 1))) key
  simpa only [WittVector.coeff_truncate] using this

theorem constantCoeff_coeff_of_linear {Ω κ : Type} [CommRing Ω] [Fintype κ] {x : Pt p ι Ω}
    {J : ι → κ → Ω} {x' : Pt p ι (O Ω fun _ : κ => m + 1)} (h : Linear p m x J x') (l : ι) {j : ℕ}
    (hj : j < m + 1) : constantCoeff ((x' l).coeff j) = (x l).coeff j := by
  set d := x' l - WittVector.map C (x l)
  have hd : ∀ j < m + 1, constantCoeff (d.coeff j) = 0 := by
    intro j hj
    have h0 := constantCoeff_of_above (Nat.succ_pos _) (h ⟨(l, j), hj⟩)
    rw [map_sub, sub_eq_zero] at h0
    rw [h0, lin]
    erw [aeval_X]
    simp only [map_sum, map_mul]
    refine Finset.sum_eq_zero fun k _ => ?_
    erw [constantCoeff_X]
    exact mul_zero _
  have hx : WittVector.map constantCoeff (x' l) =
      x l + WittVector.map (constantCoeff : (O Ω fun _ : κ => m + 1) →+* Ω) d := by
    have e : x' l = WittVector.map C (x l) + d := by simp [d]
    rw [e, map_add]
    congr 1
    ext n
    simp [WittVector.map_coeff]
  have ht : WittVector.truncate (m + 1) (WittVector.map constantCoeff (x' l)) =
      WittVector.truncate (m + 1) (x l) := by
    have h0 : WittVector.truncate (m + 1)
        (WittVector.map (constantCoeff : (O Ω fun _ : κ => m + 1) →+* Ω) d) = 0 := by
      refine TruncatedWittVector.ext fun i => ?_
      rw [WittVector.coeff_truncate, WittVector.map_coeff, hd i i.2]
      simp
    rw [hx, map_add, h0, add_zero]
  have := congrArg (fun w => w.coeff (⟨j, hj⟩ : Fin (m + 1))) ht
  simpa only [WittVector.coeff_truncate, WittVector.map_coeff] using this

theorem constantCoeff_ev_of_linear {Ω κ : Type} [CommRing Ω] [Algebra K Ω] [Fintype κ]
    {x : Pt p ι Ω} {J : ι → κ → Ω} {x' : Pt p ι (O Ω fun _ : κ => m + 1)} (h : Linear p m x J x')
    (f : Jet K (m + 1) ι) :
    constantCoeff (ev K (fun _ : ι => m + 1) x' f) = ev K (fun _ : ι => m + 1) x f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [ev, MvPolynomial.algebraMap_apply]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a v ha =>
    simp only [map_mul, ha]
    congr 1
    simp only [ev, aeval_X]
    exact constantCoeff_coeff_of_linear h v.1.1 v.2

end Eval

end AbcNumberFields.V.Four.GenericSlides
