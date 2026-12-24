/- Reading edition
Use the Witt filtration criterion to derive the coefficient formula for rescaling corrections.
Compare indices and weights, then check evaluation congruences under quotient and truncation.
-/

import P.Arithmetic.W.WittDirectionalAndRescalingReductions
import P.Arithmetic.W.WittInverseWeightClearingCondition

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial)

section Graded
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S κ : Type} [Field K] [CommRing S] [Algebra K S]

private def weightedCoeffBound (Φ : ℤ → Submodule K S) (ω : (CoordIndex fun _ : κ => m + 1) → ℤ) (γ : ℤ)
    (a : WittVector p (CoordPolynomial S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))

private def Closed2 (Φ : ℤ → Submodule K S) (ω : (CoordIndex fun _ : κ => m + 1) → ℤ) : Prop :=
  (∀ γ (a b : WittVector p (CoordPolynomial S fun _ : κ => m + 1)), weightedCoeffBound Φ ω γ a → weightedCoeffBound Φ ω γ b →
    weightedCoeffBound Φ ω γ (a + b) ∧ weightedCoeffBound Φ ω γ (-a)) ∧
  ∀ γ γ' (a b : WittVector p (CoordPolynomial S fun _ : κ => m + 1)), weightedCoeffBound Φ ω γ a → weightedCoeffBound Φ ω γ' b →
    weightedCoeffBound Φ ω (γ + γ') (a * b)

variable {Φ : ℤ → Submodule K S} {ω : (CoordIndex fun _ : κ => m + 1) → ℤ} {γ γ' : ℤ}
  {a : WittVector p (CoordPolynomial S fun _ : κ => m + 1)}

private lemma weighted_coeff_bound_zero (γ : ℤ) : weightedCoeffBound (p := p) Φ ω γ 0 := fun j _ I => by
  simp [WittVector.zero_coeff]

omit [Fact p.Prime] in
private lemma weightedCoeffBound.mono (hΦ : Monotone Φ) (ha : weightedCoeffBound Φ ω γ a) (h : γ' ≤ γ) :
    weightedCoeffBound Φ ω γ' a := fun j hj I =>
  hΦ (sub_le_sub_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) _) (ha j hj I)

omit [Fact p.Prime] in
private lemma weightedCoeffBound.congr (ha : weightedCoeffBound Φ ω γ a) (h : γ = γ') : weightedCoeffBound Φ ω γ' a := h ▸ ha

private lemma weightedCoeffBound.pow (hC : Closed2 (p := p) Φ ω)
    (h1 : weightedCoeffBound Φ ω 0 (1 : WittVector p (CoordPolynomial S fun _ : κ => m + 1))) (ha : weightedCoeffBound Φ ω γ a) :
    ∀ i : ℕ, weightedCoeffBound Φ ω ((i : ℤ) * γ) (a ^ i)
  | 0 => by
    rw [pow_zero]
    exact h1.congr (by simp)
  | i + 1 => by
    rw [pow_succ]
    exact (hC.2 _ _ _ _ (weightedCoeffBound.pow hC h1 ha i) ha).congr (by push_cast; ring)

omit [Fact p.Prime] in
private lemma witt_variable_coeff_of_lt {o : κ} {j : ℕ} (hj : j < m + 1) :
    (wittVariables p (fun _ : κ => m + 1) S o).coeff j = X (⟨(o, j), hj⟩ : CoordIndex fun _ : κ => m + 1) := by
  simp only [wittVariables, WittVector.coeff_mk, hj, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
private lemma weighted_coeff_bound_variable (hBase4 : (1 : S) ∈ Φ 0) (hω : ∀ v, ω v = p ^ v.1.2 * (γ - 2 * v.1.2))
    (o : κ) : weightedCoeffBound Φ ω γ (wittVariables p (fun _ : κ => m + 1) S o) := by
  classical
  intro j hj I
  have hj' : j < m + 1 := Nat.lt_succ_of_le hj
  rw [witt_variable_coeff_of_lt hj']
  erw [MvPolynomial.coeff_X]
  split_ifs with hI
  · subst hI
    have hw : ∀ v : CoordIndex fun _ : κ => m + 1, Finsupp.weight ω (Finsupp.single v 1) = ω v := by
      intro v
      simp [Finsupp.weight_apply]
    erw [hw, hω]
    simpa using hBase4
  · exact zero_mem _

private lemma weighted_coeff_bound_map_const {s : WittVector p S}
    (hs : ∀ j ≤ m, s.coeff j ∈ Φ (-(p ^ j * (γ - 2 * j)))) :
    weightedCoeffBound Φ ω γ (WittVector.map (C : S →+* CoordPolynomial S fun _ : κ => m + 1) s) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, MvPolynomial.coeff_C]
  split_ifs with hI
  · subst hI
    simpa using hs j hj
  · exact zero_mem _

end Graded

section Weights
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
private lemma index_eq_weight {κ : Type} {Γ : ℕ} (hΓ : 2 * m ≤ Γ) (I : WittMultiIndex fun _ : κ => m + 1) :
    ((index p m Γ I : ℕ) : ℤ) = Finsupp.weight
      (fun v : CoordIndex (fun _ : κ => m + 1) => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) I := by
  rw [index, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hVLt : v.1.2 < m + 1 := v.2
  rw [smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega)]
  push_cast
  ring

private lemma nonneg_and_mem_of_conditional_mem {K S : Type} [Field K] [CommRing S] [Algebra K S] {a : ℤ}
    {X : Submodule K S} {y : S} (h : y ∈ (if a < 0 then ⊥ else X)) (hy : y ≠ 0) :
    0 ≤ a ∧ y ∈ X := by
  split_ifs at h with ha
  · exact absurd ((Submodule.mem_bot K).1 h) hy
  · exact ⟨by omega, h⟩

private def highIndexIdeal (p : ℕ) [Fact p.Prime] (m Γ n : ℕ) (κ S : Type) [CommRing S] :
    Ideal (CoordPolynomial S fun _ : κ => m + 1) where
  carrier := {P | ∀ a ∈ P.support, n ≤ index p m Γ a}
  zero_mem' := by simp
  add_mem' := by
    classical
    intro P Q hP hQ a ha
    rcases Finset.mem_union.1 (support_add ha) with h | h
    · exact hP a h
    · exact hQ a h
  smul_mem' := by
    classical
    intro c P hP a ha
    rw [smul_eq_mul] at ha
    obtain ⟨b, -, a', ha', rfl⟩ := Finset.mem_add.1 (support_mul c P ha)
    exact (hP a' ha').trans (by unfold index; rw [map_add]; exact Nat.le_add_left _ _)

end Weights

section Reduction
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A]

private def truncateQuotientHom (m : ℕ) (I₀ : Ideal A) :
    WittVector p A →+* TruncatedWittVector p (m + 1) (A ⧸ I₀) :=
  (WittVector.truncate (m + 1)).comp (WittVector.map (Ideal.Quotient.mk I₀))

private lemma truncateQuotientHom_eq_iff (m : ℕ) (I₀ : Ideal A) {a b : WittVector p A} :
    truncateQuotientHom m I₀ a = truncateQuotientHom m I₀ b ↔ ∀ j < m + 1, a.coeff j - b.coeff j ∈ I₀ := by
  constructor
  · intro h j hj
    have := congrArg (fun y => y.coeff ⟨j, hj⟩) h
    simp only [truncateQuotientHom, RingHom.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff] at this
    exact Ideal.Quotient.eq.1 this
  · intro h
    refine TruncatedWittVector.ext fun i => ?_
    simp only [truncateQuotientHom, RingHom.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff]
    exact Ideal.Quotient.eq.2 (h i i.2)

private lemma map_truncated_zpow {B : Type} [CommRing B] (f : WittVector p A →+* B)
    (h : WittVector p A) (e : ℤ) (n : ℕ) :
    f (truncatedOneAddZPow p h e n) =
      (1 + f h) ^ e.toNat * (∑ i ∈ Finset.range n, (-f h) ^ i) ^ (-e).toNat := by
  simp [truncatedOneAddZPow, map_mul, map_pow, map_add, map_one, map_sum, map_neg]

private lemma truncated_zpow_mul_neg (h : WittVector p A) (e : ℤ) (n : ℕ) :
    truncatedOneAddZPow p h e n * truncatedOneAddZPow p h (-e) n =
      (1 - (-h) ^ n) ^ (e.toNat + (-e).toNat) := by
  have hg : (1 + h) * ∑ i ∈ Finset.range n, (-h) ^ i = 1 - (-h) ^ n := by
    rw [← mul_neg_geom_sum, sub_neg_eq_add]
  rw [truncatedOneAddZPow, truncatedOneAddZPow, neg_neg, ← hg]
  generalize ∑ i ∈ Finset.range n, (-h) ^ i = g
  rw [mul_pow, pow_add, pow_add]
  ring

end Reduction

section Evaluation
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S ι κ : Type} [Field K] [CommRing S] [Algebra K S]

private lemma ev_sub_mem_of_reduction_eq (I₀ : Ideal (CoordPolynomial S fun _ : κ => m + 1))
    (z z' : CoordinateFamily p ι (CoordPolynomial S fun _ : κ => m + 1)) (Q : WittCoordinatePolynomial K (m + 1) ι)
    (h : ∀ l, truncateQuotientHom m I₀ (z l) = truncateQuotientHom m I₀ (z' l)) : ev K _ z Q - ev K _ z' Q ∈ I₀ := by
  rw [← Ideal.Quotient.eq]
  have key : ∀ y : CoordinateFamily p ι (CoordPolynomial S fun _ : κ => m + 1), Ideal.Quotient.mk I₀ (ev K _ y Q) =
      aeval (fun v : CoordIndex (fun _ : ι => m + 1) =>
        Ideal.Quotient.mkₐ K I₀ ((y v.1.1).coeff v.1.2)) Q := by
    intro y
    rw [← Ideal.Quotient.mkₐ_eq_mk K]
    exact MvPolynomial.comp_aeval_apply (R := K)
      (f := fun v : CoordIndex (fun _ : ι => m + 1) => (y v.1.1).coeff v.1.2) (Ideal.Quotient.mkₐ K I₀) Q
  rw [key, key]
  refine congrArg (fun f => aeval f Q) (funext fun v => ?_)
  rw [Ideal.Quotient.mkₐ_eq_mk]
  exact Ideal.Quotient.eq.2 ((truncateQuotientHom_eq_iff m I₀).1 (h v.1.1) v.1.2 v.2)

private lemma map_ev2 (φ : (CoordPolynomial S fun _ : κ => m + 1) →ₐ[S] CoordPolynomial S fun _ : κ => m + 1)
    (z : CoordinateFamily p ι (CoordPolynomial S fun _ : κ => m + 1)) (Q : WittCoordinatePolynomial K (m + 1) ι) :
    φ (ev K _ z Q) = ev K _ (fun l => WittVector.map φ.toRingHom (z l)) Q := by
  change (φ.restrictScalars K) (aeval (fun v : CoordIndex (fun _ : ι => m + 1) =>
      (z v.1.1).coeff v.1.2) Q) = aeval (fun v : CoordIndex (fun _ : ι => m + 1) =>
      (WittVector.map φ.toRingHom (z v.1.1)).coeff v.1.2) Q
  rw [MvPolynomial.comp_aeval_apply]
  refine congrArg (fun f => aeval f Q) (funext fun v => ?_)
  rw [WittVector.map_coeff]
  rfl

end Evaluation

theorem weighted_rescaling_of_substitution : RescalingCorrectionFormulaReduction := by
  intro hSub p _ m Γ δ n K S ι _ _ _ _ _ _ Q e x u₁ I hΓ hI
  classical
  have hn : 1 ≤ n := by omega
  let Y := wittVariables p (fun _ : Option ι => m + 1) S
  let h : WittVector p (CoordPolynomial S fun _ : Option ι => m + 1) :=
    (δ : WittVector p _) * WittVector.map C u₁ * Y none
  let η := rescalingCorrectionFamily p m u₁ e δ n
  let φ : (CoordPolynomial S fun _ : Option ι => m + 1) →ₐ[S] CoordPolynomial S fun _ : Option ι => m + 1 :=
    aeval fun v => (η v.1.1).coeff v.1.2
  let A' : CoordinateFamily p ι (CoordPolynomial S fun _ : Option ι => m + 1) := fun l =>
    WittVector.map C (x l) * (1 + Y (some l) + (e l : WittVector p _) * h)
  have hA : ∀ l, WittVector.map C (x l) + ∑ o, WittVector.map C (rescalingLinearMatrix p x u₁ e δ l o) *
      wittVariables p (fun _ : Option ι => m + 1) S o = A' l := by
    intro l
    rw [Fintype.sum_option]
    have hs : ∀ l' : ι, WittVector.map (C : S →+* CoordPolynomial S fun _ : Option ι => m + 1)
        (rescalingLinearMatrix p x u₁ e δ l (some l')) * Y (some l') =
        if l = l' then WittVector.map C (x l) * Y (some l) else 0 := by
      intro l'
      by_cases hl : l = l'
      · subst hl
        simp [rescalingLinearMatrix]
      · simp [rescalingLinearMatrix, hl]
    simp only [Y] at hs
    rw [Finset.sum_congr rfl fun l' _ => hs l', Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    simp only [A', h, Y, rescalingLinearMatrix, Option.elim, map_mul, map_natCast, map_intCast]
    ring
  have hEvalEq : segmentPoint p m x (rescalingLinearMatrix p x u₁ e δ) Q = ev K _ A' Q :=
    congrArg (fun z : CoordinateFamily p ι (CoordPolynomial S fun _ : Option ι => m + 1) => ev K _ z Q) (funext hA)
  have h1 : ∑ J ∈ (rescaledWittJet p m Q x u₁ e δ n).support,
      (rescaledWittJet p m Q x u₁ e δ n).coeff J *
        (ev K _ (rescalingCorrectionFamily p m u₁ e δ n) (monomial J 1)).coeff I =
      (φ (rescaledWittJet p m Q x u₁ e δ n)).coeff I := by
    conv_rhs => rw [(rescaledWittJet p m Q x u₁ e δ n).as_sum]
    rw [map_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp only [φ, η, ev, aeval_monomial, map_one, one_mul, MvPolynomial.algebraMap_eq, coeff_C_mul]
  have h2 : φ (rescaledWittJet p m Q x u₁ e δ n) = ev K _ (fun l =>
      WittVector.map φ.toRingHom (rescaledWittFamily p m x u₁ e δ n l)) Q := map_ev2 φ _ Q
  rw [h1, hEvalEq, h2]
  let wittRing := highIndexIdeal p m Γ n (Option ι) S
  let ψ := truncateQuotientHom (p := p) m wittRing
  let ψ' := ψ.comp (WittVector.map φ.toRingHom)
  have hMapC : ∀ s : WittVector p S, WittVector.map φ.toRingHom (WittVector.map C s) =
      WittVector.map C s := by
    intro s
    ext j
    simp [WittVector.map_coeff, φ]
  have hPsiY : ∀ o, ψ' (Y o) = ψ (η o) := by
    intro o
    refine (truncateQuotientHom_eq_iff m wittRing).2 fun j hj => ?_
    rw [WittVector.map_coeff, witt_variable_coeff_of_lt hj]
    simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    erw [aeval_X]
    rw [sub_self]
    exact zero_mem _
  have hh : ψ' h = ψ h := by
    have e1 : ψ' h = ψ (δ : WittVector p _) * ψ (WittVector.map C u₁) * ψ' (Y none) := by
      simp only [ψ', h, RingHom.comp_apply, map_mul, map_natCast, hMapC]
    rw [e1, hPsiY]
    simp only [h, map_mul]
    rfl
  let M' : CoordinateFamily p ι (CoordPolynomial S fun _ : Option ι => m + 1) := fun l =>
    WittVector.map C (x l) * truncatedOneAddZPow p h (e l) n * (1 + η (some l))
  have hP : ∀ l, ψ' (rescaledWittFamily p m x u₁ e δ n l) = ψ (M' l) := by
    intro l
    have hx : ψ' (WittVector.map C (x l)) = ψ (WittVector.map C (x l)) := by
      simp only [ψ', RingHom.comp_apply, hMapC]
    change ψ' (WittVector.map C (x l) * truncatedOneAddZPow p h (e l) n * (1 + Y (some l))) = _
    rw [map_mul, map_mul, map_add, map_one, hx, map_truncated_zpow, hh, hPsiY]
    simp only [M', h, map_mul, map_add, map_one, map_truncated_zpow, map_natCast]
  have hη : ∀ l, 1 + η (some l) =
      (1 + Y (some l) + (e l : WittVector p _) * h) * truncatedOneAddZPow p h (-e l) n := by
    intro l
    change 1 + ((1 + Y (some l) + (e l : WittVector p _) * h) * truncatedOneAddZPow p h (-e l) n - 1) = _
    ring
  let c : ι → WittVector p (CoordPolynomial S fun _ : Option ι => m + 1) := fun l =>
    (∑ i ∈ Finset.range ((e l).toNat + (-e l).toNat), (1 - (-h) ^ n) ^ i) * (-(-1) ^ n)
  have hM : ∀ l, M' l = A' l + A' l * (h ^ n * c l) := by
    intro l
    have hSumBound := truncated_zpow_mul_neg h (e l) n
    have hGeomSum := geom_sum_mul (1 - (-h) ^ n) ((e l).toNat + (-e l).toNat)
    have hneg : (-h) ^ n = (-1) ^ n * h ^ n := neg_pow h n
    simp only [M', A', c]
    rw [hη]
    have hB : ∃ B, B = WittVector.map C (x l) * (1 + Y (some l) +
        ((e l : ℤ) : WittVector p (CoordPolynomial S fun _ : Option ι => m + 1)) * h) := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ := hB
    rw [← hB]
    have hB' : WittVector.map C (x l) * truncatedOneAddZPow p h (e l) n * ((1 + Y (some l) +
        ((e l : ℤ) : WittVector p (CoordPolynomial S fun _ : Option ι => m + 1)) * h) *
          truncatedOneAddZPow p h (-e l) n) =
              B * (truncatedOneAddZPow p h (e l) n * truncatedOneAddZPow p h (-e l) n) := by
      rw [hB]; ring
    rw [hB']
    linear_combination B * hSumBound - B * hGeomSum -
      B * (∑ i ∈ Finset.range ((e l).toNat + (-e l).toNat), (1 - (-h) ^ n) ^ i) * hneg
  let Φ₁ : ℤ → Submodule K S := fun a => if a < 0 then ⊥ else ⊤
  have hΦ₁ : Monotone Φ₁ := by
    intro a b hab
    simp only [Φ₁]
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | (exfalso; omega)
  have hOneMem : (1 : S) ∈ Φ₁ 0 := by simp [Φ₁]
  have hSuperMulOne : ∀ a b, Φ₁ a * Φ₁ b ≤ Φ₁ (a + b) := by
    intro a b
    simp only [Φ₁]
    split_ifs <;> first | (exfalso; omega) | simp
  let ω : (CoordIndex fun _ : Option ι => m + 1) → ℤ := fun v => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)
  obtain ⟨hClosed, hMono, -⟩ := hSub p m K S (Option ι) Φ₁ ω hΦ₁ hOneMem hSuperMulOne
  have hC₁ : Closed2 (p := p) Φ₁ ω := ⟨hClosed, hMono⟩
  have hconst : ∀ s : WittVector p S, weightedCoeffBound Φ₁ ω 0 (WittVector.map C s) := fun s =>
    weighted_coeff_bound_map_const fun j _ => by
      have h1 := pow_nonneg (Int.natCast_nonneg p) j
      have h2 := Int.natCast_nonneg j
      have hnn : ¬ (-((p : ℤ) ^ j * (0 - 2 * j)) < 0) := by nlinarith
      simp only [Φ₁, hnn, ↓reduceIte]
      exact Submodule.mem_top
  have hBase4 : weightedCoeffBound Φ₁ ω 0 (1 : WittVector p (CoordPolynomial S fun _ : Option ι => m + 1)) := by
    have := hconst 1
    rwa [map_one] at this
  let boundedSub : Subring (WittVector p (CoordPolynomial S fun _ : Option ι => m + 1)) :=
    { carrier := {a | weightedCoeffBound Φ₁ ω 0 a}
      zero_mem' := weighted_coeff_bound_zero 0
      one_mem' := hBase4
      add_mem' := fun ha hb => (hC₁.1 0 _ _ ha hb).1
      neg_mem' := fun ha => (hC₁.1 0 _ _ ha ha).2
      mul_mem' := fun ha hb => (hC₁.2 0 0 _ _ ha hb).congr (add_zero 0) }
  have hGammaNonneg : (0 : ℤ) ≤ Γ := Int.natCast_nonneg Γ
  have hYBound : ∀ o, weightedCoeffBound Φ₁ ω Γ (Y o) := fun o => weighted_coeff_bound_variable hOneMem (fun _ => rfl) o
  have hYMem : ∀ o, Y o ∈ boundedSub := fun o => (hYBound o).mono hΦ₁ hGammaNonneg
  have hDeltaMem : (δ : WittVector p (CoordPolynomial S fun _ : Option ι => m + 1)) ∈ boundedSub := by
    have := hconst (δ : WittVector p S)
    rwa [map_natCast] at this
  have hHBound : weightedCoeffBound Φ₁ ω Γ h :=
    (hC₁.2 _ _ _ _ (hC₁.2 _ _ _ _ hDeltaMem (hconst u₁)) (hYBound none)).congr (by ring)
  have hHMem : h ∈ boundedSub := hHBound.mono hΦ₁ hGammaNonneg
  have hAMem : ∀ l, A' l ∈ boundedSub := by
    intro l
    have he : ((e l : ℤ) : WittVector p (CoordPolynomial S fun _ : Option ι => m + 1)) ∈ boundedSub := by
      have := hconst ((e l : ℤ) : WittVector p S)
      rwa [map_intCast] at this
    exact boundedSub.mul_mem (hconst _) (boundedSub.add_mem (boundedSub.add_mem boundedSub.one_mem (hYMem _)) (boundedSub.mul_mem he hHMem))
  have hc0 : ∀ l, c l ∈ boundedSub := fun l =>
    boundedSub.mul_mem (boundedSub.sum_mem fun i _ => boundedSub.pow_mem (boundedSub.sub_mem boundedSub.one_mem
      (boundedSub.pow_mem (boundedSub.neg_mem hHMem) n)) i) (boundedSub.neg_mem (boundedSub.pow_mem (boundedSub.neg_mem boundedSub.one_mem) n))
  have hE : ∀ l, ∀ j < m + 1, (A' l * (h ^ n * c l)).coeff j ∈ wittRing := by
    intro l j hj a ha
    have hg : weightedCoeffBound Φ₁ ω (0 + ((n : ℤ) * Γ + 0)) (A' l * (h ^ n * c l)) :=
      hC₁.2 _ _ _ _ (hAMem l) (hC₁.2 _ _ _ _ (weightedCoeffBound.pow hC₁ hBase4 hHBound n) (hc0 l))
    have hmem := hg j (by omega) a
    obtain ⟨hnn, -⟩ := nonneg_and_mem_of_conditional_mem hmem (Finsupp.mem_support_iff.1 ha)
    have hidx := index_eq_weight (p := p) (κ := Option ι) (by omega : 2 * m ≤ Γ) a
    have hpj : (1 : ℤ) ≤ (p : ℤ) ^ j :=
      one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    have hjm : (j : ℤ) ≤ m := by omega
    have hGammaMul : (n : ℤ) * (2 * m + 2) ≤ n * Γ := by
      have := Nat.mul_le_mul_left n hΓ
      exact_mod_cast this
    have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast hn
    have hmn : (m : ℤ) ≤ m * n := by nlinarith
    have hX : (n : ℤ) ≤ n * Γ - 2 * j := by linarith
    have hPowGrowth : (n : ℤ) * Γ - 2 * j ≤ (p : ℤ) ^ j * (n * Γ - 2 * j) := by
      nlinarith [mul_le_mul_of_nonneg_right hpj (by linarith : (0 : ℤ) ≤ n * Γ - 2 * j)]
    have hfin : (n : ℤ) ≤ index p m Γ a := by
      rw [hidx]
      have : Finsupp.weight ω a - (p : ℤ) ^ j * (0 + ((n : ℤ) * Γ + 0) - 2 * j) ≥ 0 := hnn
      simp only [zero_add, add_zero] at this
      linarith
    exact_mod_cast hfin
  have hPsiA : ∀ l, ψ (A' l) = ψ' (rescaledWittFamily p m x u₁ e δ n l) := by
    intro l
    have h0 : ψ (A' l * (h ^ n * c l)) = ψ 0 :=
      (truncateQuotientHom_eq_iff m wittRing).2 fun j hj => by simpa [WittVector.zero_coeff] using hE l j hj
    rw [hP, hM, map_add, h0, map_zero, add_zero]
  have hd := ev_sub_mem_of_reduction_eq wittRing A' (fun l => WittVector.map φ.toRingHom
    (rescaledWittFamily p m x u₁ e δ n l)) Q hPsiA
  by_contra hNonzero
  have hs : I ∈ (ev K _ A' Q - ev K _ (fun l => WittVector.map φ.toRingHom
      (rescaledWittFamily p m x u₁ e δ n l)) Q).support := by
    rw [MvPolynomial.mem_support_iff, coeff_sub]
    exact sub_ne_zero.2 hNonzero
  have := hd I hs
  omega

end ArithmeticCore.FixedDegree2
