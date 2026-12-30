module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Jets.ChartCoefficient.Weights

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four
open MvPolynomial AbcFoundations.WittJets.WittPolynomials
open AbcNumberFields.SharpDiscriminant.Core (Eqn)
open AbcNumberFields.SharpDiscriminant.Rat (Jet)

namespace ChartCoefficient

lemma linZero_smul (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (c : S) (d : μ → S) :
    linZero m (fun a => c * d a) = C c * linZero m d := by
  simp only [linZero, map_mul, Finset.mul_sum, mul_assoc]

def chartPoly {p : ℕ} [Fact p.Prime] {ι : Type} {Ω : Type} [CommRing Ω] (u v : WittVector p Ω) (M :
    ℕ) (e : ℤ)
    (l : ι) : MvPolynomial (Option ι) (WittVector p Ω) :=
  X none ^ e.toNat * X (some l) *
    (C v * ∑ i ∈ Finset.range (M + 1), (-(C v * (X none - C u))) ^ i) ^ (-e).toNat

lemma coeff_zero_eval {p : ℕ} [Fact p.Prime] {σ Ω : Type} [CommRing Ω]
    (xb : σ → WittVector p Ω) (P : MvPolynomial σ (WittVector p Ω)) :
    (eval xb P).coeff 0 = eval (fun o => (xb o).coeff 0) (MvPolynomial.map WittVector.constantCoeff
        P) := by
  rw [eval_map, ← WittVector.constantCoeff_apply, MvPolynomial.eval, coe_eval₂Hom, hom_eval₂]
  rfl

lemma eval_invSeries {σ Ω : Type} [CommRing Ω] (u₀ v₀ : Ω) (M : ℕ) (o : σ) (b : σ → Ω)
    (hb : b o = u₀) :
    eval b (∑ i ∈ Finset.range (M + 1), (-(C v₀ * (X o - C u₀))) ^ i) = 1 := by
  simp only [map_sum, map_pow, map_neg, map_mul, map_sub, eval_C, eval_X, hb, sub_self, mul_zero,
    neg_zero]
  rw [Finset.sum_eq_single 0 (fun i _ hi => zero_pow hi) (by simp)]
  simp

lemma eval_pderiv_invSeries {σ Ω : Type} [CommRing Ω] (u₀ v₀ : Ω) (M : ℕ)
    (hM : 1 ≤ M) (o : σ) (b : σ → Ω) (hb : b o = u₀) :
    eval b (pderiv o (∑ i ∈ Finset.range (M + 1), (-(C v₀ * (X o - C u₀))) ^ i)) = -v₀ := by
  classical
  simp only [map_sum, Derivation.leibniz_pow, map_neg, Derivation.leibniz, pderiv_C, map_sub,
      pderiv_X,
    Pi.single_eq_same, add_zero, sub_zero, smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast,
    eval_C, eval_X, hb, sub_self, mul_zero, neg_zero, map_pow, mul_one]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro i _ hi
    rcases Nat.lt_or_gt_of_ne hi with h | h
    · interval_cases i; simp
    · rw [zero_pow (by omega)]; simp
  · intro h; simp at h; omega

lemma pderiv_invSeries {σ Ω : Type} [CommRing Ω] (u₀ v₀ : Ω) (M : ℕ) (o o' : σ)
    (h : o' ≠ o) :
    pderiv o' (∑ i ∈ Finset.range (M + 1), (-(C v₀ * (X o - C u₀))) ^ i) = 0 := by
  classical
  simp [map_sum, h.symm]

lemma chart_linear (hL : LinearLaws) {p : ℕ} [Fact p.Prime] {m : ℕ} {ι μ Ω : Type} [Finite ι]
    [Fintype μ] [Field Ω] [CharP Ω p] (e : ι → ℤ) (x u' : Pt p ι Ω) (u v : WittVector p Ω)
    (y : Option ι → μ → Ω) (M : ℕ) (huv : u * v = 1)
    (hM : 1 ≤ M) (hxu : ∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) :
    Linear p m x (fun l a => (x l).coeff 0 * (y (some l) a + e l * y none a / u.coeff 0))
      (fun l => eval₂ (WittVector.map C) (fun o : Option ι => o.elim (deform m u (y none))
        fun l => deform m (u' l) fun a => (u' l).coeff 0 * y (some l) a) (chartPoly u v M (e l) l))
            ∧
    ∀ l, constantCoeff ((eval₂ (WittVector.map C) (fun o : Option ι => o.elim (deform m u (y none))
        fun l => deform m (u' l) fun a => (u' l).coeff 0 * y (some l) a) (chartPoly u v M (e l)
            l)).coeff 0) =
      (x l).coeff 0 := by
  have := Fintype.ofFinite ι
  classical
  set xb : Option ι → WittVector p Ω := fun o => o.elim u u' with hxb
  set Jb : Option ι → μ → Ω := fun o a => o.elim (y none a) fun l => (u' l).coeff 0 * y (some l) a
      with hJb
  set x'b : Option ι → WittVector p (O Ω fun _ : μ => m + 1) := fun o => o.elim (deform m u (y
      none))
    fun l => deform m (u' l) fun a => (u' l).coeff 0 * y (some l) a with hx'b
  obtain ⟨h1, h2⟩ := hL p m Ω (Option ι) μ xb Jb
  have h1' : Linear p m xb Jb x'b := by
    convert h1 using 1
    funext o
    rcases o with _ | l <;> rfl
  have hL2 := h2 x'b h1' ι fun l => chartPoly u v M (e l) l
  have hu0 : u.coeff 0 * v.coeff 0 = 1 := by
    have := congrArg (fun z => WittVector.constantCoeff z) huv
    simpa only [map_mul, map_one, WittVector.constantCoeff_apply] using this
  have hxe : ∀ l, eval xb (chartPoly u v M (e l) l) = x l := by
    intro l
    have h3 : eval xb (chartPoly u v M (e l) l) = u ^ (e l).toNat * u' l * v ^ (-e l).toNat := by
      simp only [chartPoly, map_mul, map_pow, eval_X, eval_C]
      rw [eval_invSeries u v M none xb rfl, mul_one]
      rfl
    rw [h3]
    calc u ^ (e l).toNat * u' l * v ^ (-e l).toNat
        = (x l * u ^ (-e l).toNat) * v ^ (-e l).toNat := by rw [hxu l]
      _ = x l * (u * v) ^ (-e l).toNat := by ring
      _ = x l := by rw [huv, one_pow, mul_one]
  set b0 : Option ι → Ω := fun o => (xb o).coeff 0 with hb0
  set F0 : ι → MvPolynomial (Option ι) Ω := fun l =>
    X none ^ (e l).toNat * X (some l) * (C (v.coeff 0) * ∑ i ∈ Finset.range (M + 1),
      (-(C (v.coeff 0) * (X none - C (u.coeff 0)))) ^ i) ^ (-e l).toNat with hF0
  have hmapF : ∀ l, MvPolynomial.map WittVector.constantCoeff (chartPoly u v M (e l) l) = F0 l := by
    intro l
    simp [chartPoly, hF0, map_sum, WittVector.constantCoeff_apply]
  have hx0 : ∀ l, (x l).coeff 0 = u.coeff 0 ^ (e l).toNat * (u' l).coeff 0 * v.coeff 0 ^ (-e
      l).toNat := by
    intro l
    rw [← hxe l, coeff_zero_eval, hmapF, hF0]
    simp only [map_mul, map_pow, eval_X, eval_C]
    rw [eval_invSeries (u.coeff 0) (v.coeff 0) M none (fun o => (xb o).coeff 0) rfl, mul_one]
    rfl
  refine ⟨?_, fun l => ?_⟩
  · have hJ : (fun i k => ∑ o, (eval xb (pderiv o (chartPoly u v M (e i) i))).coeff 0 * Jb o k) =
        fun l a => (x l).coeff 0 * (y (some l) a + e l * y none a / u.coeff 0) := by
      funext l a
      simp only [coeff_zero_eval, ← pderiv_map, hmapF]
      rw [Fintype.sum_option, Finset.sum_eq_single l]
      · have hs := eval_invSeries (u.coeff 0) (v.coeff 0) M none (fun o => (xb o).coeff 0) rfl
        have hd := eval_pderiv_invSeries (u.coeff 0) (v.coeff 0) M hM none (fun o => (xb o).coeff
            0) rfl
        have hz := pderiv_invSeries (u.coeff 0) (v.coeff 0) M none (some l) (by simp)
        simp only [hF0, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, pderiv_C, hz,
            map_add, map_mul,
          map_pow, smul_eq_mul, nsmul_eq_mul, eval_X, eval_C, map_natCast, hs, hd, smul_zero,
              mul_zero,
          add_zero, zero_add, mul_one]
        simp only [Pi.single_apply, ite_true, reduceCtorEq, ite_false, mul_zero, add_zero, zero_add,
          mul_one, hJb, hxb, Option.elim, hx0, map_one, map_zero]
        have hu : u.coeff 0 ≠ 0 := left_ne_zero_of_mul_eq_one hu0
        have hv : v.coeff 0 = (u.coeff 0)⁻¹ := eq_inv_of_mul_eq_one_right hu0
        rw [hv]
        rcases le_or_gt 0 (e l) with he | he
        · have h1 : (-e l).toNat = 0 := by omega
          obtain ⟨n, hn⟩ : ∃ n : ℕ, e l = n := ⟨(e l).toNat, (Int.toNat_of_nonneg he).symm⟩
          rw [h1, hn, Int.toNat_natCast]
          rcases n with _ | n
          · simp
          · simp only [pow_zero, Nat.cast_zero, zero_mul, mul_one, Nat.add_sub_cancel,
              Int.cast_natCast]
            field_simp
            ring
        · have h1 : (e l).toNat = 0 := by omega
          obtain ⟨n, hn⟩ : ∃ n : ℕ, e l = -n := ⟨(-e l).toNat, by omega⟩
          rw [h1, hn, neg_neg, Int.toNat_natCast]
          rcases n with _ | n
          · simp at hn; omega
          · simp only [pow_zero, Nat.cast_zero, zero_mul, one_mul, Nat.add_sub_cancel,
              Int.cast_neg, Int.cast_natCast]
            have hinv := mul_inv_cancel₀ hu
            field_simp
            push_cast
            linear_combination ((u' l).coeff 0 * ((n : Ω) + 1) * (u.coeff 0)⁻¹ ^ n * y none a) *
                hinv
      · intro l' _ hl'
        have hz := pderiv_invSeries (u.coeff 0) (v.coeff 0) M none (some l') (by simp)
        simp [hF0, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, hz, hl'.symm]
      · simp
    have hxf : (fun i => eval xb (chartPoly u v M (e i) i)) = x := funext hxe
    rw [hxf, hJ] at hL2
    exact hL2
  · have : ∀ P : MvPolynomial (Option ι) (WittVector p Ω), MvPolynomial.constantCoeff
      (WittVector.constantCoeff
        (eval₂ (WittVector.map C) x'b P)) = eval b0 (MvPolynomial.map WittVector.constantCoeff P)
            := by
      intro P
      rw [eval_map]
      change (MvPolynomial.constantCoeff.comp WittVector.constantCoeff) (eval₂ _ x'b P) = _
      rw [hom_eval₂]
      have hb : ∀ o, MvPolynomial.constantCoeff (WittVector.constantCoeff (x'b o)) = b0 o := by
        intro o
        rcases o with _ | l
        · simp [hx'b, WittVector.constantCoeff_apply, deform_coeff_zero, constantCoeff_linZero,
            hb0, hxb]
        · simp [hx'b, WittVector.constantCoeff_apply, deform_coeff_zero, constantCoeff_linZero,
            hb0, hxb]
      congr 1
      · ext c
        simp [WittVector.constantCoeff_apply, WittVector.map_coeff]
      · funext o; exact hb o
    rw [← hxe l, coeff_zero_eval, hmapF, ← WittVector.constantCoeff_apply, this, hmapF]

def weightFil (p : ℕ) (m : ℕ) (μ Ω : Type) [CommRing Ω] :
    WittJetsTheory.Fil (O Ω fun _ : μ => m + 1) where
  F γ :=
    { carrier := {P | ∀ a ∈ P.support, γ ≤ (monoWeight p m a : ℤ)}
      zero_mem' := by simp
      add_mem' := by
        classical
        intro P P' hP hP' a ha
        rcases Finset.mem_union.mp (support_add ha) with h | h
        · exact hP a h
        · exact hP' a h
      neg_mem' := by
        intro P hP a ha
        rw [support_neg] at ha
        exact hP a ha }
  one := by
    classical
    intro a ha
    have : a = 0 := by
      by_contra h'
      apply mem_support_iff.mp ha
      rw [coeff_one, ite_eq_right (Ne.symm h')]
    subst this
    simp [monoWeight]
  mul := by
    classical
    intro x y P P' hP hP' a ha
    obtain ⟨c₁, h₁, c₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul P P' ha)
    have h3 : monoWeight p m (c₁ + c₂) = monoWeight p m c₁ + monoWeight p m c₂ := by
      unfold monoWeight; rw [map_add]
    rw [h3]
    push_cast
    exact add_le_add (hP c₁ h₁) (hP' c₂ h₂)

lemma C_mem_weightFil {p : ℕ} {m : ℕ} {μ Ω : Type} [CommRing Ω] (r : Ω) :
    C r ∈ (weightFil p m μ Ω).F 0 := by
  classical
  intro a ha
  have : a = 0 := by
    by_contra h'
    apply mem_support_iff.mp ha
    rw [coeff_C, ite_eq_right (Ne.symm h')]
  subst this
  simp [monoWeight]

lemma pow_coeff_mem_highIdeal {p : ℕ} [Fact p.Prime] {m : ℕ} {μ Ω : Type} [CommRing Ω] (w n : ℕ)
    (hn : w < n) {z : WittVector p (O Ω fun _ : μ => m + 1)} (hz : WittJetsTheory.ComponentsInFiltration (weightFil p m μ Ω) 1 m
        z) :
    ∀ j < m + 1, (z ^ n).coeff j ∈ highIdeal p m μ Ω w := by
  intro j hj
  have h := hz.pow n j (Nat.lt_succ_iff.mp hj)
  rw [mem_highIdeal]
  intro a ha
  have h1 := h a ha
  have h2 : (1 : ℤ) ≤ (p : ℤ) ^ j := one_le_pow₀ (by exact_mod_cast (Nat.Prime.pos Fact.out))
  have h3 : (n : ℤ) * 1 * (p : ℤ) ^ j ≥ (n : ℤ) := by nlinarith
  have : (n : ℤ) ≤ (monoWeight p m a : ℤ) := le_trans h3 h1
  omega

lemma deform_sub_inFiltration_weightFil {p : ℕ} [Fact p.Prime] {m : ℕ} {μ Ω : Type} [Fintype μ] [CommRing Ω]
    (a : WittVector p Ω) (c : μ → Ω) :
    WittJetsTheory.ComponentsInFiltration (weightFil p m μ Ω) 1 m (deform m a c - WittVector.map C a) := by
  classical
  rw [deform, add_sub_cancel_left]
  have hC : ∀ r : Ω, C r ∈ (weightFil p m μ Ω).F 0 := C_mem_weightFil
  have huni : ∀ k : μ, WittJetsTheory.ComponentsInFiltration (weightFil p m μ Ω) 1 m (uni p (fun _ : μ => m + 1) Ω k) := by
    intro k j hj a ha
    simp only [uni, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj)] at ha
    have ha2 : a ∈ ({Finsupp.single _ 1} : Finset _) := support_monomial_subset ha
    rw [Finset.mem_singleton] at ha2
    subst ha2
    unfold monoWeight levelWeight
    erw [Finsupp.weight_single]
    simp only [one_mul, smul_eq_mul]
    push_cast
    have : (1 : ℤ) ≤ ((m + 1 - j : ℕ) : ℤ) := by omega
    nlinarith [pow_pos (show (0 : ℤ) < p by exact_mod_cast (Nat.Prime.pos Fact.out)) j]
  refine Finset.sum_induction _ (WittJetsTheory.ComponentsInFiltration (weightFil p m μ Ω) 1 m) (fun _ _ h h' => h.add h') ?_ ?_
  · intro j _ a ha; simp at ha
  · intro k _
    have := (WittJetsTheory.ComponentsInFiltration.teich (m := m) (p := p) (hC (c k))).mul (huni k)
    simpa using this

lemma map_C_inFiltration_weightFil {p : ℕ} [Fact p.Prime] {m : ℕ} {μ Ω : Type} [CommRing Ω] (v : WittVector p Ω) :
    WittJetsTheory.ComponentsInFiltration (weightFil p m μ Ω) 0 m (WittVector.map (C : Ω →+* O Ω fun _ : μ => m + 1) v) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact C_mem_weightFil _

lemma chart_relation {p : ℕ} [Fact p.Prime] {m : ℕ} {ι μ Ω : Type} [Fintype μ] [Field Ω]
    (e : ι → ℤ) (u' : Pt p ι Ω) (u v : WittVector p Ω) (y : Option ι → μ → Ω) (w : ℕ) (huv : u * v
        = 1)
    (l : ι) :
    Eqn (m + 1) (WittVector.map (Ideal.Quotient.mk (highIdeal p m μ Ω w))
        (eval₂ (WittVector.map C) (fun o : Option ι => o.elim (deform m u (y none))
          fun l => deform m (u' l) fun a => (u' l).coeff 0 * y (some l) a) (chartPoly u v (w + 1)
              (e l) l) *
          deform m u (y none) ^ (-e l).toNat))
      (WittVector.map (Ideal.Quotient.mk (highIdeal p m μ Ω w))
        (deform m u (y none) ^ (e l).toNat * deform m (u' l) fun a => (u' l).coeff 0 * y (some l)
            a)) := by
  set U := deform m u (y none) with hU
  set U' := deform m (u' l) fun a => (u' l).coeff 0 * y (some l) a with hU'
  set z := WittVector.map (C : Ω →+* O Ω fun _ : μ => m + 1) v * (U - WittVector.map C u) with hz
  set mk := Ideal.Quotient.mk (highIdeal p m μ Ω w)
  set φ := (WittVector.truncate (p := p) (m + 1)).comp (WittVector.map mk) with hφ
  have hzI : WittJetsTheory.ComponentsInFiltration (weightFil p m μ Ω) 1 m z := by
    have := (map_C_inFiltration_weightFil (m := m) (μ := μ) v).mul (deform_sub_inFiltration_weightFil (m := m) u (y none))
    simpa using this
  have hz0 : φ ((-z) ^ (w + 2)) = 0 := by
    have h1 : Eqn (m + 1) (WittVector.map mk (z ^ (w + 2))) 0 := by
      intro j hj
      rw [WittVector.map_coeff, WittVector.zero_coeff, Ideal.Quotient.eq_zero_iff_mem]
      exact pow_coeff_mem_highIdeal w (w + 2) (by omega) hzI j hj
    rw [eqn_iff, map_zero] at h1
    rw [neg_pow, map_mul, hφ, RingHom.comp_apply, RingHom.comp_apply, h1, mul_zero]
  have hgU : (WittVector.map C v * ∑ i ∈ Finset.range (w + 1 + 1), (-z) ^ i) * U = 1 - (-z) ^ (w +
      2) := by
    have h1 : WittVector.map (C : Ω →+* O Ω fun _ : μ => m + 1) v * U = 1 + z := by
      rw [hz, mul_sub, ← map_mul, mul_comm v u, huv, map_one]; ring
    have := mul_neg_geom_sum (-z) (w + 2)
    rw [sub_neg_eq_add] at this
    rw [← this, ← h1]; ring
  have hE : eval₂ (WittVector.map C) (fun o : Option ι => o.elim U fun l => deform m (u' l)
      fun a => (u' l).coeff 0 * y (some l) a) (chartPoly u v (w + 1) (e l) l) =
      U ^ (e l).toNat * U' * (WittVector.map C v * ∑ i ∈ Finset.range (w + 1 + 1), (-z) ^ i) ^ (-e
          l).toNat := by
    simp [chartPoly, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, eval₂_sum, eval₂_neg, eval₂_sub, hz,
        hU']
  rw [eqn_iff]
  change φ _ = φ _
  rw [hE, mul_assoc, ← mul_pow, hgU, map_mul, map_pow, map_sub, map_one, hz0, sub_zero, one_pow,
      mul_one]

lemma chart_point (hL : LinearLaws) {p : ℕ} [Fact p.Prime] {m : ℕ} {ι μ Ω : Type} [Finite ι]
    [Fintype μ] [Field Ω] [CharP Ω p] (e : ι → ℤ) (x u' : Pt p ι Ω) (u : WittVector p Ω)
    (y : Option ι → μ → Ω) (w : ℕ) (hu : u.coeff 0 ≠ 0)
    (hxu : ∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) :
    ∃ x' : Pt p ι (O Ω fun _ : μ => m + 1),
      Linear p m x (fun l a => (x l).coeff 0 * (y (some l) a + e l * y none a / u.coeff 0)) x' ∧
      (∀ l, constantCoeff ((x' l).coeff 0) = (x l).coeff 0) ∧
      ∀ l, Eqn (m + 1)
        (WittVector.map (Ideal.Quotient.mk (highIdeal p m μ Ω w)) (x' l * deform m u (y none) ^ (-e
            l).toNat))
        (WittVector.map (Ideal.Quotient.mk (highIdeal p m μ Ω w))
          (deform m u (y none) ^ (e l).toNat * deform m (u' l) fun a => (u' l).coeff 0 * y (some l)
              a)) := by
  have := Fintype.ofFinite ι
  obtain ⟨v, huv⟩ := (WittVector.isUnit_of_coeff_zero_ne_zero u hu).exists_right_inv
  obtain ⟨hlin, h0⟩ := chart_linear (m := m) hL e x u' u v y (w + 1) huv (Nat.succ_le_succ
      (Nat.zero_le w)) hxu
  exact ⟨_, hlin, h0, fun l => chart_relation e u' u v y w huv l⟩


end ChartCoefficient

end AbcNumberFields.V.Four
