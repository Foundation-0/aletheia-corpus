import ZilberPink.Siegel.AuxiliaryFunction.Steps.Part05

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.ScaleAuxiliaryFunction
open Polynomial

variable {L P : Type} [Field L] [CharZero L] [CommRing P] {n : ℕ} {T : Fin (n + 1) → L} {O : ValuationSubring L}

abbrev yy (T : Fin (n + 1) → L) : Fin n → L := fun i => T i.succ
def jQ {σ : Type} (T : σ → L) : MvPolynomial σ ℚ →+* L :=
  (MvPolynomial.aeval T : MvPolynomial σ ℚ →ₐ[ℚ] L).toRingHom
@[simp] theorem ratEval_apply₂ {σ : Type} (T : σ → L) (f : MvPolynomial σ ℚ) : jQ T f = MvPolynomial.aeval T f := rfl
theorem ratEval_mem {σ S : Type} [SetLike S L] [SubringClass S L] (A : S) {x : σ → L} (hx : ∀ i, x i ∈ A)
    (hq : ∀ q : ℚ, (q : L) ∈ A) (f : MvPolynomial σ ℚ) : jQ x f ∈ A := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa using hq a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul]; exact mul_mem hp (by simpa using hx i)
theorem frac_jQ_of_algebraicIndependent {σ : Type} {y y' : σ → L} (h : AlgebraicIndependent ℚ y') (h1 : ∀ i, y' i = y i ∨ y' i = (y i)⁻¹) :
    Frac (K0 y) (jQ y') := by
  refine frac_of (algebraicIndependent_iff_injective_aeval.1 h) (ratEval_mem _ (fun i => ?_) (SubfieldClass.ratCast_mem _))
    fun i => ?_
  · rcases h1 i with e | e <;> rw [e]
    exacts [T_K0 y i, inv_mem (T_K0 y i)]
  · have : y' i ∈ Subfield.closure (Set.range (jQ y')) := Subfield.subset_closure ⟨MvPolynomial.X i, by simp⟩
    rcases h1 i with e | e <;> rw [e] at this
    exacts [this, inv_mem_iff.1 this]
theorem isUnit_natCast_mvPolynomial_rat {σ : Type} (m : ℕ) (h : m ≠ 0) : IsUnit (m : MvPolynomial σ ℚ) := by
  simpa using (Ne.isUnit (Nat.cast_ne_zero.2 h : (m : ℚ) ≠ 0)).map (MvPolynomial.C (σ := σ) (R := ℚ))

structure IsCentredTrivialValuation (T : Fin (n + 1) → L) (O : ValuationSubring L) : Prop where
  ne : T 0 ≠ 0
  lt : O.valuation (T 0) < 1
  one : ∀ c ∈ K0 (yy T), c ≠ 0 → O.valuation c = 1

theorem IsCentredTrivialValuation.mem (h : IsCentredTrivialValuation T O) {c : L} (hc : c ∈ K0 (yy T)) : c ∈ O := by
  by_cases h0 : c = 0
  · rw [h0]; exact zero_mem O
  · exact (O.valuation_le_one_iff _).1 (h.one c hc h0).le
theorem IsCentredTrivialValuation.eq (h : IsCentredTrivialValuation T O) {a c c' : L} (hc : c ∈ K0 (yy T)) (hc' : c' ∈ K0 (yy T)) (l : O.valuation (a - c) < 1)
    (l' : O.valuation (a - c') < 1) : c = c' := by
  by_contra hn
  have := O.valuation.map_sub_lt l' l
  rw [sub_sub_sub_cancel_left, h.one _ (sub_mem hc hc') (sub_ne_zero.2 hn)] at this
  exact lt_irrefl _ this
theorem k_le (T : Fin (n + 1) → L) : K0 (yy T) ≤ K0 T :=
  IntermediateField.adjoin.mono _ _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨i.succ, rfl⟩)

def k0 (n : ℕ) : MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] MvPolynomial (Fin n) ℤ :=
  MvPolynomial.aeval (Fin.cons 0 MvPolynomial.X)
theorem k0_zero : k0 n (MvPolynomial.X 0) = 0 := by simp [k0]
theorem k0_succ (i : Fin n) : k0 n (MvPolynomial.X i.succ) = MvPolynomial.X i := by simp [k0]
theorem k0_dvd (J : MvPolynomial (Fin (n + 1)) ℤ) :
    MvPolynomial.X 0 ∣ J - MvPolynomial.rename Fin.succ (k0 n J) := by
  induction J using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, add_sub_add_comm]; exact dvd_add hp hq
  | mul_X p i hp =>
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [k0_zero]
    · rw [map_mul, k0_succ, map_mul, MvPolynomial.rename_X, ← sub_mul]; exact hp.mul_right _
theorem k0_rename (F : MvPolynomial (Fin n) ℤ) : k0 n (MvPolynomial.rename Fin.succ F) = F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp, MvPolynomial.rename_X, k0_succ]
theorem k0_ne {J : MvPolynomial (Fin (n + 1)) ℤ} (h : ¬ MvPolynomial.X 0 ∣ J) : k0 n J ≠ 0 := fun e =>
  h (by simpa [e] using k0_dvd J)
theorem jZ_yy_eq_jZ_rename_succ (F : MvPolynomial (Fin n) ℤ) : intPolyEval (yy T) F = intPolyEval T (MvPolynomial.rename Fin.succ F) := by
  rw [jZ_eq_aeval, jZ_eq_aeval, MvPolynomial.aeval_rename]; rfl
theorem algebraicIndependent_yy (h : AlgebraicIndependent ℚ T) : AlgebraicIndependent ℚ (yy T) := h.comp _ (Fin.succ_injective n)

theorem Over.zp (h : AlgebraicIndependent ℚ T) (hO : Over (intPolyEval T) (MvPolynomial.X 0) O) : IsCentredTrivialValuation T O := by
  have u : ∀ F, F ≠ 0 → O.valuation (intPolyEval (yy T) F) = 1 := fun F hF => by
    rw [jZ_yy_eq_jZ_rename_succ]
    refine hO.unit fun d => hF ?_
    have := map_dvd (k0 n) d
    rwa [k0_zero, k0_rename, zero_dvd_iff] at this
  refine ⟨h.ne_zero 0, (disc_valuation_of_over h hO).lt, fun c hc h0 => ?_⟩
  have hF := frac_jZ_of_algebraicIndependent (algebraicIndependent_yy h)
  obtain ⟨x, y, hy, e⟩ := hF.frac ⟨c, hc⟩
  have hx : x ≠ 0 := by rintro rfl; exact mul_ne_zero h0 (hF.ne hy) (e.trans (map_zero _))
  have := congrArg O.valuation e
  rwa [map_mul, u x hx, u y hy, mul_one] at this
theorem Over.valuation_jZ_sub_jZ_lt_one (hO : Over (intPolyEval T) (MvPolynomial.X 0) O) (J : MvPolynomial (Fin (n + 1)) ℤ) :
    O.valuation (intPolyEval T J - intPolyEval (yy T) (k0 n J)) < 1 := by
  rw [jZ_yy_eq_jZ_rename_succ, ← map_sub]; exact (hO _).2.2 (k0_dvd J)

abbrev jX (j : P →+* L) (s : L) : P[X] →+* L := eval₂RingHom j s
variable {j : P →+* L} {s : L}
theorem polyEval_X₂ : jX j s X = s := eval₂_X _ _
theorem polyEval_C (x : P) : jX j s (C x) = j x := eval₂_C _ _
theorem jX_mem_subring {S : Type} [SetLike S L] [SubringClass S L] (A : S) (h : ∀ x, j x ∈ A) (hs : s ∈ A) (x : P[X]) :
    jX j s x ∈ A := by
  induction x using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial m a => rw [coe_eval₂RingHom, eval₂_monomial]; exact mul_mem (h a) (pow_mem hs m)
theorem Frac.k (hκ : Frac (K0 (yy T)) j) (x : P) : j x ∈ K0 (yy T) := by
  obtain ⟨b, hb⟩ := hκ.mem x; rw [hb]; exact b.2

theorem IsCentredTrivialValuation.over (h : IsCentredTrivialValuation T O) (hκ : Frac (K0 (yy T)) j) (hs : O.valuation s < 1) : Over (jX j s) X O := by
  have m := jX_mem_subring O (fun x => h.mem (hκ.k x)) ((O.valuation_le_one_iff _).1 hs.le)
  have l : ∀ x, O.valuation (jX j s (X * x)) < 1 := fun x => by
    rw [map_mul, map_mul, polyEval_X₂]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (m x))) hs
  refine fun x => ⟨m x, fun hx => ?_, by rintro ⟨y, rfl⟩; exact l y⟩
  obtain ⟨y, hy⟩ := X_dvd_sub_C (p := x)
  have := l y
  rw [← hy, map_sub, polyEval_C] at this
  exact X_dvd_iff.2 (hκ.inj ((h.eq (hκ.k _) (zero_mem _) this (by rwa [sub_zero])).trans (map_zero j).symm))

variable [IsDomain P] [UniqueFactorizationMonoid P]

theorem IsCentredTrivialValuation.frac (h : IsCentredTrivialValuation T O) (hκ : Frac (K0 (yy T)) j) (hs : O.valuation s < 1) (hK : s ∈ K0 T) {c : P}
    (hc : T 0 = j c * s) : Frac (K0 T) (jX j s) := by
  have s0 : s ≠ 0 := by rintro rfl; exact h.ne (by rw [hc, mul_zero])
  have m : ∀ x, jX j s x ∈ Subfield.closure (Set.range (jX j s)) := fun x => Subfield.subset_closure ⟨x, rfl⟩
  refine frac_of ((injective_iff_map_eq_zero _).2 fun x hx => ?_) (jX_mem_subring _ (fun x => k_le T (hκ.k x)) hK)
    (Fin.cases ?_ fun i => ?_)
  · by_contra h0
    obtain ⟨k, a, ha, rfl⟩ := WfDvdMonoid.max_power_factor h0 prime_X.irreducible
    rw [map_mul, map_pow, polyEval_X₂] at hx
    have := (h.over hκ hs).unit ha
    rw [(mul_eq_zero.1 hx).resolve_left (pow_ne_zero k s0), map_zero] at this
    exact zero_ne_one this
  · have := m (C c * X)
    rwa [map_mul, polyEval_C, polyEval_X₂, ← hc] at this
  · obtain ⟨x, y, hy, e⟩ := hκ.frac ⟨_, T_K0 (yy T) i⟩
    have := div_mem (m (C x)) (m (C y))
    rwa [polyEval_C, polyEval_C, ← e, mul_div_cancel_right₀ _ (hκ.ne hy)] at this

theorem IsCentredTrivialValuation.res_rat (h : IsCentredTrivialValuation T O) (hκ : Frac (K0 (yy T)) j) (b : K0 T) (hb : (b : L) ∈ O) :
    ∃ c ∈ K0 (yy T), O.valuation (b - c) < 1 := by
  have hO := h.over hκ h.lt
  obtain ⟨x, y, -, e, hr⟩ := (h.frac hκ h.lt (T_K0 T 0) (c := 1) (by simp)).red b
  have y0 : j (y.coeff 0) ≠ 0 := hκ.ne fun e => hr X O prime_X hO hb (X_dvd_iff.2 e)
  have hx := (hO _).2.2 (X_dvd_sub_C (p := x))
  have hy := (hO _).2.2 (X_dvd_sub_C (p := y))
  rw [map_sub, polyEval_C] at hx hy
  refine ⟨_, div_mem (hκ.k (x.coeff 0)) (hκ.k (y.coeff 0)), ?_⟩
  have e' : (b : L) - j (x.coeff 0) / j (y.coeff 0) =
      (jX j (T 0) x - j (x.coeff 0) - b * (jX j (T 0) y - j (y.coeff 0))) / j (y.coeff 0) := by
    rw [← e]; change _ = ((b : L) * _ - _ - _) / _; field_simp; ring
  rw [e', map_div₀, h.one _ (hκ.k _) y0, div_one]
  refine O.valuation.map_sub_lt hx ?_
  rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 hb)) hy

theorem res_zero (a : O) : IsLocalRing.residue O a = 0 ↔ O.valuation a < 1 :=
  (IsLocalRing.residue_eq_zero_iff a).trans (O.valuation_lt_one_iff a)

theorem IsCentredTrivialValuation.res_int (h : IsCentredTrivialValuation T O) (hκ : Frac (K0 (yy T)) j) (hs : O.valuation s < 1) {b c : L}
    (hb : (jX j s).IsIntegralElem b) (hc : c ∈ K0 (yy T)) (l : O.valuation (b - c) < 1) : ∃ r, j r = c := by
  have hO := h.over hκ hs
  have bO : b ∈ O := (int_iff _).1 hb O fun x => (hO x).1
  let ρ := IsLocalRing.residue O
  let j' : P[X] →+* O := (jX j s).codRestrict O fun x => (hO x).1
  let ι : K0 (yy T) →+* O := (algebraMap (K0 (yy T)) L).codRestrict O fun x => h.mem x.2
  let jk : P →+* K0 (yy T) := j.codRestrict _ hκ.k
  have e : ρ.comp j' = (ρ.comp ι).comp (jk.comp constantCoeff) := RingHom.ext fun x => by
    change ρ (j' x) = ρ (ι (jk (x.coeff 0)))
    rw [← sub_eq_zero, ← map_sub, res_zero]
    have := (hO _).2.2 (X_dvd_sub_C (p := x))
    rwa [map_sub, polyEval_C] at this
  obtain ⟨Q, hQ, h0⟩ := hb
  have h1 : Q.eval₂ j' ⟨b, bO⟩ = 0 := Subtype.ext ((hom_eval₂ Q j' O.subtype _).trans h0)
  have h2 : ρ ⟨b, bO⟩ = (ρ.comp ι) ⟨c, hc⟩ := by
    change _ = ρ (ι _); rw [← sub_eq_zero, ← map_sub, res_zero]; exact l
  have h3 := hom_eval₂ Q j' ρ ⟨b, bO⟩
  rw [h1, map_zero, e, h2, ← hom_eval₂] at h3
  have h4 := (map_eq_zero _).1 h3.symm
  refine hκ.mem_of_int (b := ⟨c, hc⟩) ⟨Q.map constantCoeff, hQ.map _, ?_⟩
  rw [eval₂_map]
  exact (hom_eval₂ Q (jk.comp constantCoeff) (algebraMap (K0 (yy T)) L) _).symm.trans (by rw [h4, map_zero])

theorem IsCentredTrivialValuation.grow (ext : IntegralHomExtension₂) (h : IsCentredTrivialValuation T O) (hT : AlgebraicIndependent ℚ T) {a : L} {D : ℕ} {B : ℝ} (ha : HasPolyHouseBound T a D B)
    {F : MvPolynomial (Fin n) ℤ} (l : O.valuation (a - intPolyEval (yy T) F) < 1) : PS F D B := by
  intro t r h1 h2
  have hκ := frac_jQ_of_algebraicIndependent (y := yy T) (algebraicIndependent_yy hT) fun _ => .inl rfl
  have hO := h.over hκ h.lt
  have hi : ∀ b ∈ IntegralClosureRat T, (jX (jQ (yy T)) (T 0)).IsIntegralElem b := fun b hb => (int_iff _).2 fun V hV =>
    mem_integralClosureRat.1 hb V (Fin.cases (by simpa using hV X) fun i => by simpa using hV (C (MvPolynomial.X i)))
      fun q => by simpa using hV (C (MvPolynomial.C q))
  let ρ : IntegralClosureRat T →+* IsLocalRing.ResidueField O := (IsLocalRing.residue O).comp
    ((IntegralClosureRat T).subtype.codRestrict O fun b => (int_iff _).1 (hi b b.2) O fun x => (hO x).1)
  have hρ : ∀ b : IntegralClosureRat T, ρ.rangeRestrict b = 0 ↔ O.valuation (b : L) < 1 := fun b =>
    Subtype.ext_iff.trans (res_zero _)
  let jq : (MvPolynomial (Fin n) ℚ)[X] →+* IntegralClosureRat T := (jX (jQ (yy T)) (T 0)).codRestrict _
    (jX_mem_subring _ (ratEval_mem _ (fun i => apply_mem_integralClosureRat T _) (ratCast_mem_integralClosureRat T)) (apply_mem_integralClosureRat T 0))
  obtain ⟨ψ, hψ⟩ := ext _ _ ℂ (ρ.rangeRestrict.comp jq) ((jQ t).comp constantCoeff)
    (RingHom.IsIntegral.trans _ _ (fun b => by
      obtain ⟨Q, hQ, h0⟩ := hi b b.2
      exact ⟨Q, hQ, Subtype.ext ((hom_eval₂ Q jq (IntegralClosureRat T).subtype _).trans h0)⟩)
      (RingHom.isIntegral_of_surjective _ ρ.rangeRestrict_surjective)) fun x hx => by
        have := X_dvd_iff.1 ((hO x).2.1 ((hρ (jq x)).1 hx))
        change jQ t (x.coeff 0) = 0
        rw [this, map_zero]
  have v1 : ∀ x, val (ψ.comp ρ.rangeRestrict) (jX (jQ (yy T)) (T 0) x) = jQ t (x.coeff 0) := fun x =>
    (val_coe _ (jq x)).trans (RingHom.congr_fun hψ x)
  have v2 : ∀ i, val (ψ.comp ρ.rangeRestrict) (yy T i) = t i := fun i => by simpa using v1 (C (MvPolynomial.X i))
  have v3 : val (ψ.comp ρ.rangeRestrict) (T 0) = 0 := by simpa using v1 X
  have := ha.2 (ψ.comp ρ.rangeRestrict) r h1 (Fin.cases (by rw [v3, norm_zero]; linarith) fun i => (v2 i).symm ▸ h2 i)
  have m : intPolyEval (yy T) F ∈ IntegralClosureRat T := aeval_mem _ (fun i => apply_mem_integralClosureRat T _) F
  have e := val_sub (ψ.comp ρ.rangeRestrict) ha.aq m
  rw [val_of _ (sub_mem ha.aq m), RingHom.comp_apply, (hρ _).2 l, map_zero, eq_comm, sub_eq_zero, jZ_eq_aeval,
    val_aeval _ fun i => apply_mem_integralClosureRat T _] at e
  simp only [v2] at e
  rwa [e] at this

variable (δ : Derivation ℤ L L)

theorem der_rat (q : ℚ) : δ q = 0 := by
  rw [Rat.cast_def, δ.leibniz_div, δ.map_intCast, δ.map_natCast]; simp
theorem der_k (h : ∀ i, i ≠ 0 → δ (T i) = 0) {c : L} (hc : c ∈ K0 (yy T)) : δ c = 0 := by
  induction hc using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h _ i.succ_ne_zero
  | algebraMap x => exact der_rat δ x
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | inv x _ hx => rw [δ.leibniz_inv, hx, smul_zero]
  | mul x y _ _ hx hy => rw [δ.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
theorem derivation_jX (h : ∀ x, δ (j x) = 0) (hs : δ s = s) (x : P[X]) : δ (jX j s x) = jX j s (X * derivative x) := by
  induction x using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, mul_add, hp, hq]
  | monomial m a =>
    rw [derivative_monomial, map_mul, polyEval_X₂, coe_eval₂RingHom, eval₂_monomial, eval₂_monomial, δ.leibniz, h,
      δ.leibniz_pow, hs, map_mul, map_natCast]
    simp only [smul_eq_mul, nsmul_eq_mul]; ring

variable [IsAlgClosed L] [Algebra.IsAlgebraic (K0 T) L]

theorem comap_mem {V : ValuationSubring L} (g : L ≃ₐ[K0 T] L) {a : L} (ha : a ∈ K0 T) (h : a ∈ V) :
    a ∈ V.comap (g : L →+* L) := ValuationSubring.mem_comap.2 (by
  have : g a = a := g.commutes ⟨a, ha⟩
  rwa [RingHom.coe_coe, this])

theorem IsCentredTrivialValuation.pole (h : IsCentredTrivialValuation T O) (hκ : Frac (K0 (yy T)) j) (hQ : ∀ m : ℕ, m ≠ 0 → IsUnit (m : P))
    (d0 : δ (T 0) = T 0) (d1 : ∀ i, i ≠ 0 → δ (T i) = 0) {w w₀ f c : L} (hw : w ∈ K0 T) (hw₀ : w₀ ∈ K0 (yy T))
    (w0 : w₀ ≠ 0) (hww : O.valuation (w - w₀) < 1)
    (hwI : ∀ V : ValuationSubring L, (∀ x, j x ∈ V) → T 0 ∈ V → w ∈ V)
    (hf : ∀ V : ValuationSubring L, (∀ x, j x ∈ V) → T 0 ∈ V → f ∈ V) (Λ : Finset (ℕ × ℕ)) (k : ℕ)
    (hD : ∀ V : ValuationSubring L, (∀ x, j x ∈ V) → T 0 ∈ V → (T 0 * w)⁻¹ ∈ V → DD δ Λ f ∈ V)
    (hO : ∀ g : L ≃ₐ[K0 T] L, O.valuation (g (DD δ Λ f)) ≤ O.valuation (T 0) ^ k)
    {ι : Type} (B : Finset ι) (g : ι → L ≃ₐ[K0 T] L) (hc : c ∈ K0 (yy T))
    (l : O.valuation (∑ i ∈ B, g i (DD δ Λ f) / T 0 ^ k - c) < 1) : ∃ r, j r = w₀ ^ k * c := by
  obtain ⟨J, hJ⟩ := (h.frac hκ h.lt (T_K0 T 0) (c := 1) (by simp)).mem_of_int (b := ⟨w, hw⟩)
    ((int_iff _).2 fun V hV => hwI V (fun x => by simpa using hV (C x)) (by simpa using hV X))
  change _ = w at hJ
  have e0 : j (J.coeff 0) = w₀ := h.eq (hκ.k _) hw₀ (by
    have := ((h.over hκ h.lt) _).2.2 (X_dvd_sub_C (p := J))
    rwa [map_sub, polyEval_C, hJ] at this) hww
  set c₀ := J.coeff 0
  have u0 := h.one _ hw₀ w0
  obtain ⟨s, hs⟩ : ∃ s, T 0 = w₀ * s := ⟨T 0 / w₀, by field_simp⟩
  have s0 : s ≠ 0 := by rintro rfl; exact h.ne (by rw [hs, mul_zero])
  have sK : s ∈ K0 T := by
    have := div_mem (T_K0 T 0) (k_le T hw₀)
    rwa [hs, mul_div_cancel_left₀ _ w0] at this
  have vs : O.valuation s = O.valuation (T 0) := by rw [hs, map_mul, u0, one_mul]
  have ds : δ s = s := by
    rw [hs, δ.leibniz, der_k δ d1 hw₀, smul_zero, add_zero, smul_eq_mul] at d0
    exact mul_left_cancel₀ w0 d0
  have ls := vs.trans_lt h.lt
  have hF := h.frac hκ ls sK (c := c₀) (by rw [e0, hs])
  have hX := h.over hκ ls
  have dj := derivation_jX δ (fun x => der_k δ d1 (hκ.k x)) ds
  have hK := hF.der δ fun x => ⟨_, dj x⟩
  have z1 : jX j s (C c₀ * X) = T 0 := by rw [map_mul, polyEval_C, polyEval_X₂, e0, hs]
  set Jt : P[X] := 1 + X * J.divX.comp (C c₀ * X) with hJt
  have ew : w = w₀ * jX j s Jt := by
    have : jX j s (J.divX.comp (C c₀ * X)) = jX j (T 0) J.divX := by rw [← z1]; exact eval₂_comp _
    rw [hJt, map_add, map_mul, this, map_one, polyEval_X₂, ← hJ]
    conv_lhs => rw [← divX_mul_X_add J, map_add, map_mul, polyEval_X₂, polyEval_C, e0]
    linear_combination jX j (T 0) J.divX * hs
  have hQ' : ∀ m : ℕ, m ≠ 0 → IsUnit (m : P[X]) := fun m hm => by simpa using (hQ m hm).map (C (R := P))
  have Jt0 : Jt ≠ 0 := fun e => by simpa [hJt] using congrArg (coeff · 0) e
  have inO : ∀ g : L ≃ₐ[K0 T] L, g (DD δ Λ f) / s ^ k ∈ O := fun g => by
    rw [← O.valuation_le_one_iff, map_div₀, map_pow, vs]; exact div_le_one_of_le₀ (hO g) zero_le
  obtain ⟨m, hm⟩ := hF.clear hQ' (a := ∑ i ∈ B, g i (DD δ Λ f) / s ^ k) Jt0 fun π hπ dJ => by
    suffices ∃ V, Over (jX j s) π V ∧ ∀ g : L ≃ₐ[K0 T] L, g (DD δ Λ f) / s ^ k ∈ V by
      obtain ⟨V, h1, h2⟩ := this
      refine ⟨V, h1, fun g' => ?_⟩
      have : g' s = s := g'.commutes ⟨s, sK⟩
      simp only [map_sum, map_div₀, map_pow, this]
      exact sum_mem fun i _ => h2 (g' * g i)
    by_cases dX : π ∣ X
    · exact ⟨O, hX.assoc prime_X hπ dX, inO⟩
    obtain ⟨V, hV⟩ := over_holds _ L (jX j s) π hF.inj hπ
    refine ⟨V, hV, fun g => mem_of_mul (w := s ^ k) (by
      have := hV.unit dX
      rw [polyEval_X₂] at this; rw [map_pow, this, one_pow]) ?_⟩
    rw [mul_div_cancel₀ _ (pow_ne_zero k s0)]
    have m1 : ∀ x, j x ∈ V.comap (g : L →+* L) := fun x => comap_mem g (k_le T (hκ.k x)) (by simpa using (hV (C x)).1)
    have m2 : T 0 ∈ V.comap (g : L →+* L) := comap_mem g (T_K0 T 0) (z1 ▸ (hV _).1)
    by_cases dC : π ∣ C c₀
    · obtain ⟨q, hq⟩ := hF.mem π
      have c0 : c₀ ≠ 0 := fun e => w0 (by rw [← e0, e, map_zero])
      have hd : π.natDegree = 0 := by simpa using natDegree_le_of_dvd dC (C_ne_zero.2 c0)
      have ld := (hV.disc hF hπ (fun m hm d => hπ.not_isUnit (isUnit_of_dvd_unit d (hQ' m hm))) hq).ld δ
        (hV.log hF hπ δ (fun x => dj x ▸ (hV _).1) (by rw [dj, derivative_of_natDegree_zero hd]; simp))
      rw [← DD_map_algEquiv δ g (der_aut δ hK g), ← V.valuation_le_one_iff]
      exact (valuation_DD_le δ ld Λ _).trans ((V.valuation_le_one_iff _).2 (ValuationSubring.mem_comap.1 (hf _ m1 m2)))
    · refine ValuationSubring.mem_comap.1 (hD _ m1 m2 (comap_mem g (inv_mem (mul_mem (T_K0 T 0) hw)) ?_))
      have u1 := hV.unit dC
      have u2 := hV.unit dX
      rw [polyEval_C, e0] at u1; rw [polyEval_X₂] at u2
      rw [← V.valuation_le_one_iff, map_inv₀, ew, hs, map_mul, map_mul, map_mul, u1, u2, hV.unit dJ]; simp
  refine h.res_int hκ ls hm (mul_mem (pow_mem hw₀ k) hc) ?_
  have aO : ∑ i ∈ B, g i (DD δ Λ f) / s ^ k ∈ O := sum_mem fun i _ => inO _
  have ea : ∑ i ∈ B, g i (DD δ Λ f) / s ^ k = w₀ ^ k * ∑ i ∈ B, g i (DD δ Λ f) / T 0 ^ k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hs, mul_pow]; field_simp
  have l1 := (hX _).2.2 ((show X ∣ Jt - 1 from ⟨_, add_sub_cancel_left _ _⟩).trans (sub_one_dvd_pow_sub_one Jt m))
  rw [map_sub, map_pow, map_one] at l1
  set a := ∑ i ∈ B, g i (DD δ Λ f) / s ^ k
  have e : jX j s Jt ^ m * a - w₀ ^ k * c = (jX j s Jt ^ m - 1) * a + w₀ ^ k * (∑ i ∈ B, g i (DD δ Λ f) / T 0 ^ k - c) := by
    linear_combination ea
  rw [e]
  refine O.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
  · exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 aO)) l1
  · rwa [map_pow, u0, one_pow, one_mul]

end SiegelZilberPink.ScaleAuxiliaryFunction
