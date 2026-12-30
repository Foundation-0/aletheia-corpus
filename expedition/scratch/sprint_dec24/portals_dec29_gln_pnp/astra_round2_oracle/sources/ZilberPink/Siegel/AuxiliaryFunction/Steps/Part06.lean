import ZilberPink.Siegel.AuxiliaryFunction.ValuationPole

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.ScaleAuxiliaryFunction
open Polynomial

variable {L : Type} [Field L] [CharZero L] {n : ℕ} {T : Fin (n + 1) → L} {O : ValuationSubring L}

theorem unit_of_inv {V : ValuationSubring L} {w : L} (h0 : w ≠ 0) (h : w ∈ V) (h' : w⁻¹ ∈ V) : V.valuation w = 1 :=
  ((V.valuation_le_one_iff _).2 h).eq_or_lt.resolve_right fun l =>
    (V.mem_nonunits_iff_or.1 (V.mem_nonunits_iff.2 l)).elim h0 fun e => e h'

theorem v_aeval_le {σ : Type} {x : σ → L} {V : ValuationSubring L} {γ : V.ValueGroup} (hγ : 1 ≤ γ)
    (h : ∀ i, V.valuation (x i) ≤ γ) {J : MvPolynomial σ ℤ} {C : ℕ} (hJ : J.totalDegree ≤ C) :
    V.valuation (intPolyEval x J) ≤ γ ^ C := by
  conv_lhs => rw [J.as_sum, map_sum]
  refine V.valuation.map_sum_le fun μ hμ => ?_
  rw [jZ_eq_aeval, MvPolynomial.aeval_monomial, map_mul, Finsupp.prod, map_prod]
  refine (mul_le_of_le_one_left' (v_int_le _ _)).trans ((Finset.prod_le_prod' (g := fun i => γ ^ μ i) fun i _ => by
    rw [map_pow]; exact pow_le_pow_left' (h i) _).trans ?_)
  rw [Finset.prod_pow_eq_pow_sum]
  exact pow_le_pow_right₀ hγ ((MvPolynomial.le_totalDegree hμ).trans hJ)

def IsIntegralOverLocalisation (T : Fin (n + 1) → L) (w a : L) : Prop :=
  ∀ V : ValuationSubring L, (∀ i, T i ∈ V) → (∀ q : ℚ, (q : L) ∈ V) → w⁻¹ ∈ V → a ∈ V

variable (δ : Derivation ℤ L L)

theorem derivation_jQ_mem {V : ValuationSubring L} (h1 : ∀ i, T i ∈ V) (h2 : ∀ q : ℚ, (q : L) ∈ V) (h3 : ∀ i, δ (T i) ∈ V)
    (x : MvPolynomial (Fin (n + 1)) ℚ) : δ (jQ T x) ∈ V := by
  induction x using MvPolynomial.induction_on with
  | C a => simp [der_rat]
  | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, δ.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem (ratEval_mem V h1 h2 p) (by simpa using h3 i)) (mul_mem (ratEval_mem V h1 h2 _) hp)

variable [IsAlgClosed L] [Algebra.IsAlgebraic (K0 T) L]

theorem IsIntegralOverLocalisation.aut {w a : L} (hw : w ∈ K0 T) (h : IsIntegralOverLocalisation T w a) (g : L ≃ₐ[K0 T] L) : IsIntegralOverLocalisation T w (g a) := fun V h1 h2 h3 =>
  ValuationSubring.mem_comap.1 (h (V.comap (g : L →+* L)) (fun i => comap_mem g (T_K0 T i) (h1 i))
    (fun q => comap_mem g (SubfieldClass.ratCast_mem _ q) (h2 q)) (comap_mem g (inv_mem hw) h3))

theorem dif_prod {K : Type} [Field K] [CharZero K] [Algebra K L] [Algebra.IsAlgebraic K L] (b : L) :
    ∃ s : Multiset L, aeval b (derivative (minpoly K b)) = (s.map (b - ·)).prod ∧
      ∀ x, x ∈ s ↔ x ≠ b ∧ ∃ g : L ≃ₐ[K] L, g b = x := by
  classical
  have := normalL (K := K) (L := L)
  have hi : IsIntegral K b := Algebra.IsIntegral.isIntegral b
  have hm := (minpoly.monic hi).map (algebraMap K L)
  have hr : ∀ x, x ∈ ((minpoly K b).map (algebraMap K L)).roots ↔ ∃ g : L ≃ₐ[K] L, g b = x := fun x => by
    rw [mem_roots hm.ne_zero, IsRoot, eval_map_algebraMap]
    exact ⟨minpoly.exists_algEquiv_of_root' hi.isAlgebraic, by
      rintro ⟨g, rfl⟩; rw [aeval_algHom_apply, minpoly.aeval, map_zero]⟩
  have e := (IsAlgClosed.splits _).eval_root_derivative hm ((hr b).2 ⟨1, rfl⟩)
  rw [derivative_map, eval_map_algebraMap] at e
  exact ⟨_, e, fun x => by
    rw [(nodup_roots (Separable.map (Algebra.IsSeparable.isSeparable K b))).mem_erase_iff, hr]⟩

theorem IsIntegralOverLocalisation.der (hT : AlgebraicIndependent ℚ T) (hδ : ∀ i, δ (T i) ∈ AZ T) {W : MvPolynomial (Fin (n + 1)) ℚ}
    (hW : W ≠ 0) {KK : IntermediateField (K0 T) L} [FiniteDimensional (K0 T) KK] (hS : Sep T KK (jQ T W))
    (a : KK) (ha : IsIntegralOverLocalisation T (jQ T W) a) : IsIntegralOverLocalisation T (jQ T W) (δ a) := by
  classical
  intro V h1 h2 h3
  have hF := frac_jQ_of_algebraicIndependent (y := T) hT fun _ => .inl rfl
  have hw : jQ T W ∈ K0 T := ratEval_mem _ (T_K0 T) (SubfieldClass.ratCast_mem _) W
  have u := unit_of_inv (hF.ne hW) (ratEval_mem V h1 h2 W) h3
  have dj := derivation_jQ_mem δ h1 h2 fun i => mem_integralClosureInt.1 (hδ i) V h1
  have dK : ∀ c : K0 T, IsIntegralOverLocalisation T (jQ T W) c → δ c ∈ V := fun c hc => by
    obtain ⟨m, hm⟩ := hF.clear isUnit_natCast_mvPolynomial_rat (a := (c : L)) hW fun π hπ d => by
      obtain ⟨V', hV⟩ := over_holds _ L _ π hF.inj hπ
      refine ⟨V', hV, fun g => hc.aut hw g V' (fun i => by simpa using (hV (MvPolynomial.X i)).1)
        (fun q => by simpa using (hV (MvPolynomial.C q)).1) ?_⟩
      rw [← V'.valuation_le_one_iff, map_inv₀, hV.unit d, inv_one]
    obtain ⟨x, hx⟩ := hF.mem_of_int (b := ⟨_, mul_mem (pow_mem hw m) c.2⟩) hm
    change _ = jQ T W ^ m * (c : L) at hx
    have := sub_mem (dj x) (mul_mem (hc V h1 h2 h3) (dj (W ^ m)))
    rw [hx, δ.leibniz, map_pow (jQ T), smul_eq_mul, smul_eq_mul, add_sub_cancel_right] at this
    exact mem_of_mul (by rw [map_pow, u, one_pow]) this
  have key : ∀ b : KK, IsIntegralOverLocalisation T (jQ T W) b → (∀ ι ∈ Finset.univ.erase KK.val, V.valuation (b - ι b) = 1) → δ b ∈ V := by
    intro b hb hs
    obtain ⟨s, e, hs'⟩ := dif_prod (K := K0 T) (b : L)
    have u' : V.valuation (aeval (b : L) (derivative (minpoly (K0 T) (b : L)))) = 1 := by
      rw [e, map_multiset_prod, Multiset.map_map]
      refine Multiset.prod_eq_one fun x hx => ?_
      obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.1 hx
      obtain ⟨ne, g, rfl⟩ := (hs' ρ).1 hρ
      exact hs (rs KK g) (Finset.mem_erase.2 ⟨fun e => ne (AlgHom.congr_fun e b), Finset.mem_univ _⟩)
    rw [← V.valuation_le_one_iff, der_eq (K := K0 T) δ, map_div₀, u', div_one, Valuation.map_neg]
    exact v_sum_le _ (fun c => δ (algebraMap (K0 T) L c)) ((V.valuation_le_one_iff _).2 (hb V h1 h2 h3)) fun i =>
      (V.valuation_le_one_iff _).2 (dK _ fun V' a1 a2 a3 => coeff_mem V'.toSubring (fun g => hb.aut hw g V' a1 a2 a3) i)
  have cl : ∀ (x y : KK) (m : ℕ), IsIntegralOverLocalisation T (jQ T W) x → IsIntegralOverLocalisation T (jQ T W) y → IsIntegralOverLocalisation T (jQ T W) (x - m * y : KK) :=
    fun x y m hx hy V' a1 a2 a3 => by
      simpa using sub_mem (hx V' a1 a2 a3) (mul_mem (natCast_mem V' m) (hy V' a1 a2 a3))
  obtain ⟨y, hy, y1, y2⟩ := comb (v := V.valuation) (fun m hm => unit_of_inv (Nat.cast_ne_zero.2 hm) (natCast_mem V m)
      (by simpa using h2 (m : ℚ)⁻¹)) (fun x : KK => IsIntegralOverLocalisation T (jQ T W) x) (fun V' _ _ _ => zero_mem V') cl
    (fun (ι : KK →ₐ[K0 T] L) x => x - ι x) (fun ι x y m => by simp; ring) (fun ι x hx => by
      obtain ⟨g, hg⟩ := lift_aut KK ι
      exact (V.valuation_le_one_iff _).2 (sub_mem (hx V h1 h2 h3) (hg x ▸ hx.aut hw g V h1 h2 h3)))
    (Finset.univ.erase KK.val) fun ι hι => by
      obtain ⟨b, b1, b2⟩ := hS V h1 h2 u KK.val ι (Finset.ne_of_mem_erase hι).symm
      exact ⟨b, fun V' a1 a2 _ => mem_integralClosureRat.1 b1 V' a1 a2, b2⟩
  obtain ⟨m, hm⟩ := y2 a ha
  have := add_mem (key _ (cl a y m ha hy) hm) (mul_mem (natCast_mem V m) (key y hy y1))
  simpa using this

theorem Over.ld (hT : AlgebraicIndependent ℚ T) (hO : Over (intPolyEval T) (MvPolynomial.X 0) O) (d0 : δ (T 0) = T 0)
    (d1 : ∀ i, i ≠ 0 → δ (T i) = 0) : (∀ b : K0 T, ∃ c, δ (algebraMap (K0 T) L b) = algebraMap (K0 T) L c) ∧
      (∀ a, O.valuation (δ a) ≤ O.valuation a) ∧ ∀ a, O.valuation a ≤ 1 → O.valuation (δ a) < 1 := by
  have h := hO.zp hT
  have hκ := frac_jZ_of_algebraicIndependent (algebraicIndependent_yy hT)
  have hF := h.frac hκ h.lt (T_K0 T 0) (c := 1) (by simp)
  have hX := h.over hκ h.lt
  have dj := derivation_jX δ (fun x => der_k δ d1 (hκ.k x)) d0
  have hL := (disc_valuation_of_over hT hO).ld δ (hX.log hF prime_X δ (fun x => dj x ▸ (hX _).1) (by rw [polyEval_X₂, d0]))
  exact ⟨hF.der δ fun x => ⟨_, dj x⟩, hL, fun a => valuation_derivation_lt_one δ (disc_valuation_of_over hT hO).nat hL
    (hX.log_lt hF prime_X δ fun x => dj x ▸ (hX _).2.2 (dvd_mul_right _ _))⟩

theorem deg_le' {K L : Type} [Field K] [Field L] [Algebra K L] {E : IntermediateField K L} [FiniteDimensional K E]
    {a : L} (ha : a ∈ E) : (minpoly K a).natDegree ≤ Module.finrank K E := by
  have := minpoly.natDegree_le (A := K) (⟨a, ha⟩ : E)
  rwa [IntermediateField.minpoly_eq] at this

omit [IsAlgClosed L] [Algebra.IsAlgebraic (K0 T) L] in
theorem deg_le {KK : IntermediateField (K0 T) L} [FiniteDimensional (K0 T) KK] {a : L} (ha : a ∈ KK) :
    deg T a ≤ Module.finrank (K0 T) KK := deg_le' ha

theorem lj (ext : IntegralHomExtension₂) (refl : InversionAlgebraicIndependent) (h4 : H4) (h6 : H6) (hT : IsTranscendenceBasis ℚ T) (d0 : δ (T 0) = T 0)
    (d1 : ∀ i, i ≠ 0 → δ (T i) = 0) {KK : IntermediateField (K0 T) L} [FiniteDimensional (K0 T) KK] {N C : ℕ}
    (hN : Module.finrank (K0 T) KK = N) {J : MvPolynomial (Fin (n + 1)) ℤ} (hJ : ¬ MvPolynomial.X 0 ∣ J)
    (hC : J.totalDegree ≤ C) (hS : Sep T KK (T 0 * intPolyEval T J)) (hO : Over (intPolyEval T) (MvPolynomial.X 0) O)
    {B : Finset (KK →ₐ[K0 T] L)} (hB : Sat O B) (g : (KK →ₐ[K0 T] L) → L ≃ₐ[K0 T] L) (hg : ∀ ι (a : KK), g ι a = ι a)
    (Δ : MvPolynomial (Fin (n + 1)) ℤ) {f : L} (fK : f ∈ KK) {D D₁ e k : ℕ} {B₀ B₁ : ℝ} (b0 : 1 ≤ B₀) (b1 : 1 ≤ B₁)
    (hf : HasPolyHouseBound T f D B₀) (hΔ : HasPolyHouseBound T (T 0 ^ e * intPolyEval T Δ * DD δ (Lam N k) f) D₁ B₁) :
    ∃ (c : L) (G : MvPolynomial (Fin n) ℚ) (F : MvPolynomial (Fin n) ℤ),
      O.valuation (∑ ι ∈ B, g ι (DD δ (Lam N k) f) / T 0 ^ k - c) < 1 ∧ (∀ i, G.degreeOf i ≤ D + (C + 1) * k) ∧
      jQ (yy T) G = intPolyEval (yy T) (k0 n J) ^ k * c ∧ PS F D₁ (N * (N * (2 * B₁) ^ N)) ∧
      intPolyEval (yy T) F = intPolyEval (yy T) (k0 n Δ) * c := by
  classical
  have h := hO.zp hT.1
  have d := disc_valuation_of_over hT.1 hO
  have hy := algebraicIndependent_yy hT.1
  have hκ := frac_jZ_of_algebraicIndependent hy
  obtain ⟨hK, hL, hL'⟩ := hO.ld δ hT.1 d0 d1
  have st : ∀ a (e m : ℕ), a ∈ KK → e * δ a - m * a ∈ KK := fun a e m ha =>
    sub_mem (mul_mem (natCast_mem _ e) (der_mem δ hK KK ha)) (mul_mem (natCast_mem _ m) ha)
  have TK : ∀ i, T i ∈ KK := fun i => KK.algebraMap_mem ⟨T i, T_K0 T i⟩
  set x := DD δ (Lam N k) f with hx
  have xK : x ∈ KK := DD_induction δ _ st _ fK
  have xO : ∀ g : L ≃ₐ[K0 T] L, O.valuation (g x) ≤ O.valuation (T 0) ^ k := fun g => by
    rw [hx, ← DD_map_algEquiv δ g (der_aut δ hK g)]
    refine d.op δ d0 hL hL' (fun a => ∃ b ∈ KK, a = g b) ?_ ?_ k ⟨f, fK, rfl⟩
      ((O.valuation_le_one_iff _).2 (hO.mem_of_mem_integralClosureInt (hf.aut g).1))
    · rintro _ e m ⟨b, hb, rfl⟩
      exact ⟨_, st b e m hb, by simp only [der_aut δ hK g, map_sub, map_mul, map_natCast]⟩
    · rintro _ ⟨b, hb, rfl⟩
      rw [minpoly.algEquiv_eq, ← hN]; exact deg_le hb
  have gx : ∀ g : L ≃ₐ[K0 T] L, g (x / T 0 ^ k) = g x / T 0 ^ k := fun g => by rw [map_div₀, map_pow, aut_T]
  have inO : ∀ g : L ≃ₐ[K0 T] L, g x / T 0 ^ k ∈ O := fun g => by
    rw [← O.valuation_le_one_iff, map_div₀, map_pow]; exact div_le_one_of_le₀ (xO g) zero_le
  set A := ∑ ι ∈ B, g ι x / T 0 ^ k with hA
  have AO : A ∈ O := sum_mem fun ι _ => inO _
  obtain ⟨c, hc, l⟩ : ∃ c ∈ K0 (yy T), O.valuation (A - c) < 1 := by
    obtain ⟨b, hb⟩ := d.rat hB 1 ⟨_, div_mem xK (pow_mem (TK 0) k)⟩ fun σ => by rw [← hg, gx]; exact inO _
    simp only [← hg, gx, pow_one] at hb
    have hb' : O.valuation (A - b) < 1 := hb.trans_lt d.lt
    obtain ⟨c, hc, l⟩ := h.res_rat hκ b (by simpa using sub_mem AO ((O.valuation_le_one_iff _).1 hb'.le))
    exact ⟨c, hc, by simpa using O.valuation.map_add_lt hb' l⟩
  have J0 : J ≠ 0 := by rintro rfl; exact hJ (dvd_zero _)
  have jJ : intPolyEval T J ≠ 0 := (frac_jZ_of_algebraicIndependent hT.1).ne J0
  have JK : intPolyEval T J ∈ K0 T := aeval_mem _ (T_K0 T) J
  have sw : IsIntegralOverLocalisation T (T 0 * intPolyEval T J) x := by
    have e : T 0 * intPolyEval T J = jQ T (MvPolynomial.map (algebraMap ℤ ℚ) (MvPolynomial.X 0 * J)) := by
      rw [ratEval_apply₂, MvPolynomial.aeval_map_algebraMap, map_mul, MvPolynomial.aeval_X, jZ_eq_aeval]
    have W0 : MvPolynomial.map (algebraMap ℤ ℚ) (MvPolynomial.X 0 * J) ≠ 0 := fun e' =>
      mul_ne_zero h.ne jJ (by rw [e, e', map_zero])
    rw [e] at hS ⊢
    refine (DD_induction δ (fun a => a ∈ KK ∧ IsIntegralOverLocalisation T _ a) (fun a e m ha => ⟨st a e m ha.1, fun V a1 a2 a3 => ?_⟩) _
      ⟨fK, fun V a1 _ _ => mem_integralClosureInt.1 hf.1 V a1⟩).2
    refine sub_mem (mul_mem (natCast_mem _ e) (IsIntegralOverLocalisation.der δ hT.1 (fun i => ?_) W0 hS ⟨a, ha.1⟩ ha.2 V a1 a2 a3))
      (mul_mem (natCast_mem _ m) (ha.2 V a1 a2 a3))
    by_cases hi : i = 0
    · rw [hi, d0]; exact apply_mem_integralClosureInt T 0
    · rw [d1 i hi]; exact zero_mem _
  have j0 := hκ.ne (k0_ne hJ)
  have TV : ∀ V : ValuationSubring L, (∀ x, jQ (yy T) x ∈ V) → T 0 ∈ V → ∀ i, T i ∈ V := fun V a1 a2 =>
    Fin.cases a2 fun i => by simpa using a1 (MvPolynomial.X i)
  obtain ⟨G, hG⟩ := h.pole δ (frac_jQ_of_algebraicIndependent (y := yy T) hy fun _ => .inl rfl) isUnit_natCast_mvPolynomial_rat d0 d1 JK (hκ.k _) j0 (hO.valuation_jZ_sub_jZ_lt_one J)
    (fun V a1 a2 => aeval_mem V (TV V a1 a2) J) (fun V a1 a2 => mem_integralClosureInt.1 hf.1 V (TV V a1 a2)) (Lam N k) k
    (fun V a1 a2 a3 => sw V (TV V a1 a2) (fun q => by simpa using a1 (MvPolynomial.C q)) a3) xO B g hc l
  obtain ⟨r1, r2⟩ := refl _ L (yy T) hy
  set p := ∏ i, (yy T i)⁻¹ with hp
  have pk : p ∈ K0 (yy T) := prod_mem fun i _ => inv_mem (T_K0 _ i)
  have p0 : p ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hy.ne_zero i)
  have pu := h.one p pk p0
  have gp : ∀ (g : L ≃ₐ[K0 T] L), g (DD δ (Lam N k) (p ^ D * f)) = p ^ D * g x := fun g => by
    have : g p = p := g.commutes ⟨p, k_le T pk⟩
    rw [DD_const_mul δ (der_k δ d1 (pow_mem pk D)), map_mul, map_pow, this]
  have inf : ∀ V : ValuationSubring L, (∀ x, jQ (fun i => (yy T i)⁻¹) x ∈ V) → T 0 ∈ V →
      p ∈ V ∧ (∀ i, T i * p ∈ V) ∧ intPolyEval T J * p ^ C ∈ V ∧ p ^ D * f ∈ V := fun V a1 a2 => by
    have a3 : ∀ i, (yy T i)⁻¹ ∈ V := fun i => by simpa using a1 (MvPolynomial.X i)
    have pV : p ∈ V := prod_mem fun i _ => a3 i
    have a4 : ∀ i, T i * p ∈ V := Fin.cases (mul_mem a2 pV) fun i => by
      rw [hp, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_inv_cancel_left₀ (hy.ne_zero i)]
      exact prod_mem fun i _ => a3 i
    have vp : 0 < V.valuation p := zero_lt_iff.2 (V.valuation.ne_zero_iff.2 p0)
    have g1 : 1 ≤ (V.valuation p)⁻¹ := (one_le_inv₀ vp).2 ((V.valuation_le_one_iff _).2 pV)
    have g2 : ∀ i, V.valuation (T i) ≤ (V.valuation p)⁻¹ := fun i => by
      rw [← one_mul (V.valuation p)⁻¹, le_mul_inv_iff₀ vp, ← map_mul]; exact (V.valuation_le_one_iff _).2 (a4 i)
    have g3 : ∀ (a : L) (m : ℕ), V.valuation a ≤ (V.valuation p)⁻¹ ^ m → a * p ^ m ∈ V := fun a m ha => by
      rw [← V.valuation_le_one_iff, map_mul, map_pow]
      exact (mul_le_mul' ha le_rfl).trans_eq (by rw [← mul_pow, inv_mul_cancel₀ vp.ne', one_pow])
    exact ⟨pV, a4, g3 _ _ (v_aeval_le g1 g2 hC), mul_comm f _ ▸ g3 _ _ ((h6 _ L T hT f D B₀ b0).1 hf V _ g1 g2)⟩
  obtain ⟨G', hG'⟩ := h.pole δ (frac_jQ_of_algebraicIndependent (y := yy T) r1 fun _ => .inr rfl) isUnit_natCast_mvPolynomial_rat d0 d1 (f := p ^ D * f) (c := p ^ D * c)
    (mul_mem JK (pow_mem (k_le T pk) (C + 1))) (mul_mem (hκ.k (k0 n J)) (pow_mem pk (C + 1)))
    (mul_ne_zero j0 (pow_ne_zero _ p0)) (by rw [← sub_mul, map_mul, map_pow, pu, one_pow, mul_one]; exact hO.valuation_jZ_sub_jZ_lt_one J)
    (fun V a1 a2 => by rw [pow_succ, ← mul_assoc]; exact mul_mem (inf V a1 a2).2.2.1 (inf V a1 a2).1)
    (fun V a1 a2 => (inf V a1 a2).2.2.2) (Lam N k) k
    (fun V a1 a2 a3 => by
      obtain ⟨i1, i2, i3, -⟩ := inf V a1 a2
      have z0 := h.ne
      have i4 : p⁻¹ ∈ V := by
        convert mul_mem (mul_mem a2 i3) a3 using 1; field_simp; ring
      rw [DD_const_mul δ (der_k δ d1 (pow_mem pk D))]
      refine mul_mem (pow_mem i1 D) (sw V (fun i => ?_) (fun q => by simpa using a1 (MvPolynomial.C q)) ?_)
      · simpa [p0] using mul_mem (i2 i) i4
      · convert mul_mem (pow_mem i1 (C + 1)) a3 using 1; field_simp)
    (fun g => by rw [gp, map_mul, map_pow, pu, one_pow, one_mul]; exact xO g) B g (mul_mem (pow_mem pk D) hc) (by
      simp only [gp, mul_div_assoc, ← Finset.mul_sum]
      rwa [← mul_sub, map_mul, map_pow, pu, one_pow, one_mul])
  have hdeg := (r2 G (D + (C + 1) * k)).2 ⟨G', by
    rw [← ratEval_apply₂, ← ratEval_apply₂, hG, hG']; ring⟩
  have ea : T 0 ^ (e + k) * (intPolyEval T Δ * (x / T 0 ^ k)) = T 0 ^ e * intPolyEval T Δ * x := by
    have := h.ne; field_simp; ring
  have ga : ∀ g : L ≃ₐ[K0 T] L, g (intPolyEval T Δ * (x / T 0 ^ k)) = intPolyEval T Δ * (g x / T 0 ^ k) := fun g => by
    rw [map_mul, gx, (frac_jZ_of_algebraicIndependent hT.1).aut]
  have aZ : intPolyEval T Δ * (x / T 0 ^ k) ∈ AZ T := mem_integralClosureInt_iff_isIntegralElem.2 ((frac_jZ_of_algebraicIndependent hT.1).int_of (MvPolynomial.X 0) (e + k)
    (by rw [← mem_integralClosureInt_iff_isIntegralElem, jZ_eq_aeval, MvPolynomial.aeval_X, ea]; exact hΔ.1) fun π hπ dv =>
      ⟨O, hO.assoc MvPolynomial.X_prime hπ dv, fun g => ga g ▸ mul_mem (hO Δ).1 (inO g)⟩)
  have dl := (deg_le (mul_mem (aeval_mem KK TK Δ) (div_mem xK (pow_mem (TK 0) k)))).trans_eq hN
  have s1 := ((h4 _ L T hT _ D₁ B₁ b1).2.2 0 (e + k) aZ (ea ▸ hΔ)).mono le_rfl (B' := N * (2 * B₁) ^ N)
    (mul_le_mul (Nat.cast_le.2 dl) (pow_le_pow_right₀ (by linarith) dl) (by positivity) (by positivity))
  have cB : B.card ≤ N := (Finset.card_le_univ B).trans_eq ((AlgHom.card (K0 T) KK L).trans hN)
  have s2 := (HasPolyHouseBound.sum B fun ι _ => s1.aut (g ι)).mono le_rfl (B' := N * (N * (2 * B₁) ^ N))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 cB) (by positivity))
  simp only [ga, ← Finset.mul_sum] at s2
  have l2 : O.valuation (intPolyEval T Δ * A - intPolyEval (yy T) (k0 n Δ) * c) < 1 := by
    rw [show intPolyEval T Δ * A - intPolyEval (yy T) (k0 n Δ) * c = (intPolyEval T Δ - intPolyEval (yy T) (k0 n Δ)) * A + intPolyEval (yy T) (k0 n Δ) * (A - c)
      by ring]
    refine O.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
    · exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 AO)) (hO.valuation_jZ_sub_jZ_lt_one Δ)
    · exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (h.mem (hκ.k _)))) l
  obtain ⟨F, hF⟩ := h.res_int hκ h.lt ((int_iff _).2 fun V hV => mem_integralClosureInt.1 s2.1 V
    (Fin.cases (by simpa using hV X) fun i => by simpa using hV (Polynomial.C (MvPolynomial.X i))))
    (mul_mem (hκ.k _) hc) l2
  exact ⟨c, G, F, l, hdeg, hG, h.grow ext hT.1 s2 (hF ▸ l2), hF⟩

end SiegelZilberPink.ScaleAuxiliaryFunction
