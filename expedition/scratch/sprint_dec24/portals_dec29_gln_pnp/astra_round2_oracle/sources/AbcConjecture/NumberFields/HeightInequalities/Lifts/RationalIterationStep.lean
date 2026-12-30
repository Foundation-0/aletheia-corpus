import AbcConjecture.NumberFields.Effective.PolynomialLifts.StatementRational

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.LiftsP
open AbcFoundations AbcFoundations.JetTheory HCone
open AbcNumberFields.LiftsT (LiftLevelAtScale tt eta er slope)

namespace StateStep

private theorem nrm_g {K : Type} [Field K] {W : LeveledPartitionPartyModel K} (g : Ren) (x : W.M.F) : nrm (g • x) = nrm x := by
  rw [nrm, nrm, ← dist_smul g x 0, g_zero]

private theorem intLab_floor {K : Type} [Field K] [Infinite K] {M : FiniteLengthSystem.{0} K} {y : M.F} {R : ℝ} (hR : 0 ≤ R)
    (h : OnMesh y 1 R) : HarderNarasimhan.IsIntegerLabel y ⌊R⌋₊ := by
  obtain ⟨hm, top, bot⟩ := h
  have step : ∀ a, y.step a = y.step (⌈a⌉ : ℤ) := fun a => by simpa using hm a
  have fl : ((⌊R⌋₊ : ℕ) : ℝ) = ((⌊R⌋ : ℤ) : ℝ) := by
    rw [← Int.natCast_floor_eq_floor hR]; rfl
  refine ⟨step, ?_, bot _ ?_⟩
  · rw [← top, step (-R), step (-((⌊R⌋₊ : ℕ) : ℝ)), fl, Int.ceil_neg, Int.ceil_neg, Int.floor_intCast]
  · exact Nat.lt_floor_add_one R

private def nodes {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {k : ℕ} (v : Fin k → ℕ)
    (hv : Function.Injective fun a => ((v a : ℤ) : K)) (z : Fin k → M.F) (R : Fin k → ℕ)
    (hz : ∀ a, HarderNarasimhan.IsIntegerLabel (z a) (R a)) : HarderNarasimhan.Data M k where
  g a := intCastMatrix₂ K !![1, -(v a : ℤ); 0, 1]
  det a := by simp [intCastMatrix₂, Matrix.det_fin_two]
  apart a b h e := h (hv (by simpa [intCastMatrix₂] using e.symm))
  z := z
  R := R
  int := hz

private theorem injective_intCast_of_not_dvd {K : Type} [Field K] (p : ℕ) [CharP K p] {k : ℕ} {v : Fin k → ℕ}
    (h : ∀ a b, a ≠ b → ¬ (p : ℤ) ∣ (v a : ℤ) - v b) : Function.Injective fun a => ((v a : ℤ) : K) :=
  fun a b e => by
    by_contra hab
    refine h a b hab ((CharP.intCast_eq_zero_iff K p _).1 ?_)
    push_cast
    exact sub_eq_zero.2 (by exact_mod_cast e)

private theorem nodes_off {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {k : ℕ} (v : Fin k → ℕ)
    (hv : Function.Injective fun a => ((v a : ℤ) : K)) (z : Fin k → M.F) (R : Fin k → ℕ)
    (hz : ∀ a, HarderNarasimhan.IsIntegerLabel (z a) (R a)) {x : ℤ} (hx : ∀ a, ((x - v a : ℤ) : K) ≠ 0) :
    (nodes v hv z R hz).Off ((x : K), ((1 : ℤ) : K)) :=
  ⟨fun e => by simpa using congrArg Prod.snd e, fun a => by
    have := hx a
    push_cast at this
    simpa [nodes, HarderNarasimhan.Data.lin, intCastMatrix₂, sub_eq_add_neg] using this⟩

variable {p : ℕ} [Fact p.Prime] [NeZero p] {Wb : ResData p} {n k : ℕ} {lam η : ℝ}

private theorem dist_nodes_fib (S : Site Wb n lam η) {v : Fin k → ℕ}
    (hv : Function.Injective fun a => ((v a : ℤ) : AlgebraicClosure (ZMod p))) (z : Fin k → Wb.M.F) (R : Fin k → ℕ)
    (hz : ∀ a, HarderNarasimhan.IsIntegerLabel (z a) (R a)) (h0 : ∀ a, ((v a : ℤ) : AlgebraicClosure (ZMod p)) ≠ 0) (y : Fin k → S.W.M.F) :
    dist ((nodes v hv z R hz).fib (((0 : ℤ) : AlgebraicClosure (ZMod p)), ((1 : ℤ) : AlgebraicClosure (ZMod p))))
      (S.inc (hZ p (fun a => (v a : ℤ)) y 0)) ≤ ∑ a, dist (z a) (S.inc (y a)) := by
  set D := nodes v hv z R hz
  have hQ : D.Off (((0 : ℤ) : AlgebraicClosure (ZMod p)), ((1 : ℤ) : AlgebraicClosure (ZMod p))) :=
    nodes_off v hv z R hz fun a => by simpa using h0 a
  have hg : ∀ a, D.g a = HarderNarasimhan.nodeMat ((((v a : ℤ) : AlgebraicClosure (ZMod p))) : OnePoint _) := fun a => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, nodes, HarderNarasimhan.nodeMat, intCastMatrix₂]
  have e : D.fib (((0 : ℤ) : AlgebraicClosure (ZMod p)), ((1 : ℤ) : AlgebraicClosure (ZMod p))) =
      hZ p (fun a => (v a : ℤ)) D.z 0 := by
    rw [integerNodeFiber_eq_fib p hv Wb.mass D hg, ← D.hnCurve_fiber_of_off hQ, Int.cast_one]
  rw [e, Site.inc, ← integerNodeFiber_hom p hv]
  exact lipschitz_dist_integerNodeFiber_le p hv _ _ 0

private def intData {A : Arith} {k : ℕ} (E : HarderNarasimhan.Data A.M k) (v : Fin k → ℕ) (H : ℕ)
    (hg : ∀ a, E.g a = intCastMatrix₂ ℚ !![1, -(v a : ℤ); 0, 1]) (hf : ∀ a, A.Fin' (E.z a)) (hH : ∀ a, v a ≤ H)
    (h1 : 1 ≤ H) : Arith.IntegerNodeData A k where
  toData := E
  gz a := !![1, -(v a : ℤ); 0, 1]
  cast := hg
  one a := by simp [Matrix.det_fin_two]
  fin := hf
  H := H
  bound a := Finset.sup_le fun ⟨i, j⟩ _ => by
    have := hH a
    fin_cases i <;> fin_cases j <;> simp <;> omega

private theorem rat_fib {A : Arith} {d : Degree A} {C : ℝ} (hA : d.HeightLaws C) {k R₀ : ℕ} (hk : 0 < k)
    (E : Arith.IntegerNodeData A k) (hOff : E.Off (qq (0, 1))) (hR : ∀ a, E.R a = R₀) {B L μ : ℝ}
    (hD : ∀ a, d.D (E.z a) ≤ B) (hμ : ∀ a, (E.z a).mean = μ) (hμ2 : |μ| ≤ 2)
    (hL : C * ((k : ℝ) * R₀) ^ 2 * Real.log (2 * E.H * (k * R₀)) ≤ k * L) :
    IsRat d ((k : ℝ≥0)⁻¹ • E.fib (qq (0, 1))).ctr (R₀ + 2) (B + L) ∧
      ((k : ℝ≥0)⁻¹ • E.fib (qq (0, 1))).mean = μ := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have ne : qq (0, 1) ≠ 0 := hOff.1
  have RR : (E.RR : ℝ) = k * R₀ := by
    simp [HarderNarasimhan.Data.RR, hR]
  have fib := E.hnCurve_fiber_of_off hOff
  have mean : ((k : ℝ≥0)⁻¹ • E.fib (qq (0, 1))).mean = μ := by
    rw [Fil.mean_smul, ← fib, HarderNarasimhan.Data.mean_fib _ ne]
    simp only [hμ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  have range : InRange ((k : ℝ≥0)⁻¹ • E.fib (qq (0, 1))) R₀ := by
    have := (MinimizerSplitting.inRange_of_intLab (E.intLab_fib ne)).smul (k : ℝ≥0)⁻¹
    rw [fib] at this
    convert this using 1
    rw [RR]
    push_cast
    field_simp
  have fin := (Arith.fin_fib E.toData E.fin (qq (0, 1))).smul (k : ℝ≥0)⁻¹
  refine ⟨(IsRat.ctr hA fin range).mono (by rw [mean]; linarith) ?_, mean⟩
  have ht0 : ht ((0 : ℤ), (1 : ℤ)) = 0 := by simp [ht]
  have h₁ := hA.fiberHeight E (0, 1) (isCoprime_zero_left.2 isUnit_one) hOff
  have hs : d.D ((k : ℝ≥0)⁻¹ • E.fib (qq (0, 1))) = (k : ℝ)⁻¹ * d.D (E.fib (qq (0, 1))) := by
    simpa using d.D_smul (k : ℝ≥0)⁻¹ 0 (E.fib (qq (0, 1)))
  have hsum : ∑ a, d.D (E.z a) ≤ k * B := by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ B fun a _ => hD a
  rw [ht0, RR] at h₁
  rw [hs, inv_mul_le_iff₀ hk']
  nlinarith

private theorem most_nodes {C₀ : ℕ} {J ε V : ℝ} {k : ℕ} {v : Fin k → ℕ} (hv : Function.Injective v)
    (hv0 : ∀ a, 1 ≤ v a) (hV : ∀ a, (v a : ℝ) ≤ V) (hlog : 2 * Real.log V ≤ ε * nP C₀ J) (hε : 0 ≤ ε) :
    Most ((k * k + k) * ε) fun p : PrimeWindow₂ C₀ J =>
      (∀ a b, a ≠ b → ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) - v b) ∧ ∀ a, ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) := by
  have logle : ∀ m : ℤ, m ≠ 0 → |(m : ℝ)| ≤ V → 2 * Real.log |(m : ℝ)| ≤ ε * nP C₀ J := fun m hm h =>
    le_trans (by gcongr) hlog
  have pair : ∀ a b : Fin k, Most ε fun p : PrimeWindow₂ C₀ J => a ≠ b → ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) - v b := fun a b => by
    by_cases hab : a = b
    · exact Most.of_forall hε fun _ h => absurd hab h
    have hm : (v a : ℤ) - v b ≠ 0 := sub_ne_zero.2 fun e => hab (hv (by exact_mod_cast e))
    refine (Most.not_dvd hm (logle _ hm ?_)).mono le_rfl fun _ h _ => h
    have h₁ := hV a
    have h₂ := hV b
    have h₃ : (1 : ℝ) ≤ v a := by exact_mod_cast hv0 a
    have h₄ : (1 : ℝ) ≤ v b := by exact_mod_cast hv0 b
    push_cast
    rw [abs_le]
    constructor <;> linarith
  have one : ∀ a : Fin k, Most ε fun p : PrimeWindow₂ C₀ J => ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) := fun a => by
    have hm : (v a : ℤ) ≠ 0 := by have := hv0 a; omega
    refine Most.not_dvd hm (logle _ hm ?_)
    push_cast
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact hV a
  refine ((Most.forall_fin fun a => Most.forall_fin (pair a)).and (Most.forall_fin one)).mono (le_of_eq (by ring))
    fun p h => ⟨fun a b => h.1 a b, h.2⟩

private theorem expect_congr {N N' : ℕ} (h : N = N') (F : ℕ → ℝ) :
    (𝔼 t : Fin N, F t) = 𝔼 t : Fin N', F t := by
  subst h
  rfl

private theorem log_le_11 {x J t : ℝ} (hx : 0 ≤ x) (h : x ≤ J ^ 11) (hJ : 1 ≤ J) (ht : Real.log J ≤ t) :
    Real.log x ≤ 11 * t := by
  rcases hx.eq_or_lt with rfl | hx
  · simpa using (Real.log_nonneg hJ).trans ht
  · calc Real.log x ≤ Real.log (J ^ 11) := Real.log_le_log hx h
      _ = 11 * Real.log J := by rw [Real.log_pow]; norm_num
      _ ≤ 11 * t := by linarith

private theorem num_height {C t l k R₀ X : ℝ} (C0 : 0 ≤ C) (hC : 198 * C ≤ t) (t1 : 1 ≤ t) (tl : t ^ 6 ≤ l)
    (k0 : 0 ≤ k) (hk : k ≤ 2 * l) (R0 : 0 ≤ R₀) (hR : R₀ ≤ 3 * l * t ^ 2) (hX : Real.log X ≤ 11 * t) :
    C * (k * R₀) ^ 2 * Real.log X ≤ k * l ^ 4 := by
  have t0 : 0 ≤ t := by linarith
  have l0 : 0 ≤ l := le_trans (by positivity) tl
  calc C * (k * R₀) ^ 2 * Real.log X ≤ C * (k * R₀) ^ 2 * (11 * t) :=
        mul_le_mul_of_nonneg_left hX (by positivity)
    _ = k * (11 * C * (k * R₀ ^ 2 * t)) := by ring
    _ ≤ k * (11 * C * ((2 * l) * (3 * l * t ^ 2) ^ 2 * t)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) k0
        refine mul_le_mul_of_nonneg_right (mul_le_mul hk (pow_le_pow_left₀ R0 hR 2) (by positivity) (by positivity)) t0
    _ = k * ((198 * C) * (l ^ 3 * t ^ 5)) := by ring
    _ ≤ k * (t * (l ^ 3 * t ^ 5)) := by gcongr
    _ = k * (l ^ 3 * t ^ 6) := by ring
    _ ≤ k * (l ^ 3 * l) := by gcongr
    _ = k * l ^ 4 := by ring

private theorem num_arg {t l J H k R₀ : ℝ} (t1 : 1 ≤ t) (tl : t ^ 6 ≤ l) (l6 : 10 ^ 6 ≤ l) (lJ : l ^ 20 ≤ J)
    (hH : H ≤ 9 * J ^ 10) (k0 : 0 ≤ k) (hk : k ≤ 2 * l) (R0 : 0 ≤ R₀) (hR : R₀ ≤ 3 * l * t ^ 2) :
    2 * H * (k * R₀) ≤ J ^ 11 := by
  have t0 : 0 ≤ t := by linarith
  have l0 : 0 ≤ l := by linarith
  have t2 : t ^ 2 ≤ l := le_trans (pow_le_pow_right₀ t1 (by norm_num)) tl
  have hkR : k * R₀ ≤ 6 * l ^ 3 := by
    calc k * R₀ ≤ (2 * l) * (3 * l * t ^ 2) := mul_le_mul hk hR R0 (by positivity)
      _ = 6 * l ^ 2 * t ^ 2 := by ring
      _ ≤ 6 * l ^ 2 * l := by gcongr
      _ = 6 * l ^ 3 := by ring
  have l4 : 108 * l ^ 3 ≤ J := by
    calc 108 * l ^ 3 ≤ l * l ^ 3 := by gcongr; linarith
      _ = l ^ 4 := by ring
      _ ≤ l ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ J := lJ
  calc 2 * H * (k * R₀) ≤ 2 * (9 * J ^ 10) * (6 * l ^ 3) := by gcongr
    _ = J ^ 10 * (108 * l ^ 3) := by ring
    _ ≤ J ^ 10 * J := by gcongr
    _ = J ^ 11 := by ring

private theorem two_mul_log_pow_le_inv_pow_mul {t l J N : ℝ} (tl : t ≤ l) (l6 : 10 ^ 6 ≤ l) (lJ : l ^ 20 ≤ J) (logJ : Real.log J ≤ t)
    (hN : J ^ 9 ≤ N) : 2 * Real.log (J ^ 11) ≤ l⁻¹ ^ 7 * N := by
  have l0 : 0 < l := by linarith
  have J1 : 1 ≤ J := (one_le_pow₀ (by linarith)).trans lJ
  rw [Real.log_pow, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  have hlog : Real.log J ≤ l := logJ.trans tl
  calc 2 * ((11 : ℕ) * Real.log J) * l ^ 7 ≤ 22 * l * l ^ 7 := by
        push_cast
        have := mul_le_mul_of_nonneg_right hlog (pow_nonneg l0.le 7)
        linarith
    _ ≤ l * l * l ^ 7 := by gcongr; linarith
    _ = l ^ 9 := by ring
    _ ≤ l ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
    _ ≤ J := lJ
    _ ≤ J ^ 9 := le_self_pow₀ J1 (by norm_num)
    _ ≤ N := hN

private theorem num_eps {l k : ℝ} (l6 : 10 ^ 6 ≤ l) (k0 : 0 ≤ k) (hk : k ≤ 2 * l) :
    l⁻¹ ^ 5 + (k * k + k) * l⁻¹ ^ 7 ≤ 2 * l⁻¹ ^ 3 := by
  have l0 : 0 < l := by linarith
  have x0 : 0 < l⁻¹ := inv_pos.2 l0
  have x1 : l⁻¹ ≤ 1 / 10 := by rw [inv_le_comm₀ l0 (by norm_num)]; linarith
  have kx : k * l⁻¹ ≤ 2 := by rw [← div_eq_mul_inv, div_le_iff₀ l0]; linarith
  have kx0 : 0 ≤ k * l⁻¹ := by positivity
  have hx2 : l⁻¹ ^ 2 ≤ 1 / 100 := by nlinarith
  have a1 : l⁻¹ ^ 5 ≤ l⁻¹ ^ 3 / 100 := by
    have := mul_le_mul_of_nonneg_left hx2 (pow_pos x0 3).le
    rw [show l⁻¹ ^ 5 = l⁻¹ ^ 3 * l⁻¹ ^ 2 by ring]
    linarith
  have a2 : l⁻¹ ^ 6 ≤ l⁻¹ ^ 5 := pow_le_pow_of_le_one x0.le (by linarith) (by norm_num)
  calc l⁻¹ ^ 5 + (k * k + k) * l⁻¹ ^ 7 = l⁻¹ ^ 5 + (k * l⁻¹) ^ 2 * l⁻¹ ^ 5 + (k * l⁻¹) * l⁻¹ ^ 6 := by ring
    _ ≤ l⁻¹ ^ 5 + 2 ^ 2 * l⁻¹ ^ 5 + 2 * l⁻¹ ^ 6 := by gcongr
    _ ≤ 2 * l⁻¹ ^ 3 := by linarith [pow_pos x0 3]

private theorem num_norm {nu r Y Yc Ψ l t k : ℝ} (nu0 : 0 ≤ nu) (r0 : 0 ≤ r) (hr : r ≤ nu + 2)
    (hu : nu ≤ 3 / 2 * l * t) (hk : l ≤ k) (l6 : 10 ^ 6 ≤ l) (t4 : 4 ≤ t) (hexp : Ψ ≤ r ^ 2 - Y + 4 * r ^ 2 / k)
    (hY : Yc ≤ Y) : Yc ≤ nu ^ 2 - Ψ + 23 * l * t ^ 2 := by
  have l0 : 0 < l := by linarith
  have r2 : r ≤ 2 * l * t := by nlinarith
  have h1 : 4 * r ^ 2 / k ≤ 4 * r ^ 2 / l := div_le_div_of_nonneg_left (by positivity) l0 hk
  have h2 : 4 * r ^ 2 / l ≤ 16 * l * t ^ 2 := by
    rw [div_le_iff₀ l0]
    nlinarith [pow_le_pow_left₀ r0 r2 2]
  have h3 : r ^ 2 ≤ nu ^ 2 + 4 * nu + 4 := by nlinarith
  have h4 : 4 * nu + 4 ≤ 7 * l * t ^ 2 := by nlinarith
  linarith

end StateStep

theorem stateStep_of (hExistsNodes : ExistsNodes) (hPrimeNumbers : PrimeNumbers) (hScaleNumbers : ScaleNumbers)
    (hAboveCurve : AboveCurve) : StateStep := by
  intro _ A d C n a s _ _ _ 𝒮 T c I u uo R B ς e δ hA hs st hR hB hu hn i
  classical
  have ok := hs.ok
  obtain ⟨-, -, -, -, -, -, hsz, -⟩ := hScaleNumbers hs
  have t6 : (10 : ℝ) ^ 6 ≤ tt s := (AbcNumberFields.LiftsT.T_num le_rfl).trans ok.1
  have hal : 57 ≤ AbcNumberFields.LiftsT.LiftLevelAtScale.al := by
    have := hs.exponent
    have := hs.order
    have := hs.accuracy
    nlinarith
  have tl : tt s ^ 57 ≤ s.lam := ok.pow_t hal
  have lJ : s.lam ^ 530 ≤ s.J := ok.pow_lam AbcNumberFields.LiftsT.LiftLevelAtScale.beta_lower_bound
  have logJ : Real.log s.J ≤ tt s := ok.2.2.2
  have hC : 198 * C ≤ tt s :=
    (AbcNumberFields.LiftsT.T_lin (by linarith only [(inferInstance : AbcNumberFields.LiftsT.Bd C).le, (AbcNumberFields.LiftsT.LiftLevelAtScale.m).cast_nonneg (α := ℝ)])).trans ok.1
  have C0 : 0 ≤ C := hA.nonneg
  have t1 : (1 : ℝ) ≤ tt s := le_trans (by norm_num) t6
  have lt6 : tt s ^ 6 ≤ s.lam := (pow_le_pow_right₀ t1 (by norm_num)).trans tl
  have tlam : tt s ≤ s.lam := (le_self_pow₀ t1 (by norm_num)).trans tl
  have t2l : tt s ^ 2 ≤ s.lam := (pow_le_pow_right₀ t1 (by norm_num)).trans lt6
  have t11 : 11 * tt s ≤ s.lam := by nlinarith only [t2l, t6, t1]
  have l6 : (10 : ℝ) ^ 6 ≤ s.lam := t6.trans tlam
  have l0 : 0 < s.lam := by linarith only [l6]
  have l1 : (1 : ℝ) ≤ s.lam := by linarith only [l6]
  have J20 : s.lam ^ 20 ≤ s.J := (pow_le_pow_right₀ l1 (by norm_num)).trans lJ
  have J1 : (1 : ℝ) ≤ s.J := (one_le_pow₀ l1).trans J20
  have lJ1 : s.lam ≤ s.J := (le_self_pow₀ l1 (by norm_num)).trans J20
  have hJ2 : 2 * s.lam ≤ s.J := by
    have : 2 * s.lam ≤ s.lam ^ 20 := by
      calc 2 * s.lam ≤ s.lam * s.lam := by gcongr; linarith only [l6]
        _ = s.lam ^ 2 := by ring
        _ ≤ s.lam ^ 20 := pow_le_pow_right₀ l1 (by norm_num)
    exact this.trans J20
  have J10 : s.J ≤ s.J ^ 10 := le_self_pow₀ J1 (by norm_num)
  have R0 : 0 ≤ R := Step.IsRat.range_nonneg st.rat
  obtain ⟨w, newPlaces_finite, wmesh, wD, wdist, wmean⟩ := st.rat.round hA one_pos (R' := R + 2) (by linarith only [])
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℕ, R₀ = ⌊R + 2⌋₊ := ⟨_, rfl⟩
  have wlab : HarderNarasimhan.IsIntegerLabel w R₀ := hR₀ ▸ StateStep.intLab_floor (by linarith only [R0]) wmesh
  have R₀le : (R₀ : ℝ) ≤ R + 2 := hR₀ ▸ Nat.floor_le (by linarith only [R0])
  set g := (c.box i).g
  have lab : ∀ t, HarderNarasimhan.IsIntegerLabel (g t • w) R₀ := fun t =>
    mesh_iff_intLab.1 ((g_step_range (g t) (δ := 1)).2 (mesh_iff_intLab.2 wlab))
  set k := ⌈s.lam⌉₊ with hk
  set m' := ⌈8 * s.J ^ 10 / k⌉₊ with hm'
  have hkl : s.lam ≤ k := Nat.le_ceil _
  have hku : (k : ℝ) ≤ 2 * s.lam := (Nat.ceil_lt_add_one l0.le).le.trans (by linarith only [l1])
  have k0 : 0 < k := by exact_mod_cast l0.trans_le hkl
  have hkm : 8 * s.J ^ 10 ≤ (k : ℝ) * m' := by
    have := Nat.le_ceil (8 * s.J ^ 10 / k)
    rw [div_le_iff₀ (by positivity)] at this
    linarith only [this]
  have hkmu : (k : ℝ) * m' ≤ 9 * s.J ^ 10 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 8 * s.J ^ 10 / k by positivity)
    rw [← hm'] at this
    have h1 : (k : ℝ) * m' ≤ k * (8 * s.J ^ 10 / k + 1) := by gcongr
    rw [mul_add, mul_div_cancel₀ _ (by positivity), mul_one] at h1
    have : (k : ℝ) ≤ s.J ^ 10 := hku.trans (hJ2.trans J10)
    linarith only [h1, this]
  have m0 : 0 < m' := by
    rcases Nat.eq_zero_or_pos m' with h | h
    · rw [h] at hkm
      push_cast at hkm
      linarith only [hkm, pow_pos (by linarith only [J1] : (0 : ℝ) < s.J) 10]
    · exact h
  obtain ⟨v, E, hv, hEg, hEz, hER, hexp⟩ := hExistsNodes (K := ℚ) (M := A.M) (k := k) (m' := m') (R := R₀)
    (fun t => g t • w) (r := nrm w) k0 m0 lab (fun t => StateStep.nrm_g _ _)
  have vinj : Function.Injective v := fun a b h => by
    by_contra hab
    exact E.apart hab (by simp [hEg, intCastMatrix₂, h])
  have km1 : 1 ≤ k * m' := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero k0.ne' m0.ne')
  set Z := StateStep.intData E v (k * m') hEg (fun a => by rw [hEz]; exact newPlaces_finite.mv _) (fun a => (hv a).2) km1 with hZdef
  have hOff : Z.Off (qq (0, 1)) := ⟨by simp [qq], fun a => by
    have := (hv a).1
    simp [Z, StateStep.intData, HarderNarasimhan.Data.lin, hEg, intCastMatrix₂, qq]
    omega⟩
  have lt2 : 2 ≤ s.lam * tt s ^ 2 :=
    le_trans (by linarith only [l6]) (le_mul_of_one_le_right l0.le (one_le_pow₀ t1))
  have hR3 : (R₀ : ℝ) ≤ 3 * s.lam * tt s ^ 2 := by linarith only [R₀le, hR, lt2]
  have hH : (Z.H : ℝ) ≤ 9 * s.J ^ 10 := by
    show (((k * m' : ℕ)) : ℝ) ≤ _
    push_cast
    exact hkmu
  have hX := StateStep.num_arg t1 lt6 l6 J20 hH (Nat.cast_nonneg _) hku (Nat.cast_nonneg _) hR3
  have hlX := StateStep.log_le_11 (by positivity) hX J1 logJ
  have hL : C * ((k : ℝ) * R₀) ^ 2 * Real.log (2 * Z.H * (k * R₀)) ≤ k * s.lam ^ 4 :=
    StateStep.num_height C0 hC t1 lt6 (Nat.cast_nonneg _) hku (Nat.cast_nonneg _) hR3 hlX
  have hZRR : (Z.RR : ℝ) = k * R₀ := by simp [HarderNarasimhan.Data.RR, Z, StateStep.intData, hER]
  obtain ⟨rat', mean'⟩ := StateStep.rat_fib hA k0 Z hOff (fun a => hER a) (B := B) (L := s.lam ^ 4) (μ := w.mean)
    (fun a => by show d.D (E.z a) ≤ B; rw [hEz]; exact (d.D_mv _ newPlaces_finite).trans_le wD)
    (fun a => by show (E.z a).mean = w.mean; rw [hEz]; exact (g_mean _ _).2) (by linarith only [wmean]) hL

  set y := (k : ℝ≥0)⁻¹ • Z.fib (qq (0, 1)) with hy
  have hRR : (Z.RR : ℝ) ≤ s.lam ^ 5 := by
    rw [hZRR]
    calc (k : ℝ) * R₀ ≤ (2 * s.lam) * (3 * s.lam * tt s ^ 2) :=
          mul_le_mul hku hR3 (Nat.cast_nonneg _) (by positivity)
      _ = 6 * s.lam ^ 2 * tt s ^ 2 := by ring
      _ ≤ s.lam * s.lam ^ 2 * s.lam := by
          gcongr
          linarith only [l6]
      _ = s.lam ^ 4 := by ring
      _ ≤ s.lam ^ 5 := pow_le_pow_right₀ l1 (by norm_num)
  have hlogH : Real.log (2 * Z.H * Z.RR) ≤ s.lam ^ 5 := by
    rw [hZRR]
    exact hlX.trans (t11.trans (le_self_pow₀ l1 (by norm_num)))
  have hsumD : ∑ a, d.D (Z.z a) ≤ s.J ^ 4 := by
    have hle : ∀ a, d.D (Z.z a) ≤ B := fun a => by
      show d.D (E.z a) ≤ B; rw [hEz]; exact (d.D_mv _ newPlaces_finite).trans_le wD
    have := Finset.sum_le_card_nsmul Finset.univ (fun a => d.D (Z.z a)) B fun a _ => hle a
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    calc ∑ a, d.D (Z.z a) ≤ k * B := this
      _ ≤ (2 * s.lam) * s.J := by
          rcases le_total 0 B with hB0 | hB0
          · exact mul_le_mul hku hB hB0 (by positivity)
          · have h1 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hB0
            have h2 : 0 ≤ 2 * s.lam * s.J := by positivity
            linarith only [h1, h2]
      _ ≤ s.J * s.J := by gcongr
      _ = s.J ^ 2 := by ring
      _ ≤ s.J ^ 4 := pow_le_pow_right₀ J1 (by norm_num)
  have exists_place_above₆ := AbcNumberFields.LiftsT.eventually_adm.1 (AbcNumberFields.LiftsT.op_fib (C₀ := 10) hA le_rfl 5
    (AbcNumberFields.LiftsT.lv (by intro _ _; omega))) s ok Z hRR hlogH hsumD
  have hnP := AbcNumberFields.LiftsT.eventually_adm.1 (AbcNumberFields.LiftsT.eventually_pow_nine_le_primeCount_atScale (C₀ := 10) le_rfl) s ok
  have hvJ : ∀ a, (v a : ℝ) ≤ s.J ^ 11 := fun a => by
    have : (v a : ℝ) ≤ k * m' := by exact_mod_cast (hv a).2
    calc (v a : ℝ) ≤ 9 * s.J ^ 10 := this.trans hkmu
      _ ≤ s.J * s.J ^ 10 := by gcongr; linarith only [hJ2, l6]
      _ = s.J ^ 11 := by ring
  have hlog11 : 2 * Real.log (s.J ^ 11) ≤ s.ti 7 * nP 10 s.J :=
    StateStep.two_mul_log_pow_le_inv_pow_mul tlam l6 J20 logJ hnP
  have hnodes := StateStep.most_nodes (C₀ := 10) (J := s.J) vinj (fun a => (hv a).1) hvJ hlog11
    (by unfold Sc.ti; exact pow_nonneg (inv_nonneg.2 l0.le) _)
  have good := (st.good.and exists_place_above₆).and hnodes
  have hε : ς + s.ti 5 + (k * k + k) * s.ti 7 ≤ ς + 2 * s.ti 3 := by
    have := StateStep.num_eps l6 (Nat.cast_nonneg k) hku
    unfold Sc.ti
    linarith only [this]
  set Q : PrimeWindow₂ 10 s.J → Prop := fun p => ((∀ a b, a ≠ b → ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) - v b) ∧
    ∀ a, ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ)) ∧ Above (T.low p) c I δ (uo p) with hQ
  set uo' : ∀ p, (𝒮 p).W.M.F := fun p => if Q p then
    (k : ℝ≥0)⁻¹ • hZ (p.1 : ℕ) (fun a => (v a : ℤ)) (fun a => g (v a) • uo p) 0 else 0 with huo'

  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ, Ψ = 𝔼 t : Fin (k * m'),
      dist (g ((t : ℕ) + 1) • w) ((k : ℝ≥0)⁻¹ • E.hn.fib ((((t : ℕ) + 1 : ℕ) : ℚ), 1)) ^ 2 := ⟨_, rfl⟩
  have hexp' : Ψ ≤ nrm w ^ 2 - nrm ((k : ℝ≥0)⁻¹ • E.hn.fib (0, 1)) ^ 2 + 4 * nrm w ^ 2 / k := by
    rw [hΨ]; exact hexp
  have hm1 : k * m' = (k * m' - 1) + 1 := by omega
  have ti5 : s.ti 5 ≤ 1 / 2 := by
    unfold Sc.ti
    rw [inv_pow, inv_le_comm₀ (by positivity) (by norm_num)]
    norm_num
    linarith only [le_self_pow₀ l1 (show 5 ≠ 0 by norm_num), l6]
  have ti50 : 0 ≤ s.ti 5 := by unfold Sc.ti; exact pow_nonneg (inv_nonneg.2 l0.le) _
  have kinv : ((k : ℝ≥0)⁻¹ : ℝ) ≤ 1 := by
    push_cast
    exact inv_le_one_of_one_le₀ (by exact_mod_cast k0)
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast k0
  have atP : ∀ p : PrimeWindow₂ 10 s.J, ((dist (A.reduceFiltration p.1 u) ((𝒮 p).inc (uo p)) ≤ e ∧ Above (T.low p) c I δ (uo p)) ∧
      (∀ E' : HarderNarasimhan.Data (A.res p.1).M k, Z.IsRed p.1 E' → ∀ x : ℤ × ℤ, E'.Off (x.1, x.2) →
        dist (A.reduceFiltration p.1 (Z.fib (qq x))) (E'.fib (x.1, x.2)) ≤ s.ti 5)) ∧
      ((∀ a b, a ≠ b → ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) - v b) ∧ ∀ a, ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ)) →
      Q p ∧ dist (A.reduceFiltration p.1 y.ctr) ((𝒮 p).inc (uo' p)) ≤ e + 5 ∧
        dist (g p.1 • uo p) (uo p) ≤ 3 * √Ψ + 2 * e + 5 := by
    rintro p ⟨⟨⟨hd, hab⟩, hf⟩, hnd⟩
    have hq : Q p := ⟨hnd, hab⟩
    set P := p.1 with hP
    have hc : Function.Injective fun a => ((v a : ℤ) : AlgebraicClosure (ZMod P)) :=
      StateStep.injective_intCast_of_not_dvd (P : ℕ) hnd.1
    have h0 : ∀ a, ((v a : ℤ) : AlgebraicClosure (ZMod P)) ≠ 0 := fun a h =>
      hnd.2 a ((CharP.intCast_eq_zero_iff _ (P : ℕ) _).1 h)
    set E' := StateStep.nodes (M := (A.res P).M) v hc (fun a => A.reduceFiltration P (E.z a)) E.R
      (fun a => Arith.isIntegerLabel_reduceFil _ (E.int a)) with hE'
    have hred : Z.IsRed P E' := ⟨fun _ => rfl, fun _ => rfl, rfl⟩
    have wu : dist (A.reduceFiltration P w) ((𝒮 p).inc (uo p)) ≤ 2 + e :=
      (dist_triangle _ (A.reduceFiltration P u) _).trans (add_le_add ((lipschitz_dist_reduction_le P w u).trans (by linarith only [wdist])) hd)
    have e0 : 0 ≤ e := dist_nonneg.trans hd
    refine ⟨hq, ?_, ?_⟩
    · have e1 : dist (A.reduceFiltration P y.ctr) (A.reduceFiltration P y) ≤ 2 := by
        refine (lipschitz_dist_reduction_le P _ _).trans ?_
        rw [show y.ctr = y.addConst (-y.mean) from rfl, Fil.dist_addConst_self (mass_arith A), abs_neg, mean']
        linarith only [wmean]
      have off0 : E'.Off (((0 : ℤ) : AlgebraicClosure (ZMod P)), ((1 : ℤ) : AlgebraicClosure (ZMod P))) :=
        StateStep.nodes_off _ _ _ _ _ fun a => by simpa using h0 a
      have f1 := hf E' hred (0, 1) off0
      have f2 := StateStep.dist_nodes_fib (𝒮 p) hc (fun a => A.reduceFiltration P (E.z a)) E.R
        (fun a => Arith.isIntegerLabel_reduceFil _ (E.int a)) h0 (fun a => g (v a) • uo p)
      have f3 : ∑ a, dist (A.reduceFiltration P (E.z a)) ((𝒮 p).inc (g (v a) • uo p)) ≤ k * (2 + e) := by
        have := Finset.sum_le_card_nsmul Finset.univ
          (fun a => dist (A.reduceFiltration P (E.z a)) ((𝒮 p).inc (g (v a) • uo p))) (2 + e) fun a _ => by
          rw [hEz, reduction_smul, Site.inc_act, _root_.dist_smul]
          exact wu
        rwa [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      have e2 : dist (A.reduceFiltration P y) ((𝒮 p).inc (uo' p)) ≤ s.ti 5 + (2 + e) := by
        simp only [huo', hq, ↓reduceIte]
        rw [Site.inc_smul, hy, Arith.reduceFil_smul, HCone.dist_smul]
        have := (dist_triangle _ _ _).trans (add_le_add f1 (f2.trans f3))
        rw [NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ (by linarith only [k1])]
        linarith only [this, mul_nonneg (sub_nonneg.2 k1) ti50]
      linarith only [dist_triangle (A.reduceFiltration P y.ctr) (A.reduceFiltration P y) ((𝒮 p).inc (uo' p)), e1, e2, ti5]
    · have h8 : 8 * k ≤ (P : ℕ) := by
        have : (8 * k : ℝ) ≤ (P : ℕ) := by
          calc (8 * k : ℝ) ≤ 8 * s.J := by linarith only [hku, hJ2]
            _ ≤ s.J * s.J := by gcongr; linarith only [hJ2, l6]
            _ = s.J ^ 2 := by ring
            _ ≤ s.J ^ 10 := pow_le_pow_right₀ J1 (by norm_num)
            _ ≤ _ := p.2.1
        exact_mod_cast this
      have h4 : 4 * (P : ℕ) ≤ (k * m' - 1) + 1 := by
        rw [← hm1]
        have : (4 * (P : ℕ) : ℝ) ≤ k * m' := by linarith only [p.2.2, hkm]
        exact_mod_cast this
      have hξ : ∀ x : ℕ, (∀ a, (x : Kbar P) ≠ ((v a : ℕ) : Kbar P)) →
          dist (A.reduceFiltration P ((k : ℝ≥0)⁻¹ • E.hn.fib ((x : ℚ), 1))) ((k : ℝ≥0)⁻¹ • E'.hn.fib ((x : Kbar P), 1)) ≤
            s.ti 5 := fun x hx => by
        have offQ : E.Off ((x : ℚ), 1) := ⟨by simp, fun a h => hx a (by
          rw [HarderNarasimhan.Data.lin, hEg] at h
          simp [intCastMatrix₂] at h
          have : x = v a := by exact_mod_cast (sub_eq_zero.1 (by linarith only [h] : (x : ℚ) - v a = 0))
          rw [this])⟩
        have offK : E'.Off ((((x : ℤ)) : AlgebraicClosure (ZMod P)), ((1 : ℤ) : AlgebraicClosure (ZMod P))) :=
          StateStep.nodes_off _ _ _ _ _ fun a h => hx a (by
            push_cast at h
            exact sub_eq_zero.1 h)
        have f := hf E' hred ((x : ℤ), 1) offK
        have offK' := offK
        rw [Int.cast_natCast, Int.cast_one] at offK'
        simp only [qq, Int.cast_natCast, Int.cast_one] at f
        rw [E.hnCurve_fiber_of_off offQ, E'.hnCurve_fiber_of_off offK', Arith.reduceFil_smul, HCone.dist_smul]
        exact (mul_le_of_le_one_left dist_nonneg kinv).trans f
      have mv := Step.move_at P (m := k * m' - 1) h8 h4 (g := g) (c.box i).g_add w
        (fun x : ℚ => (k : ℝ≥0)⁻¹ • E.hn.fib (x, 1)) (fun x => (k : ℝ≥0)⁻¹ • E'.hn.fib (x, 1))
        (fun a => ((v a : ℕ) : Kbar P)) hξ
      have eΨ := StateStep.expect_congr hm1.symm
        (fun t : ℕ => dist (g (t + 1) • w) ((k : ℝ≥0)⁻¹ • E.hn.fib (((t + 1 : ℕ) : ℚ), 1)) ^ 2)
      have mv' : dist (g P • A.reduceFiltration P w) (A.reduceFiltration P w) ≤ 3 * √Ψ + 2 * s.ti 5 := by
        rw [hΨ, ← eΨ]
        exact mv
      rw [← Site.inc_dist (𝒮 p), Site.inc_act]
      have t1 : dist (g P • (𝒮 p).inc (uo p)) (g P • A.reduceFiltration P w) ≤ 2 + e := by
        rw [_root_.dist_smul, dist_comm]
        exact wu
      linarith only [dist_triangle4 (g P • (𝒮 p).inc (uo p)) (g P • A.reduceFiltration P w) (A.reduceFiltration P w) ((𝒮 p).inc (uo p)),
        dist_comm (A.reduceFiltration P w) ((𝒮 p).inc (uo p)), t1, mv', wu, ti5]
  set I' := insert (c.name n) I with hI'
  have sub : I ⊆ I' := Finset.subset_insert _ _
  have : ∀ j, NeZero (size n s j) := fun j => ⟨by simp [size, Sc.sz]⟩
  have hq45 : ∀ j < n, ((size n s (j + 1) : ℕ) : ℝ) * s.J ^ 45 ≤ (size n s j : ℕ) := fun j hj => by
    have e : 3 * n + 51 - j = (3 * n + 51 - (j + 1)) + 1 := by omega
    simp only [size]
    rw [e]
    have := hsz (3 * n + 51 - (j + 1))
    have : (0 : ℝ) ≤ (s.sz n 10 (3 * n + 51 - (j + 1)) : ℝ) * s.J ^ 45 := by positivity
    linarith
  have hq2 : ∀ j, 2 ≤ size n s j := fun j => by simp [size, Sc.sz]
  have hmem : ∀ j ≤ n, c.name j ∈ I' := fun j hj => by
    rcases hj.lt_or_eq with hj | rfl
    · exact Finset.mem_insert_of_mem (st.mem j hj)
    · exact Finset.mem_insert_self _ _
  have h3 : 3 ≤ k := by exact_mod_cast (show (3 : ℝ) ≤ k by linarith only [hkl, l6])
  have hlk : (s.lN : ℝ) ≤ k := by rw [Sc.lN, Real.coe_toNNReal _ l0.le]; exact hkl
  have hv40 : ∀ a, (v a : ℝ) ≤ s.J ^ 40 := fun a => (hvJ a).trans (pow_le_pow_right₀ J1 (by norm_num))
  have hAb : ∀ p, Q p → Fix (CoordinateRestriction₂ I') (uo' p) ∧ Above (T.low p) c I' (δ + 2) (uo' p) := fun p hq => by
    simp only [huo', hq, ↓reduceIte]
    have num := hPrimeNumbers hs p
    have hinj : Function.Injective fun a => ((v a : ℕ) : ZMod (p.1 : ℕ)) := fun a b h =>
      StateStep.injective_intCast_of_not_dvd (K := ZMod (p.1 : ℕ)) (p.1 : ℕ) hq.1.1 (by simpa using h)
    exact hAboveCurve (T.low p) c i v num.1 num.2.1 hq45 hq2 le_rfl hmem
      ((st.fix p).mono (CutMap.funOf_coordinateRestriction sub))
      (fun E hE hind => hq.2 E hE (hind.mono (fun _ _ h => h) (CutMap.funOf_coordinateRestriction sub))) h3 hlk hv40 hinj
  have hnorm : nrm y.ctr ^ 2 ≤ nrm u ^ 2 - Ψ + 23 * s.lam * tt s ^ 2 := by
    have hy0 : nrm y.ctr ^ 2 ≤ nrm y ^ 2 := by
      rw [Fil.norm_centered_sq (mass_arith A)]
      linarith only [sq_nonneg y.mean]
    have hq01 : qq (0, 1) = ((0 : ℚ), (1 : ℚ)) := by simp [qq]
    have hyE : y = (k : ℝ≥0)⁻¹ • E.hn.fib (0, 1) := by
      rw [hy, hq01, E.hnCurve_fiber_of_off (hq01 ▸ hOff)]
      rfl
    have hr : nrm w ≤ nrm u + 2 := by
      unfold nrm
      linarith only [dist_triangle w u 0, wdist]
    rw [← hyE] at hexp'
    exact StateStep.num_norm (nrm_nonneg u) (nrm_nonneg w) hr hu hkl l6 (by linarith only [t6]) hexp' hy0
  refine ⟨Ψ, y.ctr, uo', ⟨rat'.mono (by linarith only [R₀le]) le_rfl, fun j hj => Finset.mem_insert_of_mem (st.mem j hj),
    fun p => ?_, good.mono hε fun p hp => ⟨(atP p hp).2.1, (hAb p (atP p hp).1).2⟩⟩, hnorm,
    good.mono hε fun p hp => (atP p hp).2.2⟩
  by_cases hq : Q p
  · exact (hAb p hq).1
  · simp only [huo', hq, ↓reduceIte]
    exact fun h _ => g_zero h

end AbcNumberFields.E.LiftsP
