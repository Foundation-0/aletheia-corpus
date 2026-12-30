module

public import AbcConjecture.Foundations.Spectral.Preorder.Construction

@[expose] public section

open Finset Filter Topology

namespace AbcFoundations

open ModOne

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

variable {O : ThresholdClass} [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}

theorem TensorLeModOne.of_res (hT : Integral T) (h : Res S T) : TensorLeModOne O S T := by
  obtain ⟨H, h⟩ := h.exists_ratRestriction_of_restriction
  have hH := zero_le_one.trans h.one_le
  refine TensorLeModOne.of_approx_lin hT (H + l1 S) fun η hη => (O.from_large 0).mono fun C _ n _ θ => ?_
  have h1 : H ^ n ≤ Real.exp ((H + l1 S) * n) :=
    (pow_le_exp hH n).trans (by gcongr; linarith [l1_nonneg S])
  have h2 : l1 (pw n S) ≤ Real.exp ((H + l1 S) * n) := (l1_tensorPow_le n S).trans (by gcongr; linarith)
  exact (((h.pw n).mono h1).tApprox (fun x => (abs_le_l1 _ x).trans h2) θ).mono (Real.exp_pos _).le
    (Real.one_le_exp (by positivity)) le_rfl

protected theorem TensorLeModOne.trans (hU : Integral U) (h : TensorLeModOne O S T) (h' : TensorLeModOne O T U) : TensorLeModOne O S U := by
  obtain ⟨r, hr, h'⟩ := h'.approx
  set b : ℝ := (Fintype.card (∀ v, Y v) : ℝ) with hb
  have hb0 : 0 ≤ b := Nat.cast_nonneg _
  refine TensorLeModOne.of_approx_lin hU (b + r) fun η hη => ?_
  have hK : 1 ≤ 2 + η + b := by linarith
  refine (ThresholdClass.From.scale' (ThresholdClass.From.and (h _ (half_pos hη)) (h' _ (half_pos hη))) hK).mono ?_
  rintro C hC n ⟨hCn, h, h'⟩ θ
  obtain ⟨J, hJ, A, e, W, h⟩ := h θ
  have hN : (Fintype.card (∀ v, Fin n → Y v) : ℝ) ≤ Real.exp (b * n) := by
    rw [card_pi_fin_fun, Nat.cast_pow]
    exact pow_le_exp hb0 n
  have key := TApprox.bind (S' := fun j => signImage (A j) (pw n T)) (c := fun j => (2 ^ e j)⁻¹)
    (fun x => by simpa only [div_eq_inv_mul] using h x)
    fun j => (h' _).signImage (A j) (Real.one_le_exp (by positivity)) hN (Real.exp_pos _).le
  rw [Fintype.card_fin] at key
  have hn : (1 : ℝ) ≤ n := (one_le_mul_of_one_le_of_one_le hK hC).trans hCn
  have hCn1 : (n : ℝ) ≤ C * n := le_mul_of_one_le_left n.cast_nonneg hC
  have hη' : η * n ≤ η * (C * n) := by gcongr
  have hb' : b * n ≤ b * (C * n) := by gcongr
  have hη0 : 0 ≤ η * n := by positivity
  refine key.mono ?_ ?_ (by rw [← Real.exp_add, add_mul])
  · have h1 : J * (Real.exp (b * n) * Real.exp (-((2 + η + b) * C) * n)) ≤
        Real.exp (-((2 + η + b) * C * n - η / 2 * n - b * n)) := by
      refine (mul_le_mul_of_nonneg_right hJ (by positivity)).trans_eq ?_
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    refine (add_le_add le_rfl h1).trans ?_
    rw [neg_mul, neg_mul]
    exact exp_add_exp_le (by nlinarith) (by nlinarith)
  · refine (mul_le_mul_of_nonneg_right hJ (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, ← add_mul, add_halves]

theorem TensorLeModOne.smul_left (h : TensorLeModOne O S T) (c : ℚ) : TensorLeModOne O (c • S) T := by
  refine fun η hη => ThresholdClass.From.mono (h η hη) fun C _ n hn θ => ?_
  obtain ⟨J, hJ, A, e, W, h⟩ := hn (θ * c ^ n)
  refine ⟨J, hJ, A, e, W, fun x => ?_⟩
  have : pw n (c • S) x = c ^ n * pw n S x := by simp [pw, prod_mul_distrib]
  simpa only [this, Rat.cast_mul, Rat.cast_pow, mul_assoc] using h x

theorem TensorLeModOne.res_left (hU : Integral U) (h : Res S T) (h' : TensorLeModOne O T U) : TensorLeModOne O S U := by
  obtain ⟨q, hq, hT⟩ := exists_integral_smul T
  have hq' : (q : ℚ) ≠ 0 := by positivity
  have h1 := Res.smul (q : ℚ)⁻¹ ((q : ℚ) • T)
  rw [inv_smul_smul₀ hq'] at h1
  exact (TensorLeModOne.of_res hT (h.trans h1)).trans hU (h'.smul_left q)

theorem TensorLeModOne.res_right (hU : Integral U) (h : TensorLeModOne O S T) (h' : Res T U) : TensorLeModOne O S U :=
  h.trans hU (TensorLeModOne.of_res hU h')

protected theorem TensorLeModOne.kr (U : (∀ v, Z v) → ℚ) (hU : Integral U) (h : TensorLeModOne O S T) :
    TensorLeModOne O (kr S U) (kr T U) := by
  have hu := l1_nonneg U
  refine fun η hη => (ThresholdClass.From.scale' (h η hη) (K := 1 + l1 U) (by linarith)).mono ?_
  rintro C hC n ⟨-, hn⟩ θ
  obtain ⟨J, hJ, hA⟩ := hn θ
  have h1 := hA.kr (hU.pw n) fun z => (abs_le_l1 _ z).trans (l1_tensorPow_le n U)
  refine ⟨J, hJ, (h1.rename _ _ (tensorPow_kronecker_apply n S U) (tensorPow_kronecker_apply n T U)).mono ?_⟩
  have : l1 U * n ≤ l1 U * (C * n) := by gcongr; exact le_mul_of_one_le_left n.cast_nonneg hC
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith

protected theorem TensorLeModOne.push [Fintype V'] [DecidableEq V'] (f : V → V') (h : TensorLeModOne O S T) :
    TensorLeModOne O (push f S) (push f T) := by
  refine fun η hη => ThresholdClass.From.mono (h η hη) fun C _ n hn θ => ?_
  obtain ⟨J, hJ, hA⟩ := hn θ
  exact ⟨J, hJ, (hA.push f).rename (fun _ z v i => z i v) (fun _ => Equiv.piComm _) (fun _ => rfl) fun _ => rfl⟩

protected theorem TensorLeModOne.pw (h : TensorLeModOne O S T) (k : ℕ) : TensorLeModOne O (pw k S) (pw k T) := by
  rcases k.eq_zero_or_pos with rfl | hk
  · exact TensorLeModOne.of_res (fun _ => ⟨1, by simp [pw]⟩) (Res.sub' (fun _ _ => Fin.elim0) fun _ => by simp [pw])
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  refine fun η hη => (ThresholdClass.From.scale (h (η / k) (by positivity)) le_rfl).mono ?_
  rintro C hC n ⟨-, hn⟩ θ
  have hnk : (n : ℝ) ≤ (n * k : ℕ) := by
    push_cast
    exact le_mul_of_one_le_right n.cast_nonneg hk'
  obtain ⟨J, hJ, hA⟩ := hn (n * k) (by rwa [one_mul]) θ
  refine ⟨J, hJ.trans_eq ?_, (hA.rename _ _ (tensorPow_tensorPow_blocks n k S) (tensorPow_tensorPow_blocks n k T)).mono ?_⟩
  · congr 1
    push_cast
    field_simp
  · rw [Real.exp_le_exp, one_mul, neg_mul, neg_mul, neg_le_neg_iff]
    gcongr

private theorem tApprox_blocks {l m r : ℕ} {acc J H : ℝ} {T : (∀ v, Y v) → ℚ}
    (h : ∀ θ, TApprox θ acc J H (pw l (pw m S)) T) (θ : ℝ) :
    TApprox θ ((Fintype.card (∀ v, X v) : ℝ) ^ r * acc) ((Fintype.card (∀ v, X v) : ℝ) ^ r * J) H
      (pw (l * m + r) S) T := by
  classical
  obtain ⟨g₀, g₁, hg⟩ := tensorPow_split l m r S
  set a : (∀ v, Fin r → X v) → ∀ v, (Fin (l * m + r) → X v) → SignType :=
    fun x₀ v x => if x₀ v = g₀ v x then 1 else 0 with ha
  have key := TApprox.bind (θ := θ) (acc := 0) (S := pw (l * m + r) S) (W := 0)
    (S' := fun x₀ x => (∏ v, (a x₀ v (x v) : ℚ)) * pw l (pw m S) fun v => g₁ v (x v))
    (c := fun x₀ => θ * pw r S x₀) (fun x => ?_) fun x₀ => (h _).sub (a x₀) g₁ fun _ => rfl
  · simpa only [zero_add, card_pi_fin_fun, Nat.cast_pow] using key
  · rw [Fintype.sum_eq_single fun v => g₀ v (x v)]
    · simp [ha, hg, mul_assoc]
    · intro x₀ hx
      obtain ⟨v, hv⟩ := Function.ne_iff.1 hx
      rw [prod_eq_zero (mem_univ v) (by simp [ha, hv])]
      simp

theorem TensorLeModOne.of_asymptotic (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ η : ℝ, 0 < η → ∃ m J : ℕ, 0 < m ∧ (J : ℝ) ≤ Real.exp (η * m) ∧
      TensorLeModOne O (pw m S) (kr (unitOn (A := Fin J) univ) (pw m T))) : TensorLeModOne O S T := by
  have ht := l1_nonneg T
  refine TensorLeModOne.of_approx_lin hT (l1 T) fun η hη => ?_
  have hη' : 0 < η / 3 := by positivity
  obtain ⟨m, J, hm, hJ, h⟩ := h _ hη'
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  set c : ℝ := (Fintype.card (∀ v, X v) : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  set N := (c + 1) ^ m with hN
  have hN0 : 0 ≤ N := by positivity
  refine ((ThresholdClass.From.scale (h _ hη') (K := 4 * m) (by linarith)).and
    ((O.from_large N).and (O.from_large (N / (η / 3))))).mono ?_
  rintro C hC n ⟨⟨hCn, h⟩, hNn, hNη⟩ θ
  obtain ⟨l, r, hr, rfl⟩ : ∃ l r, r < m ∧ n = l * m + r :=
    ⟨n / m, n % m, Nat.mod_lt _ hm, (Nat.div_add_mod' n m).symm⟩
  set n := l * m + r with hn
  have hn' : (n : ℝ) = l * m + r := by simp [hn]
  have hr' : (r : ℝ) ≤ m := Nat.cast_le.2 hr.le
  have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
  have hmC : (m : ℝ) ≤ m * C := le_mul_of_one_le_right m.cast_nonneg hC
  have hnl : (n : ℝ) ≤ 2 * (l * m) := by linarith
  have hlm : (l : ℝ) ≤ l * m := le_mul_of_one_le_right l.cast_nonneg hm'
  have hcr : c ^ r ≤ N := (pow_le_pow_left₀ hc0 (by linarith) r).trans (pow_le_pow_right₀ (by linarith) hr.le)
  have hblock : ∀ θ, TApprox θ (Real.exp (-(4 * m * C) * l)) (Real.exp (η / 3 * n) * Real.exp (η / 3 * n))
      (Real.exp (l1 T * n)) (pw l (pw m S)) (pw n T) := fun θ => by
    obtain ⟨J', hJ', hA⟩ := h l (by linarith) θ
    have h1 : ApproxMod1 θ _ J' (pw l (pw m S)) (kr (unitOn (A := Fin l → Fin J) univ) (pw l (pw m T))) :=
      hA.rename (fun _ x => x) (fun v => (Equiv.arrowProdEquivProdArrow _ _ _).symm) (fun _ => rfl) fun y => by
        simp only [tensorPow_kronecker_apply, Equiv.apply_symm_apply, tensorPow_unitOn_eq]
    have h2 : l1 (pw l (pw m T)) ≤ Real.exp (l1 T * (l * m : ℕ)) := by
      rw [l1_tensorPow, l1_tensorPow, ← pow_mul']
      exact pow_le_exp ht _
    have h3 : IsBoundedDenomRestriction (l1 T ^ r) (pw l (pw m T)) (pw n T) := by
      simpa [hn] using (tensorPow_mul T l m).2.trans_isBoundedDenomRestriction (IsBoundedDenomRestriction.tensorPow_ratRestriction_of_le hT h0 (abs_le_l1 T) (Nat.le_add_right _ r))
    refine ((h1.tApprox_unit (Real.one_le_exp (by positivity)) h2).right h3).mono le_rfl ?_ ?_
    · refine mul_le_mul (hJ'.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hη'.le)))
        ?_ (by positivity) (by positivity)
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
      refine (pow_le_pow_left₀ J.cast_nonneg hJ l).trans ?_
      rw [← Real.exp_nat_mul, mul_left_comm]
      gcongr
      linarith
    · rw [hn', mul_add, Real.exp_add, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_exp ht r) (Real.exp_pos _).le
  refine (tApprox_blocks hblock θ).mono ?_ ?_ le_rfl
  · refine (mul_le_mul_of_nonneg_right (hcr.trans (hNn.trans (le_exp _))) (Real.exp_pos _).le).trans ?_
    have h1 : (n : ℝ) ≤ C * n := le_mul_of_one_le_left n.cast_nonneg hC
    have h2 : C * n ≤ C * (2 * (l * m)) := by gcongr
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  · rw [div_le_iff₀' hη'] at hNη
    refine (mul_le_mul_of_nonneg_right (hcr.trans (hNη.trans (le_exp _))) (by positivity)).trans_eq ?_
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring

theorem PFun.Mod.le {P : Type} {F : PFun P} (hF : F.Mod O) (hT : Integral T) (h0 : T ≠ 0) (h : TensorLeModOne O S T)
    (hS : Integral S) (hS0 : S ≠ 0) (y : V → P) : F.val (at' S y) ≤ F.val (at' T y) := hF S T y hS hT hS0 h0 h

end AbcFoundations
