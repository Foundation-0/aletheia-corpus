module

public import AbcConjecture.Foundations.Spectral.PreorderDuality.Words

@[expose] public section

open Finset

namespace AbcFoundations

open ModOne

set_option linter.unusedSectionVars false

variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  {O : ThresholdClass}

omit [∀ v, Fintype (X v)] in
theorem TensorLeModOne.eq_zero {S : (∀ v, X v) → ℚ} (h : TensorLeModOne O S (0 : (∀ v, Y v) → ℚ)) : S = 0 := by
  by_contra hS
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hS
  have hx' : (S x : ℝ) ≠ 0 := by exact_mod_cast hx
  obtain ⟨f, -, hf⟩ := h 1 one_pos
  obtain ⟨n, hn⟩ := exists_nat_ge (f 1)
  obtain ⟨J, -, C, k, Z, hZ⟩ := hf 1 le_rfl (n + 1) (hn.trans (by simp)) (1 / 2 / (S x : ℝ) ^ (n + 1))
  have hpw : pw (n + 1) (0 : (∀ v, Y v) → ℚ) = 0 := funext fun z => by simp [pw]
  have hz := hZ fun v _ => x v
  have he : Real.exp (-1 * ((n + 1 : ℕ) : ℝ)) < 1 / 2 := by
    refine lt_of_le_of_lt (Real.exp_le_exp.2 (show _ ≤ -1 by simp)) ?_
    linarith [Real.exp_neg_one_lt_d9]
  rw [hpw] at hz
  simp only [signImage, tensorImage, mul_zero, pw, prod_const, card_univ, Fintype.card_fin, Rat.cast_pow, Pi.zero_apply,
    Rat.cast_zero, zero_div, sum_const_zero, sub_zero, div_mul_cancel₀ _ (pow_ne_zero _ hx')] at hz
  obtain ⟨h₁, h₂⟩ := abs_lt.1 (hz.trans_lt he)
  have h₁' : (Z fun v _ => x v) < 1 := by exact_mod_cast (show ((Z fun v _ => x v : ℤ) : ℝ) < 1 by linarith)
  have h₂' : 0 < Z fun v _ => x v := by exact_mod_cast (show (0 : ℝ) < (Z fun v _ => x v : ℤ) by linarith)
  omega

namespace OrderDual

variable [Nonempty V]

theorem from_all_powers {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0) (h : TensorLeModOne O S T) :
    ∃ r : ℝ, ∀ η : ℝ, 0 < η → ∀ L : ℝ, 1 ≤ L → O.From fun C n => ∀ k ≤ n, ∀ θ : ℝ,
      TApprox θ (Real.exp (-(L * C) * n)) (Real.exp (η * n)) (Real.exp (r * n)) (pw k S) (pw k T) := by
  obtain ⟨r, hr, h⟩ := h.approx
  have ht := l1_nonneg T
  refine ⟨r + l1 T, fun η hη L hL => ?_⟩
  set c : ℝ := (Fintype.card (∀ v, X v) : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  set K := 1 + c / η with hK
  have hK1 : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  refine (ThresholdClass.From.scale (h η hη) (one_le_mul_of_one_le_of_one_le hK1 hL)).mono ?_
  rintro C hC n ⟨-, h⟩ k hk θ
  have hk' : (k : ℝ) ≤ n := Nat.cast_le.2 hk
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  rcases le_total (n : ℝ) (K * k) with hn | hn
  · have hn' : (n : ℝ) ≤ K * L * k := hn.trans (by gcongr; exact le_mul_of_one_le_right (by linarith) hL)
    refine (h k hn' θ).mono ?_ (by gcongr) (by gcongr; linarith)
    have := mul_le_mul_of_nonneg_left hn (show 0 ≤ L * C by positivity)
    rw [Real.exp_le_exp]
    linarith
  · refine (tApprox_entries _ hT h0 k θ).mono (Real.exp_pos _).le ?_ ((pow_le_exp ht k).trans (by gcongr; linarith))
    rw [card_pi_fin_fun, Nat.cast_pow]
    refine (pow_le_exp hc0 k).trans (Real.exp_le_exp.2 ?_)
    have h1 := mul_le_mul_of_nonneg_left hn hη.le
    have h2 : η * (K * k) = η * k + c * k := by rw [hK]; field_simp
    nlinarith

theorem Apart.tLe_add {S T R : (∀ v, X v) → ℚ} (hA : Apart T R) (hT : Integral T) (h0 : T ≠ 0) (hR : Integral R)
    (hTR : Integral (T + R)) (h : TensorLeModOne O S T) : TensorLeModOne O (S + R) (T + R) := by
  obtain ⟨r, h⟩ := from_all_powers hT h0 h
  have hρ := l1_nonneg R
  refine TensorLeModOne.of_approx_lin hTR (r + l1 R) fun η hη => ?_
  refine ((h _ (half_pos hη) (2 + l1 R) (by linarith)).and
    ((O.from_large 1).and (O.from_large (2 * 2 / (η / 2) ^ 2)))).mono ?_
  rintro C hC n ⟨h, hn1, hn2⟩ θ
  have key := TApprox.bind (θ := θ) (acc := 0) (S := pw n (S + R)) (W := 0) (S' := fun k : Fin (n + 1) => layer n k S R)
    (c := fun _ => θ) (fun x => by simp [tensorPow_add_eq_sum_layer, mul_sum])
    fun k => hA.tApprox_layer hR (Nat.le_of_lt_succ k.2) (h k (Nat.le_of_lt_succ k.2) θ)
  rw [Fintype.card_fin, zero_add, Nat.cast_add_one] at key
  refine key.mono ?_ ?_ (by rw [← Real.exp_add, add_mul])
  · refine (mul_le_mul_of_nonneg_right (Real.add_one_le_exp n) (by positivity)).trans ?_
    have h1 : (n : ℝ) ≤ C * n := le_mul_of_one_le_left n.cast_nonneg hC
    have h2 := mul_le_mul_of_nonneg_left h1 hρ
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith
  · have h1 : (n : ℝ) + 1 ≤ Real.exp (η / 2 * n) := le_trans (by linarith) (lin_le_exp (half_pos hη) hn2)
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
    rw [← Real.exp_add, ← add_mul, add_halves]

theorem integral_sum {ι : Type} (s : Finset ι) {F : ι → (∀ v, X v) → ℚ} (h : ∀ i, Integral (F i)) :
    Integral (∑ i ∈ s, F i) := fun x => by
  choose f hf using h
  exact ⟨∑ i ∈ s, f i x, by simp [Finset.sum_apply, hf]⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem tLe_sum_of_marks {S T : ι → (∀ v, X v) → ℚ} (μ : ∀ v, X v → Option ι) (hS : ∀ i, Integral (S i))
    (hT : ∀ i, Integral (T i) ∧ T i ≠ 0) (mS : ∀ i x, S i x ≠ 0 → ∀ v, μ v (x v) = none)
    (mT : ∀ i x, T i x ≠ 0 → ∀ v, μ v (x v) = some i) (h : ∀ i, TensorLeModOne O (S i) (T i)) :
    TensorLeModOne O (∑ i, S i) (∑ i, T i) := by
  have hint : ∀ (s : Finset ι) i, Integral (s.piecewise T S i) := fun s i => by
    unfold piecewise
    split_ifs
    exacts [(hT i).1, hS i]
  have key : ∀ s : Finset ι, TensorLeModOne O (∑ i, S i) (∑ i, s.piecewise T S i) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact TensorLeModOne.of_res (integral_sum _ (hint _)) (by simpa using Res.refl _)
    | insert j s hj ih =>
      refine ih.trans (integral_sum _ (hint _)) ?_
      have hrest : ∑ i ∈ univ.erase j, (insert j s).piecewise T S i = ∑ i ∈ univ.erase j, s.piecewise T S i :=
        sum_congr rfl fun i hi => piecewise_insert_of_ne _ _ _ (ne_of_mem_erase hi)
      have hnew := integral_sum univ (hint (insert j s))
      rw [← add_sum_erase _ _ (mem_univ j), piecewise_insert_self, hrest] at hnew
      rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ (mem_univ j), piecewise_insert_self, hrest,
        piecewise_eq_of_notMem _ _ _ hj]
      refine Apart.tLe_add ⟨fun v x => μ v x = some j, mT j, fun x hx v hv => ?_⟩ (hT j).1 (hT j).2
        (integral_sum _ (hint s)) hnew (h j)
      rw [Finset.sum_apply] at hx
      obtain ⟨i, hi, hx⟩ := exists_ne_zero_of_sum_ne_zero hx
      unfold piecewise at hx
      split_ifs at hx
      · exact ne_of_mem_erase hi (Option.some.inj ((mT i x hx v).symm.trans hv))
      · exact Option.some_ne_none j (hv.symm.trans (mS i x hx v))
  simpa using key univ

def marked {A : V → Type} (o : Option ι) (g : ∀ v, A v → X v) (S : (∀ v, X v) → ℚ) (z : ∀ v, Option ι × A v) : ℚ :=
  if ∀ v, (z v).1 = o then S fun v => g v (z v).2 else 0

section
variable {A : V → Type} [∀ v, Fintype (A v)] {o : Option ι} {g : ∀ v, A v → X v} {S : (∀ v, X v) → ℚ}

theorem marked_intRestriction : IsIntegerRestriction (marked o g S) S :=
  IsIntegerRestriction.sub (fun _ z => if z.1 = o then 1 else 0) (fun v z => g v z.2) fun z => by
    simp [marked, apply_ite (Int.cast : ℤ → ℚ), Fintype.prod_boole]

theorem marked_mark {z : ∀ v, Option ι × A v} (h : marked o g S z ≠ 0) (v : V) : (z v).1 = o :=
  by_contra fun hv => h (ite_eq_right fun hall => hv (hall v))

theorem marked_apply (a : ∀ v, A v) : marked o g S (fun v => (o, a v)) = S fun v => g v (a v) :=
  ite_eq_left fun _ => rfl
end

theorem tLe_sum_directSum_of_integral {W : ι → V → Type} [∀ i v, Fintype (W i v)] {S : ι → (∀ v, X v) → ℚ}
    {T : ∀ i, (∀ v, W i v) → ℚ} (hS : ∀ i, Integral (S i)) (hT : ∀ i, Integral (T i) ∧ T i ≠ 0)
    (h : ∀ i, TensorLeModOne O (S i) (T i)) : TensorLeModOne O (∑ i, S i) (tensorDirectSum T) := by
  have hD : Integral (tensorDirectSum T) := Integral.integral_directSum fun i => (hT i).1
  rcases isEmpty_or_nonempty (∀ v, X v) with hX | ⟨⟨x₀⟩⟩
  · exact TensorLeModOne.of_res hD ⟨fun _ _ _ => 0, fun x => isEmptyElim x⟩
  choose w₀ _ using fun i => Function.ne_iff.1 (hT i).2
  let S' : ι → (∀ v, Option ι × X v × ∀ i, W i v) → ℚ := fun i => marked none (fun _ a => a.1) (S i)
  let T' : ι → (∀ v, Option ι × X v × ∀ i, W i v) → ℚ := fun i => marked (some i) (fun _ a => a.2 i) (T i)
  have hT' : ∀ i, Integral (T' i) := fun i => marked_intRestriction.integral (hT i).1
  have back : ∀ i, Res (T i) (T' i) := fun i =>
    Res.sub' (fun v y => (some i, x₀ v, Function.update (fun j => w₀ j v) i y)) fun y => by
      simp only [T', marked_apply, Function.update_self]
  have main : TensorLeModOne O (∑ i, S' i) (∑ i, T' i) :=
    tLe_sum_of_marks (fun _ z => z.1) (fun i => marked_intRestriction.integral (hS i))
      (fun i => ⟨hT' i, (back i).ne_zero (hT i).2⟩) (fun _ _ => marked_mark) (fun _ _ => marked_mark)
      fun i => ((h i).res_right (hT' i) (back i)).res_left (hT' i) marked_intRestriction.res
  refine (main.res_right hD (Res.sum_res_tensorDirectSum fun i => marked_intRestriction.res)).res_left hD ?_
  refine Res.sub' (fun v x => (none, x, fun j => w₀ j v)) fun x => ?_
  simp only [Finset.sum_apply, S', marked_apply]

theorem tLe_sum_directSum {W : ι → V → Type} [∀ i v, Fintype (W i v)] {S : ι → (∀ v, X v) → ℚ}
    {T : ∀ i, (∀ v, W i v) → ℚ} (hT : ∀ i, Integral (T i) ∧ T i ≠ 0) (h : ∀ i, TensorLeModOne O (S i) (T i)) :
    TensorLeModOne O (∑ i, S i) (tensorDirectSum T) := by
  obtain ⟨u⟩ := ‹Nonempty V›
  obtain ⟨q, hq, hS⟩ := exists_integral_smul (attachIndex u S)
  have hq' : (q : ℚ) ≠ 0 := by positivity
  have := (tLe_sum_directSum_of_integral (S := fun i => (q : ℚ) • S i) (fun i x => hS fun v => (x v, i)) hT
    fun i => (h i).smul_left q).smul_left (q : ℚ)⁻¹
  rwa [← smul_sum, inv_smul_smul₀ hq'] at this

theorem tLe_add {S S' : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {J J' : ℕ} (hT : Integral T) (h0 : T ≠ 0)
    (h : TensorLeModOne O S (kr (unitOn (A := Fin J) univ) T)) (h' : TensorLeModOne O S' (kr (unitOn (A := Fin J') univ) T)) :
    TensorLeModOne O (S + S') (kr (unitOn (A := Fin (J + J')) univ) T) := by
  have zero : ∀ {R : (∀ v, X v) → ℚ}, TensorLeModOne O R (kr (unitOn (A := Fin 0) univ) T) → R = 0 := fun hR =>
    TensorLeModOne.eq_zero (Subsingleton.elim (kr (unitOn (A := Fin 0) univ) T) 0 ▸ hR)
  rcases J with _ | J
  · rwa [zero h, zero_add, zero_add]
  rcases J' with _ | J'
  · rwa [zero h', add_zero S]
  let A : Bool → Type := fun b => Fin (cond b J J' + 1)
  have hsum := tLe_sum_directSum (S := fun b => cond b S S') (T := fun b => kr (unitOn (A := A b) univ) T)
    (fun b => ⟨(integral_unitOn _).kr hT, kronecker_ne_zero₂ (unitOn_ne_zero _) h0⟩) (by rintro (_ | _); exacts [h', h])
  rw [Fintype.sum_bool] at hsum
  refine hsum.res_right ((integral_unitOn _).kr hT) (IsIntegerRestriction.res ?_)
  obtain ⟨D, hD, hres⟩ := directSum_eq_sum_intRestriction fun b => kr (unitOn (A := A b) (univ : Finset V)) T
  choose R hR hRT using fun b => (hres b).exists_sum
  have hsplit : tensorDirectSum (fun b => kr (unitOn (A := A b) (univ : Finset V)) T) = ∑ p : Σ b, A b, R p.1 p.2 := by
    rw [hD, Fintype.sum_sigma]
    exact sum_congr rfl fun b _ => hR b
  rw [hsplit]
  exact (IsIntegerRestriction.sum fun p : Σ b, A b => hRT p.1 p.2).trans ((unitOn_mono univ (by simp [A])).kr (IsIntegerRestriction.refl T))

end OrderDual

end AbcFoundations
