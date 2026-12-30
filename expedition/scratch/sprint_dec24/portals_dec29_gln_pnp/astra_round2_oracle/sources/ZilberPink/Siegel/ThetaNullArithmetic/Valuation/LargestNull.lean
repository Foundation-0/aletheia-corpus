import ZilberPink.Siegel.ThetaNullArithmetic.Valuation.Part02

set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.ThetaNullArithmetic
open Matrix SiegelZilberPink.SiegelHeightBound
variable {g : ℕ}

section val
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
  {h : ℤ} {ζ : ℤ → F} {u : SymplecticIntVec g → F}

lemma v_nat (n : ℕ) : v (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => push_cast; exact v.map_add_le ih (by simp)
lemma v_root {ω : F} {n : ℕ} (hn : n ≠ 0) (e : ω ^ n = 1) : v ω = 1 := by
  have := congrArg v e
  rw [map_pow, map_one] at this
  exact (pow_eq_one_iff_of_nonneg zero_le' hn).1 this
lemma zpow_one (S : Sys h ζ u) (n : ℤ) : ζ n ^ (8 * h.natAbs ^ 2) = 1 := by
  rw [← zeta_nat_mul S, ← zper S n]; congr 1; push_cast; rw [sq_abs]
lemma v_zeta (S : Sys h ζ u) (h0 : h ≠ 0) (n : ℤ) : v (ζ n) = 1 :=
  v_root v (by have := Int.natAbs_pos.2 h0; positivity) (zpow_one S n)
lemma root_one {ω : F} {n : ℕ} (hn : v (n : F) = 1) (e : ω ^ n = 1) (h1 : v (ω - 1) < 1) : ω = 1 := by
  by_contra hne
  have n0 : n ≠ 0 := by rintro rfl; simp at hn
  have vω := v_root v n0 e
  have a : ∀ i : ℕ, v (ω ^ i - 1) < 1 := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      have : ω ^ (i + 1) - 1 = ω * (ω ^ i - 1) + (ω - 1) := by ring
      rw [this]
      exact v.map_add_lt (by rwa [map_mul, vω, one_mul]) h1
  have s : ∑ i ∈ Finset.range n, ω ^ i = 0 := by
    have := geom_sum_mul ω n
    rw [e, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hne)
  have t : v (∑ i ∈ Finset.range n, (ω ^ i - 1)) < 1 := v.map_sum_lt one_ne_zero fun i _ => a i
  rw [Finset.sum_sub_distrib, s, zero_sub, Valuation.map_neg] at t
  simp [hn] at t
lemma v_per (S : Sys h ζ u) (h0 : h ≠ 0) (a n : SymplecticIntVec g) : v (u (a + (2 * h) • n)) = v (u a) := by
  rw [S.per, map_mul, v_zeta v S h0, one_mul]
lemma valuation_prod_le_shifted_prod (S : Sys h ζ u) (h0 : h ≠ 0) (a b c d y : SymplecticIntVec g) (e : a + b + c + d + (2 : ℤ) • y = 0) :
    ∃ m : SymplecticIntVec g, v 2 ^ g * (v (u a) * v (u b) * v (u c) * v (u d)) ≤
      v (u (a + y + h • m)) * v (u (b + y + h • m)) * v (u (c + y + h • m)) * v (u (d + y + h • m)) := by
  obtain ⟨m, hm⟩ := Finite.exists_max fun m : SymplecticIndex g → Fin 2 =>
    v (u (a + y + h • hf m)) * v (u (b + y + h • hf m)) * v (u (c + y + h • hf m)) * v (u (d + y + h • hf m))
  refine ⟨hf m, ?_⟩
  have := congrArg v (S.riemannRelation₂.choose_spec a b c d y e)
  simp only [map_mul, map_pow] at this
  rw [this]
  refine v.map_sum_le fun i _ => ?_
  simp only [map_mul, v_zeta v S h0, one_mul]
  exact hm i
lemma ex_top (S : Sys h ζ u) (h0 : h ≠ 0) (a : SymplecticIntVec g) : ∃ m, ∀ m', v (u (a + h • m')) ≤ v (u (a + h • m)) :=
  ex_max (fun m => v (u (a + h • m))) (N := 2) (by norm_num) fun m n => by
    have : a + h • (m + (2 : ℤ) • n) = a + h • m + (2 * h) • n := by module
    rw [this, v_per v S h0]
lemma ex_trop (S : Sys h ζ u) (h0 : h ≠ 0) (h2 : v 2 = 1) : ∃ ψ, Trop h (fun a => v (u a)) ψ := by
  choose m hm using ex_top v S h0
  refine ⟨fun a => v (u (a + h • m a)), fun a => by rw [S.even], fun a b c d y e => ?_, hm, fun a => ⟨m a, rfl⟩⟩
  simpa [h2] using valuation_prod_le_shifted_prod v S h0 a b c d y e
lemma psi_ne (H : NullNonzeroInEachClass h u) {ψ : SymplecticIntVec g → Γ} (T : Trop h (fun a => v (u a)) ψ) (a : SymplecticIntVec g) : ψ a ≠ 0 := by
  obtain ⟨m, hm⟩ := H a
  intro e
  have := T.le a m
  rw [e, le_zero_iff] at this
  exact hm (by simpa using this)
lemma psi_top {ψ : SymplecticIntVec g → Γ} (T : Trop h (fun a => v (u a)) ψ) {a : SymplecticIntVec g} (ha : Top v h u a) : ψ a = v (u a) := by
  obtain ⟨m, hm⟩ := T.ex a
  exact le_antisymm (hm ▸ ha m) (T.le1 a a 0 (by simp))

lemma v_bound (S : Sys h ζ u) (h0 : h ≠ 0) {B : Γ} (hB : ∀ m, v (u (h • m)) ≤ B) (a : SymplecticIntVec g) :
    v (2 ^ g * u a) ≤ B := by
  obtain ⟨b, hb⟩ := ex_max (fun a => v (u a)) (N := 2 * h) (by omega) (v_per v S h0)
  rw [map_mul, map_pow]
  refine (mul_le_mul' le_rfl (hb a)).trans ?_
  by_cases z : v (u b) = 0
  · simp [z]
  obtain ⟨m, hm⟩ := valuation_prod_le_shifted_prod v S h0 b b b (-b) (-b) (by module)
  rw [add_neg_cancel, zero_add, S.even] at hm
  have h1 : v 2 ^ g * v (u b) ^ 3 * v (u b) ≤ B ^ 3 * v (u b) := by
    refine le_trans (le_of_eq ?_) (hm.trans ((mul_le_mul' (mul_le_mul' (mul_le_mul' (hB m) (hB m)) (hB m)) (hb _)).trans
      (le_of_eq ?_)))
    · rw [pow_three]; ac_rfl
    · rw [pow_three]; ac_rfl
  have h2 := le_of_mul_le_mul_right h1 (zero_lt_iff.2 z)
  have h3 : v 2 ^ g ≤ 1 := pow_le_one' (by simpa using v_nat v 2) g
  refine (pow_le_pow_iff_left₀ zero_le' zero_le' (n := 3) (by norm_num)).1 (le_trans ?_ h2)
  rw [mul_pow]
  refine mul_le_mul' ?_ le_rfl
  rw [pow_three]
  exact mul_le_of_le_one_right' (mul_le_one' h3 h3)
lemma v_le_one (S : Sys h ζ u) (h0 : h ≠ 0) (h2 : v 2 = 1) (hB : ∀ m, v (u (h • m)) ≤ 1) (a : SymplecticIntVec g) :
    v (u a) ≤ 1 := by simpa [h2] using v_bound v S h0 hB a
lemma integral (S : Sys h ζ u) (h0 : h ≠ 0) (R : Subring F) (hR : ∀ m, u (h • m) ∈ R) (a : SymplecticIntVec g) :
    IsIntegral R (2 ^ g * u a) := by
  have := iInf_valuationSubring_superset (s := (R : Set F))
  rw [Subring.closure_eq] at this
  have m : 2 ^ g * u a ∈ (integralClosure R F).toSubring := by
    rw [← this, Subring.mem_iInf]
    rintro ⟨V, hV⟩
    exact (V.valuation_le_one_iff _).1
      (v_bound V.valuation S h0 (fun m => (V.valuation_le_one_iff _).2 (hV (hR m))) a)
  exact m

variable {l : ℤ}
lemma span (S : Sys (2 * l) ζ u) (H : NullNonzeroInEachClass (2 * l) u) (hl : Odd l) (h2 : v 2 = 1) {t : Γ} (ht : t ≠ 0) (e : ℕ)
    (hc : ∀ c, u (l • c) ≠ 0 → ∃ n : ℤ, v (u (l • c)) ^ e = t ^ n) :
    ∃ D : ℕ, Odd D ∧ ∀ a, Top v (2 * l) u a → u a ≠ 0 ∧ ∃ k : ℤ, v (u a) ^ (D * e) = t ^ k := by
  have h0 : 2 * l ≠ 0 := by obtain ⟨k, hk⟩ := hl; omega
  obtain ⟨ψ, T⟩ := ex_trop v S h0 h2
  have hψ := psi_ne v H T
  obtain ⟨D, hD, hp⟩ := T.span hl hψ ht e fun c => by
    obtain ⟨m, hm⟩ := T.ex (l • c)
    have e1 : l • c + (2 * l) • m = l • (c + (2 : ℤ) • m) := by module
    simp only [e1] at hm
    rw [← hm]
    refine hc _ fun z => hψ (l • c) ?_
    rw [← hm, z, map_zero]
  refine ⟨D, hD, fun a ha => ?_⟩
  have := psi_top v T ha
  refine ⟨fun z => hψ a (by rw [this, z, map_zero]), ?_⟩
  rw [← this]; exact hp a
lemma good_all (S : Sys (2 * l) ζ u) (H : NullNonzeroInEachClass (2 * l) u) (hl : l ≠ 0) (h2 : v 2 = 1) (G : Good v l u) (a : SymplecticIntVec g) :
    v (u a) ≤ 1 ∧ ∃ m, v (u (a + (2 * l) • m)) = 1 := by
  obtain ⟨ψ, T⟩ := ex_trop v S (by omega) h2
  have := T.good hl (psi_ne v H T) (fun c => by
    obtain ⟨m, hm⟩ := T.ex (l • c)
    obtain ⟨m', hm'⟩ := (G c).2
    refine le_antisymm ?_ (hm' ▸ T.le _ m')
    have e1 : l • c + (2 * l) • m = l • (c + (2 : ℤ) • m) := by module
    simp only [e1] at hm
    rw [← hm]; exact (G _).1) a
  exact ⟨this ▸ T.le1 a a 0 (by simp), this ▸ T.ex a⟩

lemma res_zero (x : v.valuationSubring) : IsLocalRing.residue v.valuationSubring x = 0 ↔ v (x : F) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  exact (v.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one).symm

lemma cong_of_valuation_sub_lt_one (L : ℕ) (hL : Odd L) (S : Sys (2 * L) ζ u) (H : NullNonzeroInEachClass (2 * L) u) (h2 : v 2 = 1) (hl : v (L : F) = 1)
    (hP : Prim L ζ) (G : Good v L u) {A B : Mat g ℤ} (hA : Cong 32 A 1) (hB : Cong 32 B 1) {κ : F} (hκ : v κ ≤ 1)
    (e : ∀ a, v (u (A *ᵥ a) - κ * u (B *ᵥ a)) < 1) : Cong L A B := by
  have L0 : (L : ℤ) ≠ 0 := by obtain ⟨k, hk⟩ := hL; omega
  have ga := good_all v S H L0 h2 G
  let ζ' : ℤ → v.valuationSubring := fun n => ⟨ζ n, (v_zeta v S (by omega) n).le⟩
  let u' : SymplecticIntVec g → v.valuationSubring := fun a => ⟨u a, (ga a).1⟩
  have S' : Sys (2 * L) ζ' u' := sys_comap v.valuationSubring.subtype Subtype.val_injective S
  let r := IsLocalRing.residue v.valuationSubring
  refine free0 L hL (sys_map S' r) (fun a => ?_) ?_ (fun n hn => hP n ?_) hA hB (κ := r ⟨κ, hκ⟩) fun a => ?_
  · obtain ⟨m, hm⟩ := (ga a).2
    exact ⟨m, fun z => ((res_zero v _).1 z).ne hm⟩
  · intro z
    have : r 2 = 0 := by rw [map_ofNat]; exact z
    exact ((res_zero v _).1 this).ne h2
  · refine root_one v hl ?_ ((res_zero v (ζ' _ - 1)).1 (by rw [map_sub, map_one]; exact sub_eq_zero.2 hn))
    rw [← zeta_nat_mul S, ← zper S n]; congr 1; ring
  · rw [← sub_eq_zero, ← map_mul, ← map_sub]
    exact (res_zero v _).2 (e a)
lemma cong_neg {N : ℕ} {A B : Mat g ℤ} (H : Cong N A (-B)) : Cong N (-A) B := fun i j => by
  have := (H i j).neg_right
  simp only [Matrix.sub_apply, Matrix.neg_apply] at this ⊢
  convert this using 1; ring
lemma cong_neg' {N : ℕ} {A B : Mat g ℤ} (H : Cong N (-A) B) : Cong N A (-B) := by
  simpa using cong_neg (A := -A) (B := -B) (by simpa using H)
lemma free (L : ℕ) (hL : Odd L) (S : Sys (2 * L) ζ u) (H : NullNonzeroInEachClass (2 * L) u) (h2 : v 2 = 1) (hl : v (L : F) = 1)
    (hP : Prim L ζ) (G : Good v L u) {A B : Mat g ℤ} (hA : Cong 32 A 1 ∨ Cong 32 A (-1))
    (hB : Cong 32 B 1 ∨ Cong 32 B (-1)) {κ : F} (hκ : v κ ≤ 1)
    (e : ∀ a, v (u (A *ᵥ a) - κ * u (B *ᵥ a)) < 1) : Cong L A B ∨ Cong L A (-B) := by
  have n : ∀ (A : Mat g ℤ) a, u (-A *ᵥ a) = u (A *ᵥ a) := fun A a => by rw [neg_mulVec, S.even]
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · exact .inl (cong_of_valuation_sub_lt_one v L hL S H h2 hl hP G hA hB hκ e)
  · exact .inr (cong_of_valuation_sub_lt_one v L hL S H h2 hl hP G hA (cong_neg hB) hκ fun a => by rw [n]; exact e a)
  · exact .inr (cong_neg' (cong_of_valuation_sub_lt_one v L hL S H h2 hl hP G (cong_neg hA) hB hκ fun a => by rw [n]; exact e a))
  · have := cong_neg' (cong_of_valuation_sub_lt_one v L hL S H h2 hl hP G (cong_neg hA) (cong_neg hB) hκ fun a => by rw [n, n]; exact e a)
    exact .inl (by simpa using this)
end val

lemma arch {h : ℤ} {ζ : ℤ → ℂ} {u : SymplecticIntVec g → ℂ} (S : Sys h ζ u) (h0 : h ≠ 0) {B : ℝ}
    (hB : ∀ m, ‖u (h • m)‖ ≤ B) (a : SymplecticIntVec g) : ‖u a‖ ≤ 2 ^ g * B := by
  have nz : ∀ n, ‖ζ n‖ = 1 := fun n =>
    Complex.norm_eq_one_of_pow_eq_one (zpow_one S n) (by have := Int.natAbs_pos.2 h0; positivity)
  obtain ⟨b, hb⟩ := ex_max (fun a => ‖u a‖) (N := 2 * h) (by omega) fun a n => by rw [S.per, norm_mul, nz, one_mul]
  refine (hb a).trans ?_
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  rcases (norm_nonneg (u b)).eq_or_lt with z | z
  · rw [← z]; positivity
  have R := congrArg norm (S.riemannRelation₂.choose_spec b b b (-b) (-b) (by module))
  simp only [add_neg_cancel, zero_add, S.even, norm_mul, norm_pow, Complex.norm_ofNat] at R
  have h1 : 2 ^ g * (‖u b‖ * ‖u b‖ * ‖u b‖ * ‖u b‖) ≤ (2 ^ g * 2 ^ g) * (B * B * B * ‖u b‖) := by
    rw [R]
    refine (norm_sum_le_of_le (n := fun _ => B * B * B * ‖u b‖) _ fun m _ => ?_).trans (le_of_eq ?_)
    · simp only [norm_mul, nz, one_mul]
      have := hB (hf m)
      have := hb (-b + -b + h • hf m)
      gcongr
    · simp [pow_add]
  have p : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ (by norm_num)
  have h2 : ‖u b‖ ^ 3 ≤ 2 ^ g * B ^ 3 := by
    refine le_of_mul_le_mul_right ?_ (mul_pos (zero_lt_one.trans_le p) z)
    calc _ = 2 ^ g * (‖u b‖ * ‖u b‖ * ‖u b‖ * ‖u b‖) := by ring
      _ ≤ _ := h1
      _ = _ := by ring
  refine (pow_le_pow_iff_left₀ z.le (by positivity) (n := 3) (by norm_num)).1 (h2.trans ?_)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ p (by norm_num)) (by positivity)

end SiegelZilberPink.ThetaNullArithmetic
