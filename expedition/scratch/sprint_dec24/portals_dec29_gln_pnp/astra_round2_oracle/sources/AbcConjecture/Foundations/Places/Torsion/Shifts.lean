module

public import AbcConjecture.Foundations.Places.ClosedSubobjects
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLength

@[expose] public section

open scoped ENNReal
noncomputable section
namespace AbcFoundations.PlaceTorsion
open PP PP.Sub
variable (T : Closed) {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev win (φ : ℝ) (ι : Type) [Fintype ι] : T.toPP.Sub ι := T.pw φ (T.o.pow ι)

theorem shift_zero (A : T.L ι) : T.shift 0 ι A = A :=
  (T.shift 0 ι).injective (by rw [← T.shift_add, add_zero])
theorem o_mem_C : T.o.pow ι ∈ T.C ι := T.L_le ι (T.o_mem ι)
theorem window_eq_shift_o (φ : ℝ) : win T φ ι = (T.shift (-φ) ι ⟨_, T.o_mem ι⟩).1 := T.power_eq_shift φ ⟨_, T.o_mem ι⟩
theorem pow_window_eq_window_add (ϑ φ : ℝ) : T.pw ϑ (win T φ ι) = win T (ϑ + φ) ι := by
  rw [window_eq_shift_o, window_eq_shift_o, T.power_eq_shift, ← T.shift_add, neg_add]
theorem window_le_window₂ {φ φ' : ℝ} (h : φ ≤ φ') : win T φ' ι ≤ win T φ ι := by
  have := (T.shift (-φ') ι).monotone (show (⟨_, T.o_mem ι⟩ : T.L ι) ≤ T.shift (φ' - φ) ι ⟨_, T.o_mem ι⟩ from
    (T.shift_o (φ' - φ) ι (sub_nonneg.2 h)).1)
  rw [← T.shift_add, show -φ' + (φ' - φ) = -φ by ring] at this
  rw [window_eq_shift_o, window_eq_shift_o]
  exact this
theorem rel_o_pow_window {φ : ℝ} (h : 0 ≤ φ) : T.rel (T.o.pow ι) (win T φ ι) = ENNReal.ofReal (φ * Fintype.card ι) := by
  have := T.shift_rel φ ι ⟨_, T.o_mem ι⟩ (T.shift (-φ) ι ⟨_, T.o_mem ι⟩)
  rw [← T.shift_add, add_neg_cancel, shift_zero, (T.shift_o φ ι h).2] at this
  rw [window_eq_shift_o, this]

variable {T}
theorem rel_eq_iSup {X Y : T.toPP.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) :
    T.rel X Y = ⨆ φ : ℝ, T.rel (X ⊔ win T φ ι) (Y ⊔ win T φ ι) := by
  refine le_antisymm ?_ (iSup_le fun φ => T.rel_sup_le _ _ _)
  rw [T.rel_window X hX Y hY]
  refine iSup_le fun n => le_iSup_of_le (n : ℝ) (le_of_eq ?_)
  rw [← T.rel_sup_left (X ⊔ _), sup_sup_distrib_right X Y]
theorem le_of_forall_le_sup_window {X Y : T.toPP.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι)
    (h : ∀ φ : ℝ, 0 ≤ φ → X ≤ Y ⊔ win T φ ι) : X ≤ Y := by
  refine T.strict ?_
  rw [T.rel_window X hX Y hY]
  exact le_zero_iff.1 (iSup_le fun n =>
    (T.rel_of_le (sup_le (sup_le (h n n.cast_nonneg) le_sup_left) le_sup_right)).le)
theorem eq_of_forall_sup_window_eq {X Y : T.toPP.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι)
    (h : ∀ φ : ℝ, X ⊔ win T φ ι = Y ⊔ win T φ ι) : X = Y :=
  le_antisymm (le_of_forall_le_sup_window hX hY fun φ _ => h φ ▸ le_sup_left) (le_of_forall_le_sup_window hY hX fun φ _ => h φ ▸ le_sup_left)
theorem pow_sup_window_eq_shift (ϑ φ : ℝ) {X : T.toPP.Sub ι} (hX : X ∈ T.C ι) :
    T.pw ϑ X ⊔ win T φ ι = (T.shift (-ϑ) ι ⟨_, T.window_mem (φ - ϑ) X hX⟩).1 :=
  (T.power_sup_power ϑ φ X hX).trans (T.power_eq_shift ϑ ⟨_, T.window_mem (φ - ϑ) X hX⟩)
theorem rel_piPow_piPow (ϑ : ℝ) {X Y : T.toPP.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) :
    T.rel (T.pw ϑ X) (T.pw ϑ Y) = T.rel X Y := by
  rw [rel_eq_iSup (T.power_mem_aux ϑ X hX) (T.power_mem_aux ϑ Y hY), rel_eq_iSup hX hY,
    ← (Equiv.subRight ϑ).iSup_comp (g := fun φ => T.rel (X ⊔ win T φ ι) (Y ⊔ win T φ ι))]
  refine iSup_congr fun φ => ?_
  rw [pow_sup_window_eq_shift ϑ φ hX, pow_sup_window_eq_shift ϑ φ hY, T.shift_rel]
  rfl
theorem pow_le_pow_iff_of_closed (ϑ : ℝ) {X Y : T.toPP.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) :
    T.pw ϑ X ≤ T.pw ϑ Y ↔ X ≤ Y :=
  ⟨fun h => T.strict (by rw [← rel_piPow_piPow ϑ hX hY, T.rel_of_le h]),
    fun h => T.strict (by rw [rel_piPow_piPow ϑ hX hY, T.rel_of_le h])⟩
theorem piPow_bot (ϑ : ℝ) : T.pw ϑ (⊥ : T.toPP.Sub ι) = ⊥ :=
  eq_of_forall_sup_window_eq (T.power_mem_aux ϑ _ (T.bot_mem' ι)) (T.bot_mem' ι) fun φ => by
    rw [T.power_sup_power ϑ φ _ (T.bot_mem' ι), bot_sup_eq, bot_sup_eq, pow_window_eq_window_add, add_sub_cancel]
theorem piPow_piPow (ϑ ϑ' : ℝ) {X : T.toPP.Sub ι} (hX : X ∈ T.C ι) : T.pw ϑ (T.pw ϑ' X) = T.pw (ϑ + ϑ') X :=
  eq_of_forall_sup_window_eq (T.power_mem_aux _ _ (T.power_mem_aux _ _ hX)) (T.power_mem_aux _ _ hX) fun φ => by
    rw [T.power_sup_power ϑ φ _ (T.power_mem_aux _ _ hX), pow_sup_window_eq_shift ϑ' _ hX, T.power_eq_shift, ← T.shift_add, pow_sup_window_eq_shift _ _ hX]
    simp only [neg_add, sub_sub]
theorem map_window_le_window (t : Matrix κ ι ℤ) (φ : ℝ) : (win T φ ι).map t ≤ win T φ κ := by
  have := T.shift_map (-φ) t ⟨_, T.o_mem ι⟩ ⟨_, T.o_mem κ⟩
  simp only [sup_eq_right.2 (map_pow_le t T.o)] at this
  rw [window_eq_shift_o, window_eq_shift_o]
  exact le_sup_left.trans this.ge
theorem piPow_map (ϑ : ℝ) (t : Matrix κ ι ℤ) {X : T.toPP.Sub ι} (hX : X ∈ T.C ι) :
    T.pw ϑ (X.map t) = (T.pw ϑ X).map t :=
  eq_of_forall_sup_window_eq (T.power_mem_aux _ _ (T.map_mem'' t X hX)) (T.map_mem'' t _ (T.power_mem_aux _ _ hX)) fun φ => by
    have e : ∀ (ψ : ℝ) (Z : T.toPP.Sub ι), (Z ⊔ win T ψ ι).map t ⊔ win T ψ κ = Z.map t ⊔ win T ψ κ := fun ψ Z => by
      rw [Sub.map_sup, sup_assoc, sup_eq_right.2 (map_window_le_window t ψ)]
    have := T.shift_map (-ϑ) t ⟨_, T.window_mem (φ - ϑ) X hX⟩ (T.shift (-(φ - ϑ)) κ ⟨_, T.o_mem κ⟩)
    rw [← pow_sup_window_eq_shift ϑ φ hX, ← T.shift_add, show -ϑ + -(φ - ϑ) = -φ by ring, ← window_eq_shift_o T φ, e] at this
    rw [pow_sup_window_eq_shift ϑ φ (T.map_mem'' t X hX), ← this]
    simp only [← window_eq_shift_o, e]

theorem rel_window_ne_top_of_pure {X : T.toPP.Sub ι} (hX : T.Pure X) {φ : ℝ} (h : 0 ≤ φ) : T.rel X (win T φ ι) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((T.rel_mono_left hX.2.1 _).trans (rel_o_pow_window T h).le)
theorem rel_pow_eq_rel_window_of_pure {X : T.toPP.Sub ι} (hX : T.Pure X) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel X (T.pw φ X) = T.rel X (win T φ ι) := by rw [← hX.2.2 φ h, T.rel_inf]
theorem pow_le_self_of_pure {X : T.toPP.Sub ι} (hX : T.Pure X) {φ : ℝ} (h : 0 ≤ φ) : T.pw φ X ≤ X :=
  hX.2.2 φ h ▸ inf_le_left
theorem linear_of_additive {l : ℝ → ℝ} (hadd : ∀ a b, 0 ≤ a → 0 ≤ b → l (a + b) = l a + l b)
    (hpos : ∀ a, 0 ≤ a → 0 ≤ l a) {a : ℝ} (ha : 0 ≤ a) : l a = a * l 1 := by
  have h0 : l 0 = 0 := by simpa using hadd 0 0 le_rfl le_rfl
  have hn : ∀ (n : ℕ) b, 0 ≤ b → l (n * b) = n * l b := fun n b hb => by
    induction n with
    | zero => simpa using h0
    | succ n ih => rw [Nat.cast_succ, add_one_mul, hadd _ _ (by positivity) hb, ih, add_one_mul]
  have mono : ∀ b c, 0 ≤ b → b ≤ c → l b ≤ l c := fun b c hb hbc => by
    have := hadd b (c - b) hb (sub_nonneg.2 hbc)
    rw [add_sub_cancel] at this
    linarith [hpos (c - b) (sub_nonneg.2 hbc)]
  have key : ∀ n : ℕ, n * |l a - a * l 1| ≤ l 1 := fun n => by
    have hna : 0 ≤ n * a := by positivity
    have h₁ := Nat.floor_le hna
    have h₂ := (Nat.lt_floor_add_one (n * a)).le
    have h₃ := mono _ _ (Nat.cast_nonneg _) h₁
    have h₄ := mono _ _ hna h₂
    have h₅ := hn ⌊n * a⌋₊ 1 zero_le_one
    have h₆ := hadd (⌊n * a⌋₊ : ℝ) 1 (Nat.cast_nonneg _) zero_le_one
    have h₇ := hpos 1 zero_le_one
    rw [mul_one] at h₅
    rw [hn n a ha] at h₃ h₄
    rw [← abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n), ← abs_mul, abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right h₁ h₇, mul_le_mul_of_nonneg_right h₂ h₇]
  by_contra hne
  obtain ⟨n, hlt⟩ := exists_nat_gt (l 1 / |l a - a * l 1|)
  exact (key n).not_gt ((div_lt_iff₀ (abs_pos.2 (sub_ne_zero.2 hne))).1 hlt)
theorem rel_window_of_pure₂ {X : T.toPP.Sub ι} (hX : T.Pure X) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel X (win T φ ι) = ENNReal.ofReal (φ * T.rk X) := by
  have := linear_of_additive (l := fun a => (T.rel X (win T a ι)).toReal) (fun a b ha hb => ?_)
    (fun _ _ => ENNReal.toReal_nonneg) h
  · rw [Closed.rk, ← this, ENNReal.ofReal_toReal (rel_window_ne_top_of_pure hX h)]
  · have hle : T.pw (a + b) X ≤ T.pw a X := by
      rw [← piPow_piPow a b hX.1]
      exact (pow_le_pow_iff_of_closed a (T.power_mem_aux _ _ hX.1) hX.1).2 (pow_le_self_of_pure hX hb)
    rw [← ENNReal.toReal_add (rel_window_ne_top_of_pure hX ha) (rel_window_ne_top_of_pure hX hb), ← rel_pow_eq_rel_window_of_pure hX ha,
      ← rel_pow_eq_rel_window_of_pure hX hb, ← rel_pow_eq_rel_window_of_pure hX (add_nonneg ha hb), T.rel_add hle (pow_le_self_of_pure hX ha),
      ← piPow_piPow a b hX.1, rel_piPow_piPow a hX.1 (T.power_mem_aux _ _ hX.1)]
theorem rel_piPow_of_pure {X : T.toPP.Sub ι} (hX : T.Pure X) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel X (T.pw φ X) = ENNReal.ofReal (φ * T.rk X) := by rw [rel_pow_eq_rel_window_of_pure hX h, rel_window_of_pure₂ hX h]
theorem eq_of_pure {X Y : T.toPP.Sub ι} (hX : T.Pure X) (hY : T.Pure Y) (h : X ≤ Y) (hr : T.rk X = T.rk Y) :
    X = Y := by
  refine le_antisymm h (le_of_forall_le_sup_window hY.1 hX.1 fun φ hφ => T.strict ?_)
  have e := T.rel_add (le_sup_right : win T φ ι ≤ X ⊔ win T φ ι) (sup_le_sup_right h (win T φ ι))
  rw [T.rel_sup_left, T.rel_sup_left, rel_window_of_pure₂ hX hφ, rel_window_of_pure₂ hY hφ, hr] at e
  have e' : T.rel (Y ⊔ win T φ ι) (X ⊔ win T φ ι) = 0 :=
    (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 (by rw [← e, zero_add])
  exact le_zero_iff.1 ((T.rel_mono_left le_sup_left _).trans e'.le)
theorem pure_bot : T.Pure (⊥ : T.toPP.Sub ι) :=
  ⟨T.bot_mem' ι, bot_le, fun ϑ _ => by rw [bot_inf_eq, piPow_bot]⟩
theorem rk_bot : T.rk (⊥ : T.toPP.Sub ι) = 0 := by rw [Closed.rk, T.rel_of_le bot_le, ENNReal.toReal_zero]
theorem pure_o : T.Pure (T.o.pow ι) :=
  ⟨o_mem_C T, le_rfl, fun ϑ h => inf_eq_right.2 <| by
    have := window_le_window₂ T (ι := ι) h
    rwa [window_eq_shift_o T 0, neg_zero, shift_zero] at this⟩
theorem rk_o : T.rk (T.o.pow ι) = Fintype.card ι := by
  rw [Closed.rk, rel_o_pow_window T zero_le_one, one_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg _)]
theorem rel_piPow_map_add (t : Matrix κ ι ℤ) {X : T.toPP.Sub ι} (hX : T.Pure X) (hK : T.Pure (X ⊓ comap t ⊥))
    {ϑ : ℝ} (h : 0 ≤ ϑ) : T.rel (X.map t) (T.pw ϑ (X.map t)) + ENNReal.ofReal (ϑ * T.rk (X ⊓ comap t ⊥)) =
      ENNReal.ofReal (ϑ * T.rk X) := by
  rw [piPow_map ϑ t hX.1, ← rel_piPow_of_pure hX h, T.rel_eq_map_add_ker t (pow_le_self_of_pure hX h),
    ← rel_window_of_pure₂ hK h, ← hX.2.2 ϑ h]
  congr 1
  exact T.rel_congr (by rw [← inf_assoc, inf_right_comm X _ X, inf_idem])

end AbcFoundations.PlaceTorsion
