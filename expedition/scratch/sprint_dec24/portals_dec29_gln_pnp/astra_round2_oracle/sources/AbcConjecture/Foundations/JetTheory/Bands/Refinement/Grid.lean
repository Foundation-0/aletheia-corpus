module

public import AbcConjecture.Foundations.JetTheory.Bands.Refinement.Chart

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Refine
open HCone HarderNarasimhan
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {I : Type} [Fintype I]

def grid (Q θ : ℝ) : Set ℝ := {t | ∃ v : ℤ, Q * t + θ = v}
theorem finite_grid {Q : ℝ} (hQ : 0 < Q) (θ a b : ℝ) : (grid Q θ ∩ Set.Icc a b).Finite := by
  refine ((Set.finite_Icc ⌈Q * a + θ⌉ ⌊Q * b + θ⌋).image fun v : ℤ => (v - θ) / Q).subset ?_
  rintro t ⟨⟨v, hv⟩, h₁, h₂⟩
  refine ⟨v, ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩, ?_⟩
  · rw [← hv]; gcongr
  · rw [← hv]; gcongr
  · simp only [← hv]; field_simp; ring

theorem exists_thin (y : M.F) (G : Finset ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, δ ≤ 1 ∧ ∑ t ∈ G, (val (y.step (t - δ)) - val (y.step t)) ≤ η := by
  have one : ∀ t, Tendsto (fun δ => val (y.step (t - δ)) - val (y.step t)) (𝓝[>] 0) (𝓝 0) := fun t => by
    refine tendsto_order.2 ⟨fun a ha => eventually_mem_nhdsWithin.mono fun δ hδ => ha.trans_le
      (sub_nonneg.2 (ValLat.val_mono (y.anti (sub_le_self t (le_of_lt hδ))))), fun ε hε => ?_⟩
    have glb := RkLat.isGLB_val_iInf (a := fun b : Set.Iio t => y.step b)
      (Antitone.directed_ge fun _ _ h => y.anti h)
    rw [iInf_subtype'', ← y.left] at glb
    obtain ⟨_, ⟨b, rfl⟩, -, hb⟩ := glb.exists_between (lt_add_of_pos_right _ hε)
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 b.2)] with δ hδ
    linarith [ValLat.val_mono (y.anti (show b.1 ≤ t - δ by linarith [hδ.2]))]
  have := (tendsto_finsetSum G fun t _ => one t).eventually_le_const (by simpa using hη)
  obtain ⟨δ, h, h'⟩ := (this.and (Ioc_mem_nhdsGT one_pos)).exists
  exact ⟨δ, h'.1, h'.2, h⟩

theorem Tiles.val_E_biUnion_le (F : Tiles M I) {J : Type} (G : Finset J) (A : J → Set I) :
    val (F.E {k | ∃ t ∈ G, k ∈ A t}) ≤ ∑ t ∈ G, val (F.E (A t)) := by
  classical
  induction G using Finset.induction_on with
  | empty => rw [F.E_eq_bot (by simp), RkLat.val_bot, Finset.sum_empty]
  | insert t G ht ih =>
    rw [Finset.sum_insert ht]
    refine le_trans (le_of_eq ?_) ((F.val_E_union_le _ _).trans (add_le_add le_rfl ih))
    congr 2
    ext k
    simp

def Chart.below {e : HarderNarasimhan.Cells M} {α α' : M.F} {ϱ : ℕ} {Γ : Set ℝ} (C : Chart e α α' ϱ Γ I) (Γ₀ : Set ℝ) (δ : ℝ) :
    Set I := {k | ∃ t ∈ Γ₀, t - δ ≤ C.a k ∧ C.a k < t}
theorem exists_below (α α' : M.F) (ϱ : ℕ) {Γ₀ : Set ℝ} (h₀ : (Γ₀ ∩ Set.Icc (-ϱ : ℝ) (ϱ + 1)).Finite) {η : ℝ}
    (hη : 0 < η) : ∃ δ > 0, ∀ (e : HarderNarasimhan.Cells M) (Γ : Set ℝ) (I : Type) [Fintype I] (C : Chart e α α' ϱ Γ I),
      Γ₀ ⊆ Γ → val (C.E (C.below Γ₀ δ)) ≤ η := by
  obtain ⟨δ, hδ, hδ', h⟩ := exists_thin (α.clip ϱ) h₀.toFinset hη
  refine ⟨δ, hδ, fun e Γ I _ C hΓ => le_trans ?_ h⟩
  refine le_trans (ValLat.val_mono (Tiles.E_mono ?_)) ((C.val_E_biUnion_le h₀.toFinset
    fun t => {k | t - δ ≤ C.a k} ∩ {k | t ≤ C.a k}ᶜ).trans (Finset.sum_le_sum fun t ht => ?_))
  · rintro k ⟨t, ht, h₁, h₂⟩
    have := C.a_mem k
    exact ⟨t, h₀.mem_toFinset.2 ⟨ht, by linarith [this.1], by linarith [this.2]⟩, h₁, h₂.not_ge⟩
  · rw [C.val_E_inter_compl (A := {k | t - δ ≤ C.a k}) (B := {k | t ≤ C.a k}) fun k hk => (sub_le_self t hδ.le).trans hk,
      C.good t (hΓ (h₀.mem_toFinset.1 ht).1)]
    exact sub_le_sub_right (ValLat.val_mono (C.le _)) _

variable {p : ℕ} [Fact p.Prime] {α α' : M.F} (h : Fil.Opp α α')
theorem pow_pos' (p : ℕ) [Fact p.Prime] (j : ℕ) : (0 : ℝ) < p ^ j := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j
theorem cells_step (j : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (ϱ : ℕ) (u : ℤ) :
    (cell₃ p h j θ ϱ).z.step u = (α.clip ϱ).step ((u - θ) / p ^ j) := by
  have hp := pow_pos' p j
  have hp' : (p : ℝ≥0) ^ j ≠ 0 := by exact_mod_cast hp.ne'
  rw [cells_z_eq_intPart, intPart, Fil.round_step, Fil.step_clip_eq_ite, Fil.step_clip_eq_ite, Fil.addConst_step, Fil.smul_step hp']
  simp only [sub_zero, div_one, Int.ceil_intCast, one_mul, zero_add, NNReal.coe_natCast, NNReal.coe_pow,
    div_le_iff₀ hp]
  have key : ∀ v : ℤ, (u - θ ≤ v ↔ (u : ℝ) ≤ v) := fun v =>
    ⟨fun h => Int.cast_le.2 (Int.lt_add_one_iff.1 (by exact_mod_cast (by linarith [hθ.2] : (u : ℝ) < v + 1))),
      fun h => by linarith [hθ.1]⟩
  have e₁ := key (-(ϱ * p ^ j : ℕ))
  have e₂ := key (ϱ * p ^ j : ℕ)
  push_cast at e₁ e₂ ⊢
  simp only [neg_mul, e₁, e₂]

namespace Chart
variable {e : HarderNarasimhan.Cells M} {ϱ : ℕ} {Γ : Set ℝ} (C : Chart e α α' ϱ Γ I)
theorem rep_cells_floor (h₁ : Fil.Keeps e.z e.z' α) (h₂ : Fil.Keeps e.z e.z' α') (j : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hΓ : grid (p ^ j) θ ⊆ Γ) :
    C.Rep (cell₃ p h j θ ϱ) fun k => ⌊p ^ j * C.a k + θ⌋ := by
  have hp := pow_pos' p j
  refine C.rep_of_step (fun u => ?_)
    (C.stable _ (keeps_cells_of_keeps h j θ ϱ e.opp h₁ h₂).2 (keeps_cells_at_level h j θ ϱ).2)
  rw [cells_step h j hθ, ← C.good _ (hΓ ⟨u, by field_simp; ring⟩)]
  simp only [Int.le_floor, div_le_iff₀' hp, sub_le_iff_le_add]
theorem kept {S : M.Sub Unit} (hS : Fil.KeepsSub e.z e.z' S) : C.Kept C.m S := fun n =>
  stable_iff_mem_elements.1 (stable_iff_mapEnd.2 (C.keeps n S hS))
theorem rep_mix {c : HarderNarasimhan.Cells M} {cs : ℤ → HarderNarasimhan.Cells M} (hc : IsMix e c cs) {f : ℤ → I → ℤ}
    (hf : ∀ k, C.Rep (cs (C.m k)) (f (C.m k))) : C.Rep c fun k => f (C.m k) k := fun a =>
  ⟨C.eq_E_of_pieces (C.kept (hc.keeps.1 a)) (A := fun m => {k | a ≤ f m k}) fun k => by
      rw [C.piece_eq, (hc.eq _ a).1, (hf k a).1],
    C.eq_E_of_pieces (C.kept (hc.keeps.2 a)) (A := fun m => {k | a ≤ -f m k}) fun k => by
      rw [C.piece_eq, (hc.eq _ a).2, (hf k a).2]⟩
end Chart

def digit (r : ℕ) (θ b : ℝ) : ℤ := min ⌊r * Int.fract b + θ⌋ (r - 1)
theorem floor_eq_digits (r : ℕ) (θ b : ℝ) : ⌊r * b + θ⌋ = r * ⌊b⌋ + ⌊r * Int.fract b + θ⌋ := by
  rw [← Int.floor_intCast_add]
  congr 1
  push_cast
  rw [← add_assoc, ← mul_add, Int.floor_add_fract]
theorem digit_mem {r : ℕ} (hr : 0 < r) {θ : ℝ} (hθ : 0 ≤ θ) (b : ℝ) : 0 ≤ digit r θ b ∧ digit r θ b < r :=
  ⟨le_min (Int.floor_nonneg.2 (add_nonneg (mul_nonneg r.cast_nonneg (Int.fract_nonneg b)) hθ)) (by omega),
    (min_le_right _ _).trans_lt (by omega)⟩
theorem floor_eq_digit {r : ℕ} {θ b : ℝ} (h : r * Int.fract b + θ < r) : ⌊r * b + θ⌋ = r * ⌊b⌋ + digit r θ b := by
  have : ⌊r * Int.fract b + θ⌋ < r := Int.floor_lt.2 (by exact_mod_cast h)
  rw [floor_eq_digits, digit, min_eq_left (by omega)]
theorem floor_eq_digit_zero {r : ℕ} (hr : 0 < r) (b : ℝ) : ⌊r * b + 0⌋ = r * ⌊b⌋ + digit r 0 b :=
  floor_eq_digit (by rw [add_zero]; exact mul_lt_of_lt_one_right (Nat.cast_pos.2 hr) (Int.fract_lt_one b))
theorem exists_cut_of_digit_lt {r : ℕ} (hr : 0 < r) {θ b b' : ℝ} (h : digit r θ b < digit r θ b') :
    ∃ s, Int.fract b < s ∧ s ≤ Int.fract b' ∧ ∃ v : ℤ, r * s + θ = v := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have h₁ : ⌊r * Int.fract b + θ⌋ < digit r θ b' := by unfold digit at h ⊢; omega
  have h₂ : digit r θ b' ≤ ⌊r * Int.fract b' + θ⌋ := min_le_left _ _
  refine ⟨(digit r θ b' - θ) / r, ?_, ?_, digit r θ b', by field_simp; ring⟩
  · rw [lt_div_iff₀' hr']; linarith [Int.floor_lt.1 h₁]
  · rw [div_le_iff₀' hr']; linarith [Int.le_floor.1 h₂]
theorem sub_le_of_digit_le {r : ℕ} (hr : 0 < r) {θ b b' : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (h : digit r θ b' ≤ digit r θ b) : Int.fract b' - 2 / r ≤ Int.fract b := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have h₁ := Int.le_floor.1 (h.trans (min_le_left _ _))
  have h₂ : r * Int.fract b' - 1 ≤ digit r θ b' := by
    rw [digit, Int.cast_min]
    refine le_min (by linarith [Int.lt_floor_add_one (r * Int.fract b' + θ), hθ.1]) ?_
    push_cast
    nlinarith [Int.fract_lt_one b']
  rw [sub_le_iff_le_add, ← mul_le_mul_iff_right₀ hr', mul_add, mul_div_cancel₀ _ hr'.ne']
  linarith [hθ.2]

namespace Chart
variable {e : HarderNarasimhan.Cells M} {ϱ : ℕ} {Γ Γ₀ : Set ℝ} (C : Chart e α α' ϱ Γ I) {N : ℝ} {δ : ℝ}
theorem mem_below (hN : 1 ≤ N) (hδ : 0 ≤ δ) {k : I} {s : ℝ} (h₁ : Int.fract (N * C.a k) < s)
    (h₂ : s - δ ≤ Int.fract (N * C.a k)) (h₃ : (⌊N * C.a k⌋ + s) / N ∈ Γ₀) : k ∈ C.below Γ₀ δ := by
  have hN' : 0 < N := by linarith
  have := Int.floor_add_fract (N * C.a k)
  refine ⟨_, h₃, ?_, ?_⟩
  · rw [sub_le_iff_le_add, div_le_iff₀' hN']; nlinarith
  · rw [lt_div_iff₀' hN']; linarith
theorem refines (hN : 1 ≤ N) {r r' : ℕ} (hr : 0 < r) (hr' : 0 < r') {θ θ' : ℤ → ℝ}
    (hθ' : ∀ m, θ' m ∈ Set.Ico (0 : ℝ) 1) (hΓ : ∀ k, grid (N * r) (θ (C.m k)) ⊆ Γ₀) (hδ : 2 / (r' : ℝ) ≤ δ) :
    ∀ k ∉ C.below Γ₀ δ, ∀ l, C.m l = C.m k →
      digit r' (θ' (C.m l)) (N * C.a l) ≤ digit r' (θ' (C.m k)) (N * C.a k) →
      digit r (θ (C.m l)) (N * C.a l) ≤ digit r (θ (C.m k)) (N * C.a k) := by
  intro k hk l e h
  rw [e] at h ⊢
  refine not_lt.1 fun lt => hk ?_
  obtain ⟨s, h₁, h₂, v, hv⟩ := exists_cut_of_digit_lt hr lt
  refine C.mem_below hN (le_trans (by positivity) hδ) h₁ (by linarith [sub_le_of_digit_le hr' (hθ' _) h])
    (hΓ k ⟨r * ⌊N * C.a k⌋ + v, ?_⟩)
  have : N ≠ 0 := by positivity
  push_cast
  rw [← hv]; field_simp; ring
theorem floor_eq (hN : 1 ≤ N) {r : ℕ} (hr : 0 < r) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hΓ : grid N 0 ⊆ Γ₀)
    (hδ : 2 / (r : ℝ) ≤ δ) {k : I} (hk : k ∉ C.below Γ₀ δ) :
    ⌊r * (N * C.a k) + θ⌋ = r * ⌊N * C.a k⌋ + digit r θ (N * C.a k) := by
  refine floor_eq_digit (not_le.1 fun h => hk ?_)
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  refine C.mem_below hN (le_trans (by positivity) hδ) (Int.fract_lt_one _) ?_ (hΓ ⟨⌊N * C.a k⌋ + 1, ?_⟩)
  · rw [div_le_iff₀ hr'] at hδ
    nlinarith [hθ.2]
  · have : N ≠ 0 := by positivity
    push_cast; field_simp; ring
theorem abs_floor_le (f : ℕ) (k : I) : |⌊(p : ℝ) ^ f * C.a k⌋| ≤ (ϱ * p ^ f : ℕ) := by
  have hp := pow_pos' p f
  refine abs_le.2 ⟨Int.le_floor.2 ?_, Int.cast_le (R := ℝ).1 ((Int.floor_le _).trans ?_)⟩ <;> push_cast <;>
    nlinarith [(C.a_mem k).1, (C.a_mem k).2]
theorem rep_cells_digit (h₁ : Fil.Keeps e.z e.z' α) (h₂ : Fil.Keeps e.z e.z' α') (f i : ℕ)
    (hΓ : grid (p ^ (f + i)) 0 ⊆ Γ) : C.Rep (cell₃ p h (f + i) 0 ϱ) fun k =>
      (p ^ i : ℕ) * ⌊(p : ℝ) ^ f * C.a k⌋ + digit (p ^ i) 0 (p ^ f * C.a k) := by
  convert C.rep_cells_floor h h₁ h₂ (f + i) ⟨le_rfl, one_pos⟩ hΓ using 2 with k
  rw [← floor_eq_digit_zero (pow_pos (Fact.out : p.Prime).pos i)]
  congr 1
  push_cast; ring
end Chart
theorem exists_mesh (p : ℕ) [Fact p.Prime] {δ : ℝ} (hδ : 0 < δ) : ∃ i₀, ∀ i ≥ i₀, 2 / ((p ^ i : ℕ) : ℝ) ≤ δ := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have := ((tendsto_pow_atTop_atTop_of_one_lt hp).const_div_atTop 2).eventually_le_const hδ
  simpa using this
theorem grid_subset (p f i : ℕ) : grid (p ^ f) 0 ⊆ grid (p ^ (f + i)) 0 := by
  rintro t ⟨v, hv⟩
  refine ⟨p ^ i * v, ?_⟩
  push_cast
  rw [← hv]; ring
end AbcFoundations.JetTheory.Refine
