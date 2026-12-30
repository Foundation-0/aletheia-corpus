module

public import AbcConjecture.Foundations.Places.Volume

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard

structure RScale where
  𝒰 : Ultrafilter ℕ
  le : (𝒰 : Filter ℕ) ≤ atTop
  u : ℕ → ℝ
  tend : Tendsto u 𝒰 atTop

def Npow (u ϑ : ℝ) : ℚ := if 0 ≤ ϑ then ⌈Real.exp (ϑ * u)⌉ else (⌈Real.exp (-ϑ * u)⌉ : ℚ)⁻¹

namespace RealTags

theorem ceil_exp_pos (x : ℝ) : (0 : ℚ) < ⌈Real.exp x⌉ := by exact_mod_cast Int.ceil_pos.2 (Real.exp_pos x)

theorem npow_pos (u ϑ : ℝ) : 0 < Npow u ϑ := by
  unfold Npow
  split_ifs
  exacts [ceil_exp_pos _, inv_pos.2 (ceil_exp_pos _)]

theorem abs_log_ceil_exp {x : ℝ} (hx : 0 ≤ x) : |Real.log (⌈Real.exp x⌉ : ℤ) - x| ≤ Real.log 2 := by
  have h₁ : Real.exp x ≤ (⌈Real.exp x⌉ : ℤ) := Int.le_ceil _
  have h₂ : ((⌈Real.exp x⌉ : ℤ) : ℝ) ≤ 2 * Real.exp x := by
    linarith [Int.ceil_lt_add_one (Real.exp x), Real.one_le_exp hx]
  have h₃ := Real.log_le_log (Real.exp_pos x) h₁
  have h₄ := Real.log_le_log ((Real.exp_pos x).trans_le h₁) h₂
  rw [Real.log_mul two_ne_zero (Real.exp_pos x).ne'] at h₄
  rw [Real.log_exp] at h₃ h₄
  rw [abs_of_nonneg (sub_nonneg.2 h₃)]
  linarith

theorem abs_log_npow {u : ℝ} (hu : 0 ≤ u) (ϑ : ℝ) : |Real.log (Npow u ϑ) - ϑ * u| ≤ Real.log 2 := by
  unfold Npow
  split_ifs with h
  · simpa using abs_log_ceil_exp (mul_nonneg h hu)
  · have := abs_log_ceil_exp (mul_nonneg (neg_nonneg.2 (not_le.1 h).le) hu)
    rw [Rat.cast_inv, Real.log_inv, Rat.cast_intCast, ← abs_neg]
    convert this using 2
    ring

variable {σ : RScale}

theorem ev_pos (σ : RScale) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 0 < σ.u J := σ.tend.eventually_gt_atTop 0

theorem ev_const_le (σ : RScale) (C : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), C ≤ ε * σ.u J :=
  (σ.tend.const_mul_atTop hε).eventually_ge_atTop C

def LeUpToLittleO (σ : RScale) (f g : ℕ → ℝ) : Prop := ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J ≤ g J + ε * σ.u J

section OLe
variable {f g h : ℕ → ℝ} {a b : ℝ}

theorem LeUpToLittleO.of_mul {K : ℝ} (hK : 0 < K) (H : ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J ≤ g J + K * (ε * σ.u J)) :
    LeUpToLittleO σ f g := fun ε hε => (H (ε / K) (div_pos hε hK)).mono fun J hJ => by
  rwa [← mul_assoc, mul_div_cancel₀ _ hK.ne'] at hJ

theorem LeUpToLittleO.trans (h₁ : LeUpToLittleO σ f g) (h₂ : LeUpToLittleO σ g h) : LeUpToLittleO σ f h :=
  .of_mul two_pos fun ε hε => by
    filter_upwards [h₁ ε hε, h₂ ε hε] with J h₁ h₂
    linarith

theorem LeUpToLittleO.div_le (H : LeUpToLittleO σ f g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J / σ.u J ≤ g J / σ.u J + ε := by
  filter_upwards [H ε hε, ev_pos σ] with J hJ pos
  rwa [div_add' _ _ _ pos.ne', div_le_div_iff_of_pos_right pos]

theorem LeUpToLittleO.le_of_tendsto (H : LeUpToLittleO σ f g) (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a))
    (hg : Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 b)) : a ≤ b :=
  le_of_forall_pos_le_add fun ε hε => le_of_tendsto_of_tendsto hf (hg.add_const ε) (H.div_le hε)

theorem tendsto_ultralimit_of_between (h₁ : LeUpToLittleO σ f g) (h₂ : LeUpToLittleO σ g h) (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a))
    (hh : Tendsto (fun J => h J / σ.u J) σ.𝒰 (𝓝 b)) :
    Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 (ulim σ.𝒰 fun J => g J / σ.u J)) := by
  refine tendsto_ultralimit_of_bounded σ.𝒰 (C := |a| + |b| + 2) ?_
  filter_upwards [h₁.div_le one_pos, h₂.div_le one_pos, hf.eventually (lt_mem_nhds (sub_one_lt a)),
    hh.eventually (gt_mem_nhds (lt_add_one b))] with J h₁ h₂ h₃ h₄
  refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]

theorem tendsto_of_leUpToLittleO_antisymm (h₁ : LeUpToLittleO σ f g) (h₂ : LeUpToLittleO σ g f) (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a)) :
    Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 a) := by
  have hg := tendsto_ultralimit_of_between h₁ h₂ hf hf
  rwa [le_antisymm (h₁.le_of_tendsto hf hg) (h₂.le_of_tendsto hg hf)]

theorem tendsto_mul_div (σ : RScale) (a : ℝ) : Tendsto (fun J => a * σ.u J / σ.u J) σ.𝒰 (𝓝 a) :=
  tendsto_const_nhds.congr' ((ev_pos σ).mono fun _ hJ => (mul_div_cancel_right₀ _ hJ.ne').symm)

theorem tendsto_log_npow (σ : RScale) (ϑ : ℝ) :
    Tendsto (fun J => Real.log (Npow (σ.u J) ϑ) / σ.u J) σ.𝒰 (𝓝 ϑ) := by
  refine tendsto_of_leUpToLittleO_antisymm (fun ε hε => ?_) (fun ε hε => ?_) (tendsto_mul_div σ ϑ) <;>
  filter_upwards [ev_pos σ, ev_const_le σ (Real.log 2) hε] with J pos hJ <;>
  linarith [abs_le.1 (abs_log_npow pos.le ϑ)]
end OLe

def IsCubeRootBounded (σ : RScale) (m : ℕ → ℕ) : Prop := ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J

section Slim
variable {m m' : ℕ → ℕ}

theorem isCubeRootBounded_const (σ : RScale) (k : ℕ) : IsCubeRootBounded σ fun _ => k :=
  ⟨1, ev_const_le σ _ one_pos⟩

theorem IsCubeRootBounded.add (h : IsCubeRootBounded σ m) (h' : IsCubeRootBounded σ m') : IsCubeRootBounded σ fun J => m J + m' J := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  refine ⟨4 * (c + c'), ?_⟩
  filter_upwards [h, h'] with J h h'
  have : ((m J : ℝ) + m' J) ^ 3 ≤ 4 * ((m J : ℝ) ^ 3 + (m' J : ℝ) ^ 3) := by
    nlinarith [mul_nonneg (add_nonneg (Nat.cast_nonneg (α := ℝ) (m J)) (Nat.cast_nonneg (m' J)))
      (sq_nonneg ((m J : ℝ) - m' J))]
  push_cast
  linarith

theorem IsCubeRootBounded.sum {κ : Type} (s : Finset κ) {m : κ → ℕ → ℕ} (h : ∀ i, IsCubeRootBounded σ (m i)) :
    IsCubeRootBounded σ fun J => ∑ i ∈ s, m i J := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isCubeRootBounded_const σ 0
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem exists_mul_margin_le {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, ∀ m : ℕ, m * mg m ≤ δ * (m : ℝ) ^ 3 + C := by
  have lim : Tendsto (fun m : ℕ => Real.log (2 * m) / m) atTop (𝓝 0) := by
    have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)).const_mul 2
    rw [mul_zero] at h
    refine h.congr fun m => ?_
    simp only [Function.comp, id]
    rw [mul_div_assoc', mul_div_mul_left _ _ two_ne_zero]
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((lim.eventually (gt_mem_nhds hδ)).and (eventually_gt_atTop 0))
  refine ⟨k * mg k, fun m => ?_⟩
  rcases le_total k m with h | h
  · have pos : (0 : ℝ) < m := by exact_mod_cast (hk m h).2
    have := mul_le_mul_of_nonneg_left ((div_lt_iff₀ pos).1 (hk m h).1).le (mul_pos pos pos).le
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (margin_nonneg₂ k)
    rw [mg]
    nlinarith
  · have : (m : ℝ) * mg m ≤ k * mg k :=
      mul_le_mul (by exact_mod_cast h) (margin_mono₂ h) (margin_nonneg₂ m) (Nat.cast_nonneg k)
    have : 0 ≤ δ * (m : ℝ) ^ 3 := by positivity
    linarith

theorem IsCubeRootBounded.mul_margin_leUpToLittleO_zero (h : IsCubeRootBounded σ m) : LeUpToLittleO σ (fun J => m J * mg (m J)) fun _ => 0 := by
  obtain ⟨c, h⟩ := h
  refine .of_mul (K := |c| + 1) (by positivity) fun ε hε => ?_
  obtain ⟨C, hC⟩ := exists_mul_margin_le hε
  filter_upwards [h, ev_pos σ, ev_const_le σ C hε] with J hJ pos hCJ
  have := mul_le_mul_of_nonneg_left (hJ.trans (mul_le_mul_of_nonneg_right (le_abs_self c) pos.le)) hε.le
  linarith [hC (m J)]

theorem IsCubeRootBounded.eventually_margin_le (h : IsCubeRootBounded σ m) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), mg (m J) ≤ ε * σ.u J := by
  filter_upwards [h.mul_margin_leUpToLittleO_zero ε hε] with J hJ
  refine le_trans ?_ (hJ.trans_eq (zero_add _))
  rcases (m J).eq_zero_or_pos with e | pos
  · simp [e, mg]
  · exact le_mul_of_one_le_left (margin_nonneg₂ _) (by exact_mod_cast pos)

theorem IsCubeRootBounded.le_exp (h : IsCubeRootBounded σ m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ≤ Real.exp (ε * σ.u J) := by
  filter_upwards [h.eventually_margin_le hε, ev_pos σ] with J hJ pos
  rcases (m J).eq_zero_or_pos with e | hm
  · rw [e, Nat.cast_zero]
    positivity
  · have hm : (1 : ℝ) ≤ m J := by exact_mod_cast hm
    rw [← Real.log_le_iff_le_exp (by linarith)]
    refine le_trans ((Real.log_le_log (y := 2 * m J) (by linarith) (by linarith)).trans ?_) hJ
    exact le_mul_of_one_le_left (Real.log_nonneg (by linarith)) hm
end Slim

def HasScalarGrowth (σ : RScale) (a : ℝ) (c : ℕ → ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), |(c J : ℝ)| ≤ Real.exp ((a + ε) * σ.u J)
def Grow (σ : RScale) (a : ℝ) {ι κ : ℕ → Type} (g : ∀ J, Matrix (κ J) (ι J) ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), NormLe (g J) (Real.exp ((a + ε) * σ.u J))

section Grow
variable {ι ι' κ κ' μ : ℕ → Type} {a b : ℝ} {c c' : ℕ → ℚ} {g g' : ∀ J, Matrix (κ J) (ι J) ℚ}

theorem ev_const_le_exp (σ : RScale) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), C ≤ Real.exp (ε * σ.u J) :=
  (ev_const_le σ C hε).mono fun J hJ => by linarith [Real.add_one_le_exp (ε * σ.u J)]

theorem exp_half_mul (a b ε u : ℝ) :
    Real.exp ((a + ε / 2) * u) * Real.exp ((b + ε / 2) * u) = Real.exp ((a + b + ε) * u) := by
  rw [← Real.exp_add]
  ring_nf

theorem hasScalarGrowth_const (σ : RScale) (x : ℚ) : HasScalarGrowth σ 0 fun _ => x := fun ε hε => by
  simpa using ev_const_le_exp σ _ hε

theorem HasScalarGrowth.mul (h : HasScalarGrowth σ a c) (h' : HasScalarGrowth σ b c') : HasScalarGrowth σ (a + b) fun J => c J * c' J := fun ε hε => by
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε)] with J h h'
  rw [Rat.cast_mul, abs_mul, ← exp_half_mul]
  gcongr

theorem hasScalarGrowth_of_log_le (pos : ∀ J, 0 < c J) (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), Real.log (c J) ≤ a * σ.u J + Real.log 2) :
    HasScalarGrowth σ a c := fun ε hε => by
  filter_upwards [h, ev_const_le σ (Real.log 2) hε] with J h hJ
  have : (0 : ℝ) < c J := by exact_mod_cast pos J
  rw [abs_of_pos this, ← Real.log_le_iff_le_exp this]
  linarith

theorem hasScalarGrowth_npow (σ : RScale) (ϑ : ℝ) : HasScalarGrowth σ ϑ fun J => Npow (σ.u J) ϑ :=
  hasScalarGrowth_of_log_le (fun _ => npow_pos _ _) <| (ev_pos σ).mono fun J hJ => by
    linarith [(abs_le.1 (abs_log_npow hJ.le ϑ)).2]

theorem hasScalarGrowth_npow_inv (σ : RScale) (ϑ : ℝ) : HasScalarGrowth σ (-ϑ) fun J => (Npow (σ.u J) ϑ)⁻¹ :=
  hasScalarGrowth_of_log_le (fun _ => inv_pos.2 (npow_pos _ _)) <| (ev_pos σ).mono fun J hJ => by
    rw [Rat.cast_inv, Real.log_inv]
    linarith [(abs_le.1 (abs_log_npow hJ.le ϑ)).1]

theorem Grow.mono (h : Grow σ a g) (le : a ≤ b) : Grow σ b g := fun ε hε => by
  filter_upwards [h ε hε, ev_pos σ] with J h pos k i
  exact (h k i).trans (by gcongr)

theorem grow_of_norm (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), NormLe (g J) (Real.exp (a * σ.u J))) : Grow σ a g :=
  fun ε hε => by
    filter_upwards [h, ev_pos σ] with J h pos k i
    exact (h k i).trans (by gcongr; linarith)

theorem grow_of_bdd {C : ℝ} (h : ∀ J k i, |(g J k i : ℝ)| ≤ C) : Grow σ 0 g := fun ε hε => by
  filter_upwards [ev_const_le_exp σ C hε] with J hJ k i
  rw [zero_add]
  exact (h J k i).trans hJ

theorem grow_zero : Grow σ a fun J => (0 : Matrix (κ J) (ι J) ℚ) :=
  fun _ _ => .of_forall fun _ _ _ => by simp [Real.exp_nonneg]

theorem grow_zero_selection (f : ∀ J, κ J → ι J) : Grow σ 0 fun J => sel ℚ (f J) :=
  grow_of_bdd (C := 1) fun J k i => by unfold sel; split_ifs <;> simp

theorem grow_const {ρ ρ' : Type} [Finite ρ] [Finite ρ'] (p : Matrix ρ' ρ ℚ) : Grow σ 0 fun _ => p := by
  obtain ⟨C, hC⟩ := Finite.bddAbove_range fun q : ρ' × ρ => |(p q.1 q.2 : ℝ)|
  exact grow_of_bdd fun _ k i => hC ⟨(k, i), rfl⟩

theorem Grow.transpose (h : Grow σ a g) : Grow σ a fun J => (g J).transpose :=
  fun ε hε => (h ε hε).mono fun _ hJ k i => hJ i k

theorem Grow.smul (hc : HasScalarGrowth σ a c) (h : Grow σ b g) : Grow σ (a + b) fun J => c J • g J := fun ε hε => by
  filter_upwards [hc _ (half_pos hε), h _ (half_pos hε)] with J hc h k i
  rw [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, abs_mul, ← exp_half_mul]
  exact mul_le_mul hc (h k i) (abs_nonneg _) (Real.exp_nonneg _)

theorem Grow.add (h : Grow σ a g) (h' : Grow σ a g') : Grow σ a fun J => g J + g' J := fun ε hε => by
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε), ev_const_le_exp σ 2 (half_pos hε)] with J h h' two k i
  have e := exp_half_mul a 0 ε (σ.u J)
  rw [add_zero, zero_add] at e
  rw [Matrix.add_apply, Rat.cast_add, ← e]
  have := mul_le_mul_of_nonneg_left two (Real.exp_nonneg ((a + ε / 2) * σ.u J))
  linarith [abs_add_le (g J k i : ℝ) (g' J k i), h k i, h' k i]

theorem Grow.mul [∀ J, Fintype (κ J)] (slim : IsCubeRootBounded σ fun J => Fintype.card (κ J)) {s : ∀ J, Matrix (μ J) (κ J) ℚ}
    (hs : Grow σ a s) (h : Grow σ b g) : Grow σ (a + b) fun J => s J * g J := fun ε hε => by
  have hε' := half_pos (half_pos hε)
  filter_upwards [hs _ hε', h _ hε', slim.le_exp (half_pos hε)] with J hs h hm k i
  have e := exp_half_mul (a + b) 0 ε (σ.u J)
  rw [add_zero, zero_add] at e
  rw [Matrix.mul_apply, Rat.cast_sum, ← e, mul_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (Real.exp ((a + b + ε / 2) * σ.u J)) fun j _ => ?_).trans ?_
  · rw [Rat.cast_mul, abs_mul, ← exp_half_mul]
    exact mul_le_mul (hs k j) (h j i) (abs_nonneg _) (Real.exp_nonneg _)
  · rw [nsmul_eq_mul, Finset.card_univ]
    gcongr

theorem Grow.fromCols {g' : ∀ J, Matrix (κ J) (ι' J) ℚ} (h : Grow σ a g) (h' : Grow σ a g') :
    Grow σ a fun J => Matrix.fromCols (g J) (g' J) := fun ε hε => by
  filter_upwards [h ε hε, h' ε hε] with J h h' k i
  cases i
  exacts [h _ _, h' _ _]

theorem Grow.sigma {I : Type} [Finite I] {ι : I → ℕ → Type} {g : ∀ i J, Matrix (κ J) (ι i J) ℚ}
    (h : ∀ i, Grow σ a (g i)) : Grow σ a fun J => Matrix.of fun k (p : Σ i, ι i J) => g p.1 J k p.2 :=
  fun ε hε => (eventually_all.2 fun i => h i ε hε).mono fun _ hJ k p => hJ p.1 k p.2
end Grow

end RealTags
end AbcFoundations
