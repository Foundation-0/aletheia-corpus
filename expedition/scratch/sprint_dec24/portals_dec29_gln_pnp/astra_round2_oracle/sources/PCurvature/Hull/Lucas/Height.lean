import GaussianModel.Arakelov.Places.DiagonalTransport

namespace PCurvatureTheory.Hull.Lucas
open GaussianFoundations Lin.Sub GaussianVarieties.Pascal Arakelov.Places Filter Topology RankTwoForms.Planes
open Maass (Scale AllFields)
open GaussianFoundations.Motives (Qbar)
open RankTwoForms.Integers.Pascal.Intrinsic (stair)

variable {τ : Scale} {L : Lin} [World L] {ι α : Type} [Finite ι] {h h' r ε : ℝ}

theorem lucas_cheap_inf {X Y : L.Sub ι} (x : IsNearBoundedHeight 0 h X) (y : IsNearBoundedHeight 0 h' Y) : IsNearBoundedHeight 0 (h + h') (X ⊓ Y) := by simpa using x.inf y

theorem cheap_finsetSup (s : Finset α) {X : α → L.Sub ι} (x : ∀ a, IsNearBoundedHeight 0 h (X a)) : IsNearBoundedHeight 0 (s.card * h) (s.sup X) := by
  refine s.cons_induction (by simpa using .neutral (Class.bot _)) fun a s _ k => ?_
  simp only [smallHeight_zero_iff, Finset.sup_cons, Finset.card_cons] at x k ⊢
  exact ⟨Bdl.sup (x a).1 k.1, by push_cast; linarith [ht_sup_le (x a).1 k.1, (x a).2, k.2]⟩

theorem cheap_sup {X Y : L.Sub Unit} (i : Indep X Y) (x : IsNearBoundedHeight 0 h X) (y : IsNearBoundedHeight 0 h Y) (a : 1 - rk X ≤ r) (b : 1 - rk Y ≤ r) : IsNearBoundedHeight 0 (2 * r * h) (X ⊔ Y) := by
  rw [smallHeight_zero_iff] at *
  have e := ht_inf_pow x.1 y.1 i
  rw [show Y.pow Unit = Y by ext; simp] at e
  refine ⟨Bdl.sup x.1 y.1, ?_⟩
  have z := (sub_nonneg.2 (rk_le_one X)).trans a
  linarith [ht_sup_add_inf x.1 y.1, mul_le_mul a y.2 (ht_nonneg y.1) z, mul_le_mul b x.2 (ht_nonneg x.1) z]

theorem lucas_lemma2 {X Y : ℕ → L.Sub Unit} (x : Antitone X) (y : Antitone Y) (x0 : X 0 = ⊤) (y0 : Y 0 = ⊤) {k : ℕ}
    (c : ∀ i ≤ k, ∀ j ≤ k, IsNearBoundedHeight 0 h (X i ⊔ Y j)) : IsNearBoundedHeight 0 (k * h) ((Finset.range (k + 1)).sup fun i => X i ⊓ Y (k - i)) := by
  suffices ∀ j ≤ k, IsNearBoundedHeight 0 (j * h) ((Finset.range j).sup (fun i => X i ⊓ Y (k - i)) ⊔ X j) by
    simpa [Finset.range_add_one, y0, sup_comm] using this k le_rfl
  intro j l; induction j with
  | zero => simpa [x0] using .neutral (Class.top _)
  | succ j ih =>
    convert lucas_cheap_inf (ih (by omega)) (c (j + 1) l (k - j) (by omega)) using 1
    · push_cast; ring
    rw [sup_inf_assoc_of_le _ (le_sup_of_le_right (Finset.sup_le fun i m => inf_le_of_right_le (y (by grind)))), inf_comm (X j),
      sup_inf_assoc_of_le _ (x j.le_succ), Finset.range_add_one, Finset.sup_insert]
    ac_rfl

theorem eventually_cheap (W : AllFields τ L) {c : ℕ} (c0 : 0 < c) (pos : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∀ {M : Width τ} [M.Linear] (F G : Frame W M),
    Disjoint F.sites G.sites → IsNearBoundedHeight 0 (ε * M.scale / m) (diagonal (grid (step F.toActs) (m * c)) (grid (step G.toActs) (m * c)) (m * c) c) := by
  let η := ε * c / (2 * (c + 5) ^ 3)
  have η0 : 0 < η := by positivity
  have lim (i : ℕ) : Tendsto (fun m : ℕ => ((i + 1 : ℕ) / (m * c : ℕ) : ℝ)) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨(tendsto_const_div_atTop_nhds_zero_nat _).comp (tendsto_id.atTop_mul_const' c0), (eventually_gt_atTop 0).mono fun m _ => Set.mem_Ioi.2 (by positivity)⟩
  filter_upwards [eventually_gt_atTop 0, (Finset.range (c + 5)).eventually_all.2 fun i _ => (lim i).eventually (eventually_thin W η0)] with m m0 thin M _ F G d
  have s0 := Width.ratio_nonneg _ M.ratio_scale
  have one (F : Frame W M) {i} (l : i ≤ c + 5) : IsNearBoundedHeight 0 (η * M.scale * ((c + 5 : ℕ) / (m * c : ℕ))) (grid (step F.toActs) (m * c) (some 1) i) := by
    obtain _ | i := i
    · exact (IsNearBoundedHeight.neutral (by simp [grid, step_zero])).mono le_rfl (by positivity)
    exact (thin i (by grind) F).mono le_rfl (by gcongr)
  have size (F : Frame W M) {i} (l : i ≤ c + 5) : 1 - rk (grid (step F.toActs) (m * c) (some 1) i) ≤ (c + 5 : ℕ) / (m * c : ℕ) := by
    simp only [grid, rk_step, Option.elim, sub_sub_cancel]; exact max_le (by positivity) (min_le_of_left_le (by gcongr))
  have anti (F : Frame W M) : Antitone (grid (step F.toActs) (m * c) (some 1)) := fun _ _ _ => step_anti F 1 (by gcongr)
  have flat {o : Option Qbar} (z : o.getD 0 = 0) k : Neutral (stair (grid (step F.toActs) (m * c)) (grid (step G.toActs) (m * c)) o o k) :=
    Class.finsetSup _ fun _ _ => Class.inf _ (neutral_step F z _) (neutral_step G z _)
  refine (cheap_finsetSup _ fun w => lucas_cheap_inf (.neutral (Class.inf _ (flat rfl _) (flat rfl _))) (lucas_lemma2 (anti F) (anti G) (by simp [grid, step_zero])
    (by simp [grid, step_zero]) fun i a j b => cheap_sup (On.indep (on_step ..) (on_step ..) d) (one F a) (one G b) (size F a) (size G b))).mono le_rfl ?_
  grw [Finset.card_range, Nat.sub_le]
  apply le_of_eq; push_cast [η]; field

end PCurvatureTheory.Hull.Lucas
