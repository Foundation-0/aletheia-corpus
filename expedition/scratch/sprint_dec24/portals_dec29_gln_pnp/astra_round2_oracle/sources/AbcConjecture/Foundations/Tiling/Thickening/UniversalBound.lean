module

public import AbcConjecture.Foundations.Tiling.Thickening.Support

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace AbcFoundations.Tiling.Thickening
open Flat (V1)
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}
  {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

private def profile (T : (∀ v, X v) → ℚ) (ξ : E → ℝ) (s : ℝ) : ℝ := ⨆ e, if s ≤ ξ e then legLog T (.inr e) else 0

theorem legLog_nonneg (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : 0 ≤ legLog T v := Real.log_natCast_nonneg _

private theorem profile_nonneg (s : ℝ) : 0 ≤ profile T ξ s :=
  Real.iSup_nonneg fun e => by split_ifs; exacts [legLog_nonneg T _, le_rfl]

private theorem profile_anti : Antitone (profile T ξ) := fun s s' h =>
  ciSup_mono (Finite.bddAbove_range _) fun e => by
    split_ifs with h1 h2
    exacts [le_rfl, absurd (h.trans h1) h2, legLog_nonneg T _, le_rfl]

private theorem le_profile {s : ℝ} {e : E} (h : s ≤ ξ e) : legLog T (.inr e) ≤ profile T ξ s :=
  le_trans (ite_eq_left h).ge (le_ciSup (f := fun e => if s ≤ ξ e then legLog T (.inr e) else 0)
    (Finite.bddAbove_range _) e)

private theorem le_integral_profile {m : ℝ} {e : E} (h : m ≤ ξ e) :
    (∫ s in (0 : ℝ)..m, profile T ξ s) + (ξ e - m) * legLog T (.inr e) ≤ ∫ s in (0 : ℝ)..ξ e, profile T ξ s := by
  have h1 := intervalIntegral.integral_mono_on h (intervalIntegrable_const (μ := MeasureTheory.volume))
    (profile_anti (T := T) (ξ := ξ)).intervalIntegrable fun s hs => le_profile hs.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := m) (c := ξ e) profile_anti.intervalIntegrable
    profile_anti.intervalIntegrable]
  linarith

private theorem integral_profile_le (hξ : ∀ e, ξ e ≤ Y) {m : ℝ} (h0 : 0 ≤ m) (hm : m ≤ Y) :
    (∫ s in (0 : ℝ)..m, profile T ξ s) / 2 ≤ latArea T ξ := by
  have h1 : ∫ s in Set.Ioi (0 : ℝ), profile T ξ s = ∫ s in (0 : ℝ)..Y, profile T ξ s := by
    rw [intervalIntegral.integral_of_le (h0.trans hm)]
    refine MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self
      fun s hs => ?_
    have hs' : Y < s := lt_of_not_ge fun h => hs.2 ⟨hs.1, h⟩
    simp [profile, fun e => ((hξ e).trans_lt hs').not_ge]
  have h2 : 0 ≤ ∫ s in m..Y, profile T ξ s := intervalIntegral.integral_nonneg hm fun s _ => profile_nonneg s
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := m) profile_anti.intervalIntegrable
    profile_anti.intervalIntegrable] at h1
  have h3 : latArea T ξ = (∫ s in Set.Ioi (0 : ℝ), profile T ξ s) / 2 := rfl
  linarith

theorem V1_right_triangle {L : ℝ} (hL : 0 ≤ L) (m : ℝ) :
    V1 ![0, !₂[0, L], !₂[m, 0]] = (L + |m| + √(L ^ 2 + m ^ 2)) / 2 := by
  rw [V1_triangle]
  simp [EuclideanSpace.dist_eq, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs, abs_of_nonneg hL, add_comm, add_left_comm,
    add_assoc]

private theorem mem_triangle {L m m' : ℝ} (h0 : 0 ≤ m) (h : m ≤ m') :
    (!₂[m, 0] : E2) ∈ convexHull ℝ (Set.range ![0, !₂[0, L], (!₂[m', 0] : E2)]) := by
  have e : (!₂[m, 0] : E2) = (m / m') • !₂[m', 0] := by
    have : m / m' * m' = m := div_mul_cancel_of_imp fun h' => le_antisymm (h' ▸ h) h0
    ext i
    fin_cases i <;> simp [this]
  rw [e]
  exact (convex_convexHull ℝ _).smul_mem_of_zero_mem (subset_convexHull ℝ _ (Set.mem_range_self (0 : Fin 3)))
    (subset_convexHull ℝ _ (Set.mem_range_self (2 : Fin 3)))
    ⟨div_nonneg h0 (h0.trans h), div_le_one_of_le₀ h (h0.trans h)⟩

private def toldTo (T : (∀ v, X v) → ℚ) (D : Finset E) : Bool ⊕ E → Setoid (Supp T)
  | .inl false => leg T (.inl false)
  | .inl true => ⊥
  | .inr e => if e ∈ D then leg T (.inr e) else ⊤

private theorem toldTo_empty (G : Flat) {L : ℝ} (hL : 0 ≤ L) :
    setoidFamilyValue G (entry T) (chainPlace ξ L) (toldTo T ∅) ≤ legLog T (.inl false) * L := by
  let κ : Bool ⊕ E → Setoid (Supp T) := fun v => if v = .inl true then ⊥ else ⊤
  have h0 := setoidValue_nonpos_of_top_off_single G (entry T) (chainPlace ξ L) (κ := κ) (.inl true) fun p hp => ite_eq_right hp
  have tell := setoidValue_learn_le_add_mul_bits G (entry T) (chainPlace ξ L) (κ := κ) (σ := leg T (.inl false))
    (singleton_nonempty (.inl true)) (by simp [κ]) {.inl false}
  have known := setoidValue_antitone G (entry T) (chainPlace ξ L) (κ := learn κ {.inl false} (leg T (.inl false)))
    (κ' := toldTo T ∅) (by rintro ((_ | _) | e) <;> simp [learn, κ, toldTo])
  have h1 : vol (chainPlace ξ L) ({.inl false} ∪ {.inl true}) ≤ V1 ![0, !₂[0, L], !₂[0, 0]] :=
    vol_le_V1 fun p hp => subset_convexHull ℝ _ <| by
      rcases mem_union.1 hp with hp | hp <;> rw [mem_singleton.1 hp]
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  have h2 : 0 ≤ vol (chainPlace ξ L) {.inl true} := V1_eq_vol _ _ ▸ V1_nonneg _
  rw [V1_right_triangle hL, abs_zero, zero_pow two_ne_zero, add_zero, add_zero, Real.sqrt_sq hL] at h1
  rw [← legLog_eq_bits] at tell
  nlinarith [legLog_nonneg T (.inl false)]

private theorem toldTo_insert (h : ChainTile T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 ≤ L) (D : Finset E) (e : E)
    {u : Bool ⊕ E} {m : ℝ} (hu : chainPlace ξ L u = !₂[m, 0]) (h0 : 0 ≤ m) (hm : m ≤ ξ e)
    (hknow : toldTo T D u ≤ leg T (.inr e)) :
    setoidFamilyValue G (entry T) (chainPlace ξ L) (toldTo T (insert e D)) ≤ setoidFamilyValue G (entry T) (chainPlace ξ L) (toldTo T D) +
      ((ξ e - m) + (√(L ^ 2 + ξ e ^ 2) - √(L ^ 2 + m ^ 2))) / 2 * legLog T (.inr e) := by
  have tell := setoidValue_learn_le_add_mul_bits G (entry T) (chainPlace ξ L) (κ := toldTo T D) (σ := leg T (.inr e))
    (S := {.inl false, .inl true, u}) (insert_nonempty ..) (fun p hp => by
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      exacts [leg_o_le h e, bot_le, hknow]) {.inr e}
  have known := setoidValue_antitone G (entry T) (chainPlace ξ L) (κ := learn (toldTo T D) {.inr e} (leg T (.inr e)))
    (κ' := toldTo T (insert e D)) <| by
      rintro ((_ | _) | e')
      · simp [learn, toldTo]
      · simp [learn, toldTo]
      · by_cases he : e' = e <;> simp [learn, toldTo, he]
  have h1 : vol (chainPlace ξ L) ({.inr e} ∪ {.inl false, .inl true, u}) ≤ V1 ![0, !₂[0, L], !₂[ξ e, 0]] :=
    vol_le_V1 fun p hp => by
      simp only [mem_union, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      exacts [subset_convexHull ℝ _ ⟨2, rfl⟩, subset_convexHull ℝ _ ⟨0, rfl⟩, subset_convexHull ℝ _ ⟨1, rfl⟩,
        hu ▸ mem_triangle h0 hm]
  have h2 : V1 ![0, !₂[0, L], !₂[m, 0]] ≤ vol (chainPlace ξ L) {.inl false, .inl true, u} :=
    V1_le_vol fun i => by
      fin_cases i
      exacts [⟨.inl false, by simp, rfl⟩, ⟨.inl true, by simp, rfl⟩, ⟨u, by simp, hu⟩]
  rw [V1_right_triangle hL, abs_of_nonneg (h0.trans hm)] at h1
  rw [V1_right_triangle hL, abs_of_nonneg h0] at h2
  rw [← legLog_eq_bits] at tell
  nlinarith [legLog_nonneg T (.inr e)]

theorem legLog_lateral_le (h : ChainTile T ξ Y Γ ρ) (e : E) : legLog T (.inr e) ≤ legLog T (.inl false) := by
  rw [legLog_eq_bits, legLog_eq_bits]
  exact bits_anti (leg_o_le h e)

private theorem toldTo_le (h : ChainTile T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 ≤ L) (D : Finset E) :
    ∃ (u : Bool ⊕ E) (m : ℝ), chainPlace ξ L u = !₂[m, 0] ∧ 0 ≤ m ∧ m ≤ Y ∧
      (∀ e, (∀ e' ∈ D, ξ e' ≤ ξ e) → m ≤ ξ e ∧ toldTo T D u ≤ leg T (.inr e)) ∧
      setoidFamilyValue G (entry T) (chainPlace ξ L) (toldTo T D) ≤
        legLog T (.inl false) * (L + √(L ^ 2 + m ^ 2)) / 2 + (∫ s in (0 : ℝ)..m, profile T ξ s) / 2 := by
  induction D using Finset.induction_on_max_value ξ with
  | empty =>
    refine ⟨.inl false, 0, by ext i; fin_cases i <;> rfl, le_rfl, h.Y_nonneg,
      fun e _ => ⟨(h.range e).1, leg_o_le h e⟩, ?_⟩
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hL, intervalIntegral.integral_same]
    linarith [toldTo_empty (T := T) (ξ := ξ) G hL]
  | insert e D _ hmax ih =>
    obtain ⟨u, m, hu, h0, -, hnext, ih⟩ := ih
    obtain ⟨hm, hknow⟩ := hnext e hmax
    refine ⟨.inr e, ξ e, rfl, (h.range e).1, (h.range e).2, fun e' he' => ?_, ?_⟩
    · have hee' := he' e (mem_insert_self ..)
      exact ⟨hee', by simpa [toldTo] using leg_chain h hee'⟩
    · have hs : √(L ^ 2 + m ^ 2) ≤ √(L ^ 2 + ξ e ^ 2) := by gcongr
      nlinarith [toldTo_insert h G hL D e hu h0 hm hknow, le_integral_profile (T := T) hm,
        mul_le_mul_of_nonneg_left (legLog_lateral_le h e) (sub_nonneg.2 hs)]

theorem val_le_in (h : ChainTile T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 < L) :
    G.val (at' T (chainPlace ξ L)) ≤
      L * legLog T (.inl false) + latArea T ξ + legLog T (.inl false) * Y ^ 2 / (4 * L) := by
  obtain ⟨u, m, -, h0, hY, -, hle⟩ := toldTo_le h G hL.le univ
  have known := setoidValue_antitone G (entry T) (chainPlace ξ L) (κ := toldTo T univ) (κ' := leg T)
    (by rintro ((_ | _) | e) <;> simp [toldTo])
  have hs : √(L ^ 2 + m ^ 2) ≤ L + Y ^ 2 / (2 * L) := (sqrt_expand hL).2.trans (by gcongr)
  have hmul := mul_le_mul_of_nonneg_left hs (legLog_nonneg T (.inl false))
  have e : legLog T (.inl false) * Y ^ 2 / (4 * L) = legLog T (.inl false) * (Y ^ 2 / (2 * L)) / 2 := by ring
  rw [val_eq_setoidValue_entry_leg, e]
  linarith [integral_profile_le (T := T) (fun e => (h.range e).2) h0 hY]

end AbcFoundations.Tiling.Thickening
