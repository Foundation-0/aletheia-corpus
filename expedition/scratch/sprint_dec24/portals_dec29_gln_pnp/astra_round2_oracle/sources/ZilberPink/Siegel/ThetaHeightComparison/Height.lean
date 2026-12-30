import ZilberPink.Siegel.ThetaHeightComparison.GoodLevel
import ZilberPink.Siegel.HeightBound.Defs
import AbelianVarieties.ThetaHeight.ThetaConstants

set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.Bridge
open AbcNumberFields.ThetaHeights Matrix Complex

variable {g M : ℕ}

theorem cls_iff (hM : 0 < M) (a : ℤ) (c : ℕ) :
    (2 * M : ℤ) ∣ 4 * (c : ℤ) - M * a ↔ M ∣ 4 * c ∧ ((4 * c / M % 2 : ℕ) : ℤ) = a % 2 := by
  have hz : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have key : ∀ t : ℕ, 4 * c = M * t → ((2 * M : ℤ) ∣ 4 * (c : ℤ) - M * a ↔ ((4 * c / M % 2 : ℕ) : ℤ) = a % 2) := by
    intro t ht
    have h1 : 4 * (c : ℤ) - M * a = M * (t - a) := by
      have : (4 * c : ℤ) = M * t := by exact_mod_cast ht
      rw [this]; ring
    rw [h1, ht, Nat.mul_div_cancel_left _ hM, mul_comm (2 : ℤ), mul_dvd_mul_iff_left hz]
    omega
  constructor
  · intro h
    have hd : M ∣ 4 * c := by
      obtain ⟨r, hr⟩ := h
      exact Int.natCast_dvd_natCast.1 ⟨a + 2 * r, by push_cast; linear_combination hr⟩
    obtain ⟨t, ht⟩ := hd
    exact ⟨⟨t, ht⟩, (key t ht).1 h⟩
  · rintro ⟨⟨t, ht⟩, h⟩
    exact (key t ht).2 h

theorem isQT_iff_quarterTransversal (hM : 0 < M) (T : Finset (LevelCharacteristic g M)) : IsQuarterTransversal₂ T ↔ SiegelHeightBound.Qtr T := by
  classical
  constructor
  · intro h
    refine ⟨card_eq_four_pow_of_isQT h, fun a => ?_⟩
    obtain ⟨c, hc, e⟩ := h.2.2.2 (show (fun i => (a i % 2).toNat) ∈ {e : SymplecticIndex g → ℕ | ∀ i, e i < 2} from
      fun i => by show (a i % 2).toNat < 2; omega)
    refine ⟨c, hc, fun i => (cls_iff hM _ _).2 ⟨h.1 c hc i, ?_⟩⟩
    have : 4 * (c i : ℕ) / M % 2 = (a i % 2).toNat := congrFun e i
    rw [this]; omega
  · rintro ⟨hc, h⟩
    choose s hs hcl using fun e : SymplecticIndex g → Fin 2 => h fun i => ((e i : ℕ) : ℤ)
    have h1 : ∀ e i, M ∣ 4 * (s e i : ℕ) := fun e i => ((cls_iff hM _ _).1 (hcl e i)).1
    have h2 : ∀ e i, 4 * (s e i : ℕ) / M % 2 = e i := fun e i => by
      have : ((4 * (s e i : ℕ) / M % 2 : ℕ) : ℤ) = ((e i : ℕ) : ℤ) % 2 := ((cls_iff hM _ _).1 (hcl e i)).2
      have := (e i).2
      omega
    have hinj : Function.Injective s := fun e e' he => funext fun i => Fin.ext (by rw [← h2, ← h2, he])
    have himg : Finset.univ.image s = T := by
      refine Finset.eq_of_subset_of_card_le (fun c hc' => ?_) ?_
      · obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hc'
        exact hs e
      · rw [Finset.card_image_of_injective _ hinj, hc]
        simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_sum]
        rw [pow_add, ← mul_pow]; rfl
    have hsurj : ∀ c ∈ T, ∃ e, s e = c := fun c hc' => by
      rw [← himg] at hc'
      obtain ⟨e, -, he⟩ := Finset.mem_image.1 hc'
      exact ⟨e, he⟩
    refine ⟨fun c hc' => ?_, fun c _ i => Nat.mod_lt _ two_pos, fun c hc' d hd hcd => ?_, fun e he => ?_⟩
    · obtain ⟨e, rfl⟩ := hsurj c hc'
      exact h1 e
    · obtain ⟨e, rfl⟩ := hsurj c hc'
      obtain ⟨e', rfl⟩ := hsurj d hd
      rw [show e = e' from funext fun i => Fin.ext (by rw [← h2, ← h2]; exact congrFun hcd i)]
    · exact ⟨s fun i => ⟨e i, he i⟩, hs _, funext fun i => h2 _ i⟩

theorem quarter_transversal_level (hA : A1) : SiegelHeightBound.ExistsLevelQuarterTransversals := fun g =>
  let ⟨M₀, h0, h⟩ := quarter_transversal_good_level hA g
  ⟨M₀, h0, fun M hM d => ⟨_, h M hM d, fun T => mem_quarterTransversals.trans (isQT_iff_quarterTransversal hM T)⟩⟩

theorem nulls_eq [NeZero M] {τ : Pt g} (hτ : τ.IsSymm) (i : LevelCharacteristic g M) :
    ∃ n : ℕ, thetaNull₂ M τ i = ex (1 / (8 * M ^ 2)) ^ n * ThetaBound.nulls M τ (ch i) := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  refine ⟨4 * (∑ j, (i (.inr j) : ℕ) * (i (.inl j) : ℕ) + ∑ j, ((ch i).1 j : ℕ) * ((ch i).2 j : ℕ)), ?_⟩
  rw [nul_eq_om_mul_thetaConstant, thetaConstant, TorusJoin.thetaFunction_eq_theta hτ, ThetaBound.nulls, AnalyticThetaSeries.K.ThetaSeriesValue, TorusJoin.per_pt,
    TorusJoin.cx_fst_characteristicPoint, zero_add, zero_add, ← mul_assoc, ← mul_assoc, om, ex, ex, AnalyticThetaSeries.K.ex, AnalyticThetaSeries.K.ex,
    ← exp_nat_mul, ← exp_add, ← exp_add, dotProduct_add]
  have e : TorusJoin.characteristicFirst M (ch i) ⬝ᵥ TorusJoin.characteristicSecond M (ch i) =
      ((∑ j, ((ch i).1 j : ℕ) * ((ch i).2 j : ℕ) : ℕ) : ℂ) / M ^ 2 := by
    push_cast
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by
      simp only [TorusJoin.characteristicFirst, TorusJoin.characteristicSecond]; field_simp
  rw [e]
  generalize (∑ j, (i (.inr j) : ℕ) * (i (.inl j) : ℕ) : ℕ) = S
  generalize (∑ j, ((ch i).1 j : ℕ) * ((ch i).2 j : ℕ) : ℕ) = R
  congr 2
  push_cast; field_simp; ring

theorem sz_holds : SiegelHeightBound.ThetaHeightInequality := by
  intro g
  obtain ⟨M₀, B, h0, -, h⟩ := ThetaHeightTheory.thetaPoly g
  refine ⟨M₀, Nat.pos_of_ne_zero h0, fun M hM hd => ?_⟩
  haveI : NeZero M := ⟨hM.ne'⟩
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  obtain ⟨A, hA⟩ := h M hM.ne' hd
  refine ⟨A, B, fun τ k _ c₀ y ⟨hτ, _, hζ, _⟩ hc₀ hy => ?_⟩
  choose n hn using fun i => nulls_eq (M := M) hτ.1 i
  let ζ : k := ⟨_, hζ⟩
  have hζ1 : ζ ^ (8 * M ^ 2) = 1 := by
    refine Subtype.ext ?_
    show ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1
    rw [← zpow_natCast, ← ex_zpow]
    refine Eq.trans ?_ (ex_int 1)
    congr 1
    push_cast; field_simp
  have hb := hA k ⟨τ, algebraMap k ℂ, fun c => y (ch.symm c) / ζ ^ n (ch.symm c), hτ, ⟨ζ ^ 4, by
      show ex (1 / (8 * M ^ 2)) ^ 4 = _
      rw [ex, AnalyticThetaSeries.K.ex, ← exp_nat_mul]
      congr 1
      push_cast; field_simp; ring⟩, thetaNull₂ M τ c₀, hc₀, funext fun c => by
      obtain ⟨i, rfl⟩ := ch.surjective c
      have h1 : algebraMap k ℂ (y i) = thetaNull₂ M τ i / thetaNull₂ M τ c₀ := hy i
      have h2 : algebraMap k ℂ ζ = ex (1 / (8 * M ^ 2)) := rfl
      have h3 := ex_ne (1 / (8 * M ^ 2))
      simp only [Pi.smul_apply, Function.comp_apply, Equiv.symm_apply_apply, map_div₀, map_pow, h1, h2,
        smul_eq_mul]
      rw [hn i]
      generalize ex (1 / (8 * M ^ 2)) = w at h3 ⊢
      field_simp⟩
  have he : Height.logHeight (fun c : Characteristic g M => y (ch.symm c) / ζ ^ n (ch.symm c)) =
      Height.logHeight y := by
    rw [← Height.logHeight_comp_equiv (ch (g := g) (M := M)).symm y]
    refine ThetaBound.logHeight_congr fun v c => ?_
    have hv : v ζ = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg ζ) (by positivity : 8 * M ^ 2 ≠ 0)).1
      (by rw [← map_pow, hζ1, map_one])
    rw [map_div₀, map_pow, hv, one_pow, div_one]
    rfl
  rw [← he]
  exact_mod_cast hb

end SiegelZilberPink.Bridge
