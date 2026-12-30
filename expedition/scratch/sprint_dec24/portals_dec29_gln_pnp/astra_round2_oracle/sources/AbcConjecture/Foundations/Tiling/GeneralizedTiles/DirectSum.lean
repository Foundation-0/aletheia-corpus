module

public import AbcConjecture.Foundations.Tiling.GeneralizedTiles.DisjointProducts
public import AbcConjecture.Foundations.Tiling.TileLimitDefs

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling.TileContexts
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ} {I : Finset Bit} {j : ℕ}

omit [Fintype ρ] [Fintype κ] in
theorem tileLetters_inj (s : Sys Bit ρ κ) (I : Finset Bit) (E : Finset ℝ) (j : ℕ) :
    Function.Injective fun u : ρ × κ × Words I j => tileLetters s I E j u.1 u.2.1 u.2.2 := by
  rintro ⟨r, i, ω⟩ ⟨r', i', ω'⟩ h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrFun h (.inl false))
  obtain ⟨h3, -⟩ := Prod.ext_iff.1 (congrFun h (.inl true))
  rw [show i = i' from Sum.inl.inj h1, show ω = ω' from Words.label_bot_injective h2, show r = r' from Sum.inr.inj h3]

def tileNet (s : Sys Bit ρ κ) (I : Finset Bit) (E : Finset ℝ) (j : ℕ) : Net (TileParty E) where
  U := ρ × κ × Words I j
  X := TLetter ρ κ I j
  c u := s.v u.1 u.2.1
  l u := tileLetters s I E j u.1 u.2.1 u.2.2
  inj := tileLetters_inj s I E j

theorem tileNet_val (φ : IntegralFunctional (TileParty E)) (s : Sys Bit ρ κ) :
    (tileNet s I E j).val φ (.inl false) (tileWt s I E j (.inl false)) = φ.letterWeightedValue (tile s I E j) (tileWt s I E j) := by
  have h1 : (tileNet s I E j).netTensor = tile s I E j := funext fun z => by
    refine (Fintype.sum_prod_type _).trans (sum_congr rfl fun r _ => (Fintype.sum_prod_type _).trans ?_)
    exact sum_congr rfl fun i _ => sum_congr rfl fun ω _ => ite_iff Iff.rfl
  refine congrArg₂ φ.letterWeightedValue h1 (funext₂ fun p a => ?_)
  rcases p with (_ | _) | _ <;> simp [tileWt]

def directSumContext (φ : IntegralFunctional (TileParty E)) (v : Matrix ρ κ ℤ) (s' : Sys Bit ρ' κ') (I : Finset Bit) (j : ℕ)
    (h : (∃ r i, v r i ≠ 0) ∨ ∃ u, (tileNet s' I E j).c u ≠ 0) : Ctx ρ κ E :=
  ⟨φ, v, tileNet s' I E j, tileWt s' I E j (.inl false), h⟩

theorem weightedValue_tile_directSum (φ : IntegralFunctional (TileParty E)) (s : Sys Bit ρ κ) (s' : Sys Bit ρ' κ') (hj : #I ≤ j)
    (h : (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (tileNet s' I E j).c u ≠ 0) :
    φ.letterWeightedValue (tile (s.sum s') I E j) (tileWt (s.sum s') I E j) =
      (directSumContext φ s.v s' I j h).Ψ (tileViews s.x I E j) fun i => s.β i - latWt (s.x i) I j := by
  have := Words.nonempty hj
  rw [← tileNet_val]
  refine (Net.val_eq_of_supp (N := tileNet (s.sum s') I E j) (N' := (directSumContext φ s.v s' I j h).net (tileViews s.x I E j))
    φ _ (Sum.elim (fun u => (.inl u.1, .inl u.2.1, u.2.2)) fun u => (.inr u.1, .inr u.2.1, u.2.2))
    ?_ ?_ ?_ (Ctx.net_ne ..) ?_).symm
  · rintro ⟨r | r, i | i, ω⟩ hu
    · exact absurd ⟨.inl (r, i, ω), rfl⟩ hu
    · exact Int.cast_zero
    · exact Int.cast_zero
    · exact absurd ⟨.inr (r, i, ω), rfl⟩ hu
  · rintro (_ | _) <;> rfl
  · rintro (⟨r, i, ω⟩ | ⟨r, i, ω⟩) (⟨r', i', ω'⟩ | ⟨r', i', ω'⟩) p
    · refine Prod.ext_iff.trans (Iff.trans ?_ (Ctx.letters_eq_iff ..).symm)
      rcases p with (_ | _) | a
      · exact and_congr (by simp [tileNet, tileLetters, idx]) Words.label_bot_injective.eq_iff
      · exact and_congr (by simp [tileNet, tileLetters, idx]) Words.label_bot_injective.eq_iff
      · refine (and_congr_right fun hi => ?_).trans (and_congr_left' (by simp [tileNet, tileLetters, idx]))
        obtain rfl : i = i' := Sum.inl.inj (Sum.inl.inj hi)
        rfl
    · refine ⟨fun hp => ?_, fun hp => by cases hp⟩
      rcases p with (_ | _) | a <;> cases congrArg Prod.fst hp
    · refine ⟨fun hp => ?_, fun hp => by cases hp⟩
      rcases p with (_ | _) | a <;> cases congrArg Prod.fst hp
    · refine Iff.trans ?_ Sum.inr_injective.eq_iff.symm
      rcases p with (_ | _) | a <;> simp [directSumContext, tileNet, tileLetters, Sys.sum, Sys.block]
  · rintro (_ | _) <;> rfl

theorem tendsto_err (K K' : ℝ) :
    Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ) * (2 / 2 ^ p.2) + K * (wd p.2 * (p.2 + 1)) + K' / p.1) stages (𝓝 0) := by
  have h1 : Tendsto (fun j : ℕ => (2 / 2 ^ j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have h2 : Tendsto (fun j : ℕ => wd j * (j + 1)) atTop (𝓝 0) := by
    have h3 : Tendsto (fun j : ℕ => ((j + 1 : ℕ) : ℝ) ^ 2 / 2 ^ (j + 1) * 4) atTop (𝓝 (0 * 4)) :=
      ((tendsto_pow_const_div_const_pow_of_one_lt 2 one_lt_two).comp (tendsto_add_atTop_nat 1)).mul_const 4
    have h4 := h3.sqrt
    rw [zero_mul, Real.sqrt_zero] at h4
    refine h4.congr fun j => ?_
    rw [wd, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ j + 1), ← Real.sqrt_mul (by positivity)]
    congr 1
    push_cast
    field_simp
    ring
  refine Metric.tendsto_nhds.2 fun ε hε => eventually_curry_iff.2 ?_
  filter_upwards [Metric.tendsto_nhds.1 (tendsto_const_div_atTop_nhds_zero_nat K') (ε / 2) (half_pos hε)] with L hL
  have h5 := (h1.const_mul (L : ℝ)).add (h2.const_mul K)
  rw [mul_zero, mul_zero, add_zero] at h5
  refine ((Metric.tendsto_nhds.1 h5 (ε / 2) (half_pos hε)).mono fun j hj => ?_).filter_mono
    (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)
  rw [dist_zero_right] at hL hj ⊢
  exact (norm_add_le _ _).trans_lt (by linarith)

theorem eventually_stages (j₀ : ℕ) : ∀ᶠ p in stages, 0 < p.1 ∧ j₀ ≤ p.2 := by
  refine eventually_curry_iff.2 ((eventually_gt_atTop 0).mono fun L hL => ?_)
  exact ((eventually_ge_atTop j₀).mono fun j hj => ⟨hL, hj⟩).filter_mono
    (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)

end AbcFoundations.Tiling.TileContexts
