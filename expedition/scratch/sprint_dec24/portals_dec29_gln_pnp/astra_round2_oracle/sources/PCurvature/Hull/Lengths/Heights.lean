import PCurvature.Hull.Lengths.Dictionary

noncomputable section
namespace PCurvatureTheory.Hull.Lengths
open GaussianFoundations Maass RankTwoForms.Planes Logs Filter Topology NumberField Module Real IsDedekindDomain Steps
open GaussianFoundations.Motives (Qbar)
variable {F : Type} [Field F] [NumberField F] {τ : Scale} {L : Lin} [World L] {κ κ' : Type} [Finite κ] [Finite κ'] {U V E : L.Div}

section
variable (f : L.Map κ κ') (X : L.Sub κ)

def graphOn : L.Sub (κ ⊕ κ') := (Lin.Map.pair 1 f).image X

variable (V) in
abbrev lenOf : ℝ := lenAt V .snd (graphOn f X)

theorem pair_injective {L : Lin} (f : L.Map κ κ') : Function.Injective ((1 : L.Map κ κ).pair f) := fun x y h => by
  simpa [funext_iff] using congrArg (· ∘ Sum.inl) h

variable {f X}

theorem lenOf_mono [Reductions L] {Y} (p : 0 ≤ V) (l : X ≤ Y) : lenOf V f X ≤ lenOf V f Y := by
  simp only [lenOf, ← mul_rk_map_red p]
  exact mul_le_mul_of_nonneg_left (rk_mono (Lin.Sub.map_mono _ ((red V).mono (Lin.Map.image_mono _ l)))) (divisor_degree_nonneg p)

theorem lenOf_eq [Reductions L] {g : (Red V).Map κ κ'} (p : 0 ≤ V) (r : Reduction.Reduces (red V) f g) : lenOf V f X = ddeg V * rk (g.image (red V X)) := by
  have : (Lin.Map.pair 1 g).image (red V X) = red V (graphOn f X) := eq_of_le_of_rk_le
    (Lin.Map.image_le_iff.2 fun x m => by simpa using (Reduction.Reduces.id.pair r).mapsTo (Y := graphOn f X) (fun x m => Lin.Map.mem_image.2 ⟨x, m, by simp⟩) x m)
    (by rw [(red V).rk_eq, graphOn, Lin.Map.rk_image_eq _ _ (pair_injective f), Lin.Map.rk_image_eq _ _ (pair_injective g), (red V).rk_eq])
  rw [lenOf, ← mul_rk_map_red p, ← this, ← Lin.Map.image_ofMat, ← Lin.Map.image_comp]
  congr 3; ext; simp

theorem abs_ht_sub_le (b : Bdl X) (hf : f.Mor 0 0) {c c' : L.Map κ' κ'} (inv : ∀ x, c' (c x) = x) (m : c.Mor 0 fun _ => V + E)
    (m' : c'.Mor 0 fun _ => U - V + E) (dis : U ⊓ V = 0) (p : 0 ≤ E) : |ht (graphOn (c.comp f) X) - ht X - lenOf V f X| ≤ rk X * ddeg E := by
  let d (f : L.Map κ κ') (D : L.Div) := deg (Sum.elim (fun _ => 0) fun _ => D) (graphOn f X)
  have step {f : L.Map κ κ'} {c : L.Map κ' κ'} {A B} (hf : f.Mor 0 A) (m : c.Mor 0 fun _ => B + E) (D) : d f D ≤ d (c.comp f) (B + D) + rk X * ddeg E := by
    have := (((Lin.Map.Mor.one (D := fun _ : κ => 0) (D' := fun _ => E) fun _ => p).prod (m.add_const D)).mono (D' := Sum.elim (fun _ => 0) fun _ => D)
      (E' := fun k => Sum.elim (fun _ => 0) (fun _ => B + D) k + E) (by simp) (by simp [add_right_comm])).exact
      (((Lin.Map.Mor.one fun _ => le_rfl).pair hf).bundle_image b)
    rwa [← Lin.Map.image_comp, show (Lin.Map.prod 1 c).comp (.pair 1 f) = .pair 1 (c.comp f) by ext : 1; simp, deg_add_const,
      Lin.Map.rk_image_eq _ _ (pair_injective _),
      show (Lin.Map.pair 1 f).image X ⊓ (Lin.Map.prod 1 c).ker = ⊥ from le_bot_iff.1 fun _ m => by
        obtain ⟨h, k⟩ := Lin.Sub.mem_inf.1 m
        obtain ⟨x, -, rfl⟩ := Lin.Map.mem_image.1 h
        obtain rfl : x = 0 := by simpa using congrArg (· ∘ .inl) (Lin.Sub.mem_bot.1 (Lin.Map.mem_preimage.1 k))
        simp, deg_bot, zero_add] at this
  have flat {D} (p : 0 ≤ D) : d f D = -ht X :=
    (((Lin.Map.Mor.one (D' := fun _ => 0) fun _ => le_rfl).pair (hf.mono (fun _ => le_rfl) fun _ => p)).deg_image
      ((Lin.Map.Mor.one fun _ => le_rfl).copair .zero) b (by simp)).trans (deg_zero X)
  have zero f : d f 0 = -ht (graphOn f X) := by simp [d, deg, Degrees.vol_zero]
  have u : 0 ≤ U := dis ▸ inf_le_left
  have v : 0 ≤ V := dis ▸ inf_le_right
  have apart : d f (U - V) + d f 0 = d f U + d f (-V) := by
    have := vol_add_of_disjoint (D := Sum.elim (fun _ => 0) fun _ => U) (D' := Sum.elim (fun _ => 0) fun _ => -V)
      (by simp [u, abs_of_nonneg]) (by simp [v, abs_of_nonneg]) dis (graphOn f X)
    rw [← Sum.elim_add_add] at this
    simp only [Pi.add_def, add_zero, ← sub_eq_add_neg] at this
    rw [zero]; simp only [d, deg]; linarith
  have len : lenOf V f X = d f 0 - d f (-V) := by rw [zero, lenOf, Reduction.lenAt_snd v]; simp only [d, deg]; ring
  have l := step hf m (-V)
  have l' := step (m.comp hf) m' 0
  rw [add_neg_cancel, zero] at l
  rw [show c'.comp (c.comp f) = f from Lin.Map.ext fun _ => inv _, add_zero, zero] at l'
  rw [abs_le]; constructor <;> linarith [flat u, flat le_rfl]
end

variable (W : AllFields τ L) (e : F →+* Qbar) {β γ : 𝓞 F}

def zeros (y : F) : L.Div := (W.wide e).divisor (-(logs y).erase none)

theorem size_eq (y : F) : W.size (e y) = log (house y) • W.infty - zeros W e y := by
  rw [W.size_eq, ← (logs y).single_add_erase none, map_add, Finsupp.linearCombination_single, W.infty_eq e, zeros]
  simp [Spot.abs, smul_smul, mul_comm]

theorem zeros_mul {x y : F} (h : x ≠ 0) (k : y ≠ 0) : zeros W e (x * y) = zeros W e x + zeros W e y := by
  unfold zeros
  rw [← map_add]; congr 1; ext (_ | 𝔭) <;> simp [Spot.abs, log_mul, h, k, add_comm]

theorem zeros_inv (y : F) : zeros W e y⁻¹ = -zeros W e y := by
  unfold zeros
  rw [← map_neg]; congr 1; ext (_ | 𝔭) <;> simp [Spot.abs]

theorem log_abs_nonpos (β : 𝓞 F) (𝔭) : log (Spot.abs (some 𝔭) (β : F)) ≤ 0 := log_nonpos (Spot.abs_nonneg ..) (Siegel.abs_le_one 𝔭 β)

theorem log_abs_eq_zero {𝔭 : HeightOneSpectrum (𝓞 F)} (h : β ∉ 𝔭.asIdeal) : log (Spot.abs (some 𝔭) (β : F)) = 0 := by
  rw [Spot.abs, abs_of_order 𝔭 (v := 0) (𝔭.intValuation_eq_one_iff.2 h)]; simp

theorem infty_inf_zeros (β : 𝓞 F) {s t : ℝ} (p : 0 ≤ s) (q : 0 ≤ t) : s • W.infty ⊓ t • zeros W e β = 0 := by
  rw [W.infty_eq e, smul_smul, ← Finsupp.linearCombination_single, zeros, ← map_smul, ← Wide.divisor_inf, ← map_zero (W.wide e).divisor]
  congr 1; ext (_ | 𝔭)
  · simp; positivity
  · simpa using mul_nonpos_of_nonneg_of_nonpos q (log_abs_nonpos β 𝔭)

theorem zeros_inf (h : IsCoprime β γ) {t : ℝ} (p : 0 ≤ t) : t • zeros W e β ⊓ t • zeros W e γ = 0 := by
  rw [zeros, zeros, ← map_smul, ← map_smul, ← Wide.divisor_inf, ← map_zero (W.wide e).divisor]
  congr 1; ext (_ | 𝔭)
  · simp
  obtain n | n := not_and_or.1 fun k : β ∈ 𝔭.asIdeal ∧ γ ∈ 𝔭.asIdeal => 𝔭.2.notMem_of_isCoprime_of_mem h k.1 k.2 <;>
    simpa [log_abs_eq_zero n] using mul_nonpos_of_nonneg_of_nonpos p (log_abs_nonpos _ 𝔭)

variable {W e} {Q : Width τ} {ι ι' : τ → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (ι' i)] {Φ : Frame W Q} {A : Space Q ι κ} (B : Space Q ι' κ')

theorem tendsto_length [Reductions L] {Z X n s f} (h : Spans Φ e A Z X) (z : β ≠ 0) (p : 0 < s) (r : (Width.N τ).Ratio n s) (adm : Entries Adm (up e f)) :
    Tendsto (fun i => length (.span {β ^ n i}) (f i) (Z i) / τ.N i / Q i) τ.𝒰 (𝓝 (finrank ℚ F * lenOf (s • zeros W e β) (Φ.op A B (up e f)) X)) := by
  classical
  have ne : Ideal.span {β} ≠ 0 := by simpa
  obtain ⟨v, order, prod⟩ : ∃ v : HeightOneSpectrum (𝓞 F) → ℕ, (∀ 𝔭 : HeightOneSpectrum (𝓞 F), 𝔭.intValuation β = .exp (-v 𝔭 : ℤ)) ∧ ∏ᶠ 𝔭, 𝔭.asIdeal ^ v 𝔭 = Ideal.span {β} :=
    ⟨_, fun 𝔭 => 𝔭.intValuation_if_neg z, Ideal.finprod_heightOneSpectrum_factorization ne⟩
  obtain ⟨S, mem⟩ := (Ideal.finite_factors ne).exists_finset
  replace mem 𝔭 : 𝔭 ∈ S ↔ 0 < v 𝔭 := by
    rw [mem, Set.mem_ofPred, ← 𝔭.intValuation_lt_one_iff_dvd, order, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  rw [finprod_eq_prod_of_mulSupport_subset (s := S) _ fun 𝔭 h => (mem 𝔭).2 (Nat.pos_of_ne_zero fun k => by simp [k] at h)] at prod
  have d 𝔭 (m : 𝔭 ∈ S) := Depth.whole (W := W) (e := e) (𝔭 := 𝔭) (mul_pos (Nat.cast_pos.2 ((mem 𝔭).1 m)) p)
  have : s • zeros W e β = ∑ 𝔭 ∈ S, (v 𝔭 * s * logNorm 𝔭) • (W.wide e).div (some 𝔭) := by
    simp only [← Finsupp.linearCombination_single ℝ (v := (W.wide e).div), zeros, ← map_smul, ← map_sum]
    congr 1; ext (_ | 𝔭)
    · simp
    obtain k | k := (v 𝔭).eq_zero_or_pos <;> simp [Finsupp.single_apply, Spot.abs, abs_of_order 𝔭 (order 𝔭), mem, k, mul_assoc, mul_left_comm]
  rw [this, lenOf, lenAt_sum _ _ (fun 𝔭 m => (d 𝔭 m).nonneg), Finset.mul_sum]
  · choose P k using fun i => exists_projects (Z i)
    convert tendsto_finsetSum S fun 𝔭 m => (d 𝔭 m).tendsto_length B h (Width.ratio_mul _ (v 𝔭) r) adm using 3 with i 𝔭 m
    · simp only [(k i).length_eq, ← Finset.sum_div, ← len_prod]
      simp only [pow_mul, Finset.prod_pow, prod, Ideal.span_singleton_pow]
    rw [← lenOf, lenOf_eq (d 𝔭 m).nonneg (Φ.reduces A B fun _ k => (d 𝔭 m).under.integral (adm k) (local_up f k)), map_smul, Wide.divisorDegree_div, W.unit_wide]
    have := finrank_pos (R := ℚ) (M := F)
    rw [smul_eq_mul]; field
  intro 𝔭 _ 𝔮 _ n
  have := logNorm_pos 𝔭; have := logNorm_pos 𝔮
  simp only [← Finsupp.linearCombination_single ℝ (v := (W.wide e).div), ← Wide.divisor_inf]
  rw [← map_zero (W.wide e).divisor]
  congr 1; ext w
  simp only [Finsupp.inf_apply, Finsupp.single_apply]
  split_ifs <;> first | grind | simp <;> positivity

end PCurvatureTheory.Hull.Lengths
