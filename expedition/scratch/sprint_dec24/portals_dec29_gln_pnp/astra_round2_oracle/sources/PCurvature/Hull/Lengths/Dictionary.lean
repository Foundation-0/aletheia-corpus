import PCurvature.Hull.Lengths.Project
import PCurvature.Hull.Steps.Spans
import GaussianModel.RankTwo.Planes.Matrices.SmithNormalForm

noncomputable section
namespace PCurvatureTheory.Hull.Lengths
open GaussianFoundations Maass RankTwoForms.Planes Filter Topology NumberField Module Real Matrix IsDedekindDomain Steps
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Motives.Fields.NumberFieldEmbedding (weight)
open Fintype (card)
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Q : Width τ}
  {ι ι' ι'' : τ → Type} {κ κ' : Type} [Finite κ] [Finite κ'] {e : F →+* Qbar} {𝔭 : HeightOneSpectrum (𝓞 F)} {s : ℝ} {V : L.Div} {n : τ → ℕ}

variable (W e 𝔭 s V) in
structure Depth : Prop extends PosDiv V where
  depth : 0 < s
  full (z) : V.1 z ≠ 0 → V.1 z = s * logNorm 𝔭 * ((W.wide e).div (some 𝔭)).1 z

theorem Depth.under (d : Depth W e 𝔭 s V) : Under e {𝔭} (s * logNorm 𝔭) W V := ⟨d.1, fun z => by
  rw [Finset.sum_singleton]
  by_cases h : V.1 z = 0
  exacts [h.trans_le (mul_nonneg (mul_pos d.depth (logNorm_pos 𝔭)).le ((W.wide e).div_nonneg _ z)), (d.full z h).le]⟩

theorem Depth.whole (p : 0 < s) : Depth W e 𝔭 s ((s * logNorm 𝔭) • (W.wide e).div (some 𝔭)) :=
  ⟨.smul ⟨(W.wide e).div_nonneg _, (W.wide e).unit_pos.trans_eq (Wide.divisorDegree_div ..).symm⟩ (mul_pos p (logNorm_pos 𝔭)), p, fun _ _ => rfl⟩

theorem Depth.part (i : K →+* Qbar) (j : F →+* K) {𝔓} (h : Motives.Fields.NumberFieldEmbedding.under j 𝔓 = 𝔭) {p : ℕ} (prime : p.Prime) (m : ↑p ∈ 𝔭.asIdeal) (pos : 0 < s) :
    ∃ s' ≥ s, Depth W (i.comp j) 𝔭 s' ((s * log p) • W.part i (some 𝔓)) := by
  have : 𝔭.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := (Ideal.liesOver_span_iff 𝔭.2.ne_top (Nat.prime_iff_prime_int.1 prime)).2 (by simpa)
  have l : s ≤ s * 𝔭.asIdeal.ramificationIdx ℤ := le_mul_of_one_le_right pos.le (mod_cast Ideal.ramificationIdx_pos ..)
  refine ⟨_, l, .smul ⟨W.part_nonneg i _, W.divisorDegree_part_eq_weight_div_finrank i _ ▸ div_pos (Adic.weight_cast_pos _) (mod_cast finrank_pos)⟩
    (mul_pos pos (log_pos (mod_cast prime.one_lt))), pos.trans_le l, fun z ne => ?_⟩
  have k := congrArg (·.1 z) (W.sum_part i j (some 𝔭))
  simp only [Submodule.coe_sum, Finset.sum_apply] at k
  rw [Finset.sum_eq_single_of_mem (some 𝔓) (by simp [← h])
    fun v _ n => AllFields.eq_zero_of_inf (W.part_inf i n) (right_ne_zero_of_mul ne)] at k
  refine (congrArg (s * log p * ·) k).trans ?_
  rw [logNorm, ← Ideal.pow_inertiaDeg p]
  simp [AllFields.part, weight]; ring

variable (e) in
abbrev up (a : ∀ i, Matrix (ι' i) (ι i) (𝓞 F)) (i) := (a i).map (e.comp (algebraMap _ F))

theorem local_up (a : ∀ i, Matrix (ι' i) (ι i) (𝓞 F)) : Entries (LocalSize e {𝔭} 0) (up e a) :=
  LocalSize.entries (a := fun i => (a i).map (algebraMap _ F)) (.of_forall fun i u v 𝔮 _ => by simpa using Siegel.abs_le_one 𝔮 (a i u v))

theorem small_up {a : ∀ i, Matrix (ι' i) (ι i) (𝓞 F)} (r : (Width.N τ).Ratio n s) (h : ∀ᶠ i in τ.𝒰, ∀ u v, a i u v ∈ 𝔭.asIdeal ^ n i) :
    Entries (LocalSize e {𝔭} (-(s * logNorm 𝔭))) (up e a) := fun x m c l => by
  filter_upwards [m, h, (r.mul_const (logNorm 𝔭)).neg.eventually_le_const l] with i ⟨u, v, eq⟩ h l
  refine ⟨a i u v, eq, ?_⟩
  simp only [Finset.mem_singleton, forall_eq, Spot.abs]
  by_cases z : a i u v = 0
  · simp [z, exp_nonneg]
  obtain ⟨k, o⟩ := exists_order 𝔭 z
  specialize h u v
  rw [← 𝔭.intValuation_le_pow_iff_mem, o, WithZero.exp_le_exp] at h
  have := logNorm_pos 𝔭; have := τ.N_pos i
  grw [abs_of_order 𝔭 o, ← l, ← show n i ≤ k by omega]
  exact le_of_eq (congrArg _ (by simp; field))

theorem left_eq {t : ℝ} (p : t ≠ 0) (y : 𝓞 F) : left 𝔭 t y = t * leaves 𝔭 t (y : F) := by
  rw [leaves, mul_add, mul_div_cancel₀ _ p, left]
  split_ifs with z
  · simp [z, exp_nonneg]
  obtain ⟨k, o⟩ := exists_order 𝔭 z
  rw [Spot.abs, abs_of_order 𝔭 o, ← exp_monotone.map_max]; simp [add_max]

theorem abs_left_sub_le (t t' y) : |left 𝔭 t y - left 𝔭 t' y| ≤ |t - t'| := by
  unfold left; split_ifs
  exacts [by simp, (abs_max_sub_max_le_abs ..).trans (by simp)]

variable [Reductions L] [∀ i, Fintype (ι i)] [∀ i, Fintype (ι' i)] (Φ : Frame W Q) (A : Space Q ι κ) (B : Space Q ι' κ')
  {Z Z' : ∀ i, Submodule F (ι i → F)} {X X' : L.Sub κ}

namespace Depth
variable (d : Depth W e 𝔭 s V)

abbrev op (a : ∀ i, Matrix (ι' i) (ι i) (𝓞 F)) := (Φ.loc d.under).op A B (up e a)

theorem op_mul [∀ i, Fintype (ι'' i)] {μ : Type} [Finite μ] (C : Space Q ι'' μ) (b a) :
    (d.op Φ B C b).comp (d.op Φ A B a) = d.op Φ A C fun i => b i * a i :=
  (Acts.op_comp _ A B C (local_up b) (local_up a)).trans (congrArg _ (funext fun _ => Matrix.map_mul.symm))

theorem op_sub (a b) : (d.op Φ A B fun i => a i - b i) = d.op Φ A B a - d.op Φ A B b :=
  (congrArg _ (funext fun _ => Matrix.map_sub _ (map_sub _) ..)).trans (Acts.op_sub _ A B (local_up a) (local_up b))

theorem op_congr {a b : ∀ i, Matrix (ι' i) (ι i) (𝓞 F)} (r : (Width.N τ).Ratio n s) (h : ∀ᶠ i in τ.𝒰, ∀ u v, (a i - b i) u v ∈ 𝔭.asIdeal ^ n i) :
    d.op Φ A B a = d.op Φ A B b := by
  rw [← sub_eq_zero, ← op_sub]; exact Φ.loc_eq_zero d.under A B (small_up r h)

theorem rk_le {α α' : τ → Type} [∀ i, Fintype (α i)] [∀ i, Fintype (α' i)] {μ μ' : Type} [Finite μ] [Finite μ'] (C : Space Q α μ) (D : Space Q α' μ')
    {a : ∀ i, Matrix (ι' i) (ι i) (𝓞 F)} {b : ∀ i, Matrix (α' i) (α i) (𝓞 F)} (r : (Width.N τ).Ratio n s)
    (h : ∀ i, Factors ((a i).map (Ideal.Quotient.mk (𝔭.asIdeal ^ n i))) ((b i).map (Ideal.Quotient.mk _))) :
    rk (d.op Φ A B a).range ≤ rk (d.op Φ C D b).range := by
  choose p q h using fun i => (h i).lift
  rw [d.op_congr Φ A B r (.of_forall h)]
  exact Acts.rk_le_of_factor _ C D A B (local_up b) (local_up p) (local_up q) (.of_forall fun _ => by simp only [up, Matrix.map_mul])

theorem tendsto_len (r : (Width.N τ).Ratio n s) (a) :
    Tendsto (fun i => len (𝔭.asIdeal ^ n i) (a i) / τ.N i / Q i) τ.𝒰 (𝓝 (s * logNorm 𝔭 * rk (d.op Φ A B a).range)) := by
  choose k l c f f' eq using fun i => exists_diagonal 𝔭 (n i) (a i)
  have j i : Fin (k i) ↪ ι i := (Fin.castLEEmb ((l i).trans (rank_le_card_width _))).trans (Fintype.equivFin _).symm.toEmbedding
  let C := A.comap (j ·) (.of_forall fun i => (j i).injective)
  have lim := (Φ.tendsto_diagonal C d.under d.full fun i j => Siegel.abs_le_one 𝔭 (c i j)).const_mul (s * logNorm 𝔭)
  rw [(d.rk_le Φ A B C C r f).antisymm (d.rk_le Φ C C A B r f'), op, show up e _ = _ from funext fun i => diagonal_map (d := c i) (map_zero _)]
  refine lim.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_)
    (by simpa only [sub_self, zero_mul, abs_zero, mul_zero] using (Φ.ratio_sub C).mul ((r.const_sub s).mul_const (logNorm 𝔭)).abs))
  have := logNorm_pos 𝔭; have := τ.N_pos i; have := d.depth
  calc _ = |∑ j, (left 𝔭 (s * logNorm 𝔭 * τ.N i) (c i j) - left 𝔭 (n i * logNorm 𝔭) (c i j))| / |(τ.N i : ℝ)| / |(Q i : ℝ)| := by
        simp only [← abs_div, eq, Finset.sum_sub_distrib, left_eq (t := s * logNorm 𝔭 * τ.N i) (by positivity), ← Finset.mul_sum]
        exact congrArg abs (by field_simp)
    _ ≤ _ := by
        grw [Finset.abs_sum_le_sum_abs, Finset.sum_le_sum fun _ _ => abs_left_sub_le ..]
        rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc, ← abs_div, Nat.abs_cast, mul_div_right_comm]
        exact le_of_eq (congrArg₂ _ rfl (congrArg abs (by rw [Width.N_val]; field)))

variable {Φ A}

theorem range_eq [∀ i, DecidableEq (ι i)] (h : Spans Φ e A Z X) {P} (k : ∀ i, Projects (Z i) (P i)) : (d.op Φ A A P).range = red V X := by
  obtain ⟨G, whole, span, rfl⟩ := h
  have adm := whole.adm e
  obtain ⟨C, low⟩ := whole
  obtain ⟨c, round⟩ := exists_round F
  have z := (house_nonneg _).trans (round 0).choose_spec
  have pos := logNorm_pos 𝔭
  obtain ⟨n, r⟩ : ∃ n, (Width.N τ).Ratio n s := ⟨_, Width.ratio_floor _ d.depth.le⟩
  obtain ⟨b, short⟩ := Short.of_ratio r
  have : ∀ᶠ i in τ.𝒰, ∃ P' : Matrix (ι i) (ι i) (𝓞 F), ∀ v, P'.col v ∈ ints (Z i) ∧
      ∀ u, (P' - P i) u v ∈ 𝔭.asIdeal ^ n i ∧ house (P' u v : F) ≤ exp ((b * logNorm 𝔭 + C + 2) * τ.N i) := by
    filter_upwards [low, span, short, A.poly.le_exp one_pos, (Scale.Poly.const ⌈c⌉₊).le_exp one_pos] with i low span short l l'
    have sp : Spanned (Z i) (exp (C * τ.N i)) := by
      rw [Spanned, ← span, range_mulVecLin]
      exact Submodule.span_mono (Set.range_subset_iff.2 fun v => ⟨Submodule.subset_span ⟨v, rfl⟩, fun u => low u v⟩)
    have N := one_pos.trans (HeightOneSpectrum.one_lt_absNorm 𝔭)
    choose w m h using fun v => sp.exists_small (exp_nonneg _) round (q := (Ideal.absNorm 𝔭.asIdeal ^ n i : ℕ)) (Nat.cast_ne_zero.2 (by positivity))
      ((k i).mem (Pi.single v 1))
    refine ⟨(of w)ᵀ, fun v => ⟨m v, fun u => ⟨Ideal.mem_of_dvd _ (by simpa using (h v u).1) (Ideal.pow_mem_pow (Ideal.absNorm_mem _) (n i)), (h v u).2.trans ?_⟩⟩⟩
    rw [show house (((Ideal.absNorm 𝔭.asIdeal ^ n i : ℕ) : 𝓞 F) : F) = exp (n i * logNorm 𝔭) by
      rw [exp_nat_mul, logNorm, exp_log (mod_cast N)]; simpa using house_intCast (K := F) (Ideal.absNorm 𝔭.asIdeal ^ n i)]
    grw [l, (Nat.le_ceil c).trans l', short]
    simp only [← exp_add]; exact le_of_eq (congrArg _ (by push_cast; ring))
  obtain ⟨P', h⟩ := Filter.skolem.1 this
  have adm' : Entries Adm (up e P') := Whole.adm e (T := fun i => (P' i).map (algebraMap _ F)) ⟨_, h.mono fun i h u v => ⟨(P' i u v).2, ((h v).2 u).2⟩⟩
  refine eq_of_le_of_rk_le ?_ ?_
  · rw [← d.op_congr Φ A A r (h.mono fun _ h u v => ((h v).2 u).1), op, Φ.loc_op d.under A A (local_up _) adm']
    refine (Φ.range_mod_le_red A A fun _ m => d.under.integral (adm' m) (local_up P' m)).trans ((red V).mono (Φ.range_le_of_span A A A adm' adm ?_))
    filter_upwards [h, span] with i h span v
    obtain ⟨x, eq⟩ := span.ge (h v).1
    rw [← range_mulVecLin]
    exact ⟨e ∘ x, funext fun u => (e.map_mulVec ..).symm.trans (congrArg e (congrFun eq u))⟩
  rw [(red V).rk_eq]
  refine le_of_mul_le_mul_left (le_of_tendsto_of_tendsto ((r.mul_const _).mul (Φ.ratio_rank A A adm)) (d.tendsto_len Φ A A r P) (span.mono fun i h => ?_))
    (mul_pos d.depth pos)
  dsimp only
  grw [← (k i).le_len, ← h, ← finrank_extend e, extend_range]
  exact le_of_eq (by simp [Matrix.rank]; ring)

include d

theorem tendsto_length (h : Spans Φ e A Z X) (r : (Width.N τ).Ratio n s) {f} (adm : Entries Adm (up e f)) :
    Tendsto (fun i => length (𝔭.asIdeal ^ n i) (f i) (Z i) / τ.N i / Q i) τ.𝒰 (𝓝 (s * logNorm 𝔭 * rk (((Φ.mod V).op A B (up e f)).image (red V X)))) := by
  classical
  choose P k using fun i => exists_projects (Z i)
  rw [← d.range_eq h k, ← Φ.loc_op d.under A B (local_up _) adm, Lin.Map.range, ← Lin.Map.image_comp, d.op_mul]
  simp only [(k _).length_eq]
  exact d.tendsto_len Φ A B r _

theorem congruent (h : Spans Φ e A Z X) (h' : Spans Φ e A Z' X') {ε t : ℝ} (near : exc (red V X) (red V X') < ε) {k : τ → ℕ}
    (r' : (Width.N τ).Ratio k t) (half : 2 * t ≤ s) : ∀ᶠ i in τ.𝒰, Congruent (𝔭.asIdeal ^ k i) (2 * ε * Q i) (Z i) (Z' i) := by
  classical
  choose P p using fun i => exists_projects (Z i)
  choose P' p' using fun i => exists_projects (Z' i)
  obtain ⟨n, r⟩ : ∃ n, (Width.N τ).Ratio n s := ⟨_, Width.ratio_floor _ d.depth.le⟩
  have z := (exc_nonneg ..).trans_lt near
  replace near := ((d.op Φ A A (1 - P' ·)).excess_image_le₄ ..).trans_lt near
  simp only [← d.range_eq h p, ← d.range_eq h' p', Lin.Map.range, ← Lin.Map.image_comp] at near
  rw [d.op_mul, d.op_mul, funext fun i => (p' i).compl_mul] at near
  rw [show (d.op Φ A A fun _ => 0).image ⊤ = ⊥ from le_bot_iff.1 (Lin.Map.image_le_iff.2 fun _ _ => by unfold op up; simp), excess_bot₂] at near
  have pos := logNorm_pos 𝔭; have := d.depth
  filter_upwards [r'.eventually_lt r (by linarith), (d.tendsto_len Φ A A r fun i => (1 - P' i) * P i).eventually_lt
    ((((r.sub r').const_mul 2).mul_const (logNorm 𝔭)).mul_const ε) (mul_lt_mul' (by gcongr; linarith) near (rk_nonneg _) (mul_pos (by linarith) pos))] with i l l'
  have N := (Width.N τ).cast_pos i
  refine (p i).congruent 𝔭 (n i) (p' i) (mul_lt_mul_of_pos_right ((div_lt_div_iff_of_pos_right N).1 l) pos) ?_
  refine ((div_lt_iff₀ N).1 ((div_lt_iff₀ (Q.cast_pos i)).1 l')).le.trans_eq (by field)

end Depth
end PCurvatureTheory.Hull.Lengths
