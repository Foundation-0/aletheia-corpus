import Motives.AbelianVarieties.Shtukas.Shtuka.AverageOfMarks
import Motives.AbelianVarieties.Shtukas.Shtuka.SpanningSets
import Motives.AbelianVarieties.Shtukas.Shtuka.Lemmas
import Motives.AbelianVarieties.Shtukas.Shtuka.FrobeniusTranslationDefs
import Motives.AbelianVarieties.Shtukas.Shtuka.ShortConditionDefs
import Motives.AbelianVarieties.Shtukas.Shtuka.CountableMorphismBound
import Motives.AbelianVarieties.Shtukas.Noise.IntegralMaps
open scoped FiniteCoverTheory.Flags

set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Shtuka.Steps
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter Topology TensorProduct Module

variable [Chebotarev] [HeightAverageLaws] [StateTheory] [ElementFunctorNoiseTheory] {W : HeightedPlaceSystem} {I : Index}
  {R O M : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] [AddCommGroup M] [Module R M]
  [Module.Free R M] [Module.Finite R M] {V : I → GalRep R O} {tr l : O →ₗ[R] R} {Y : I → W.Boxes R M}
  {A A' : I → Set GalQ} {x x' s s' Δ : I → ℝ} {n t t' p j : I → ℕ} {a : ℝ}

theorem low_mono (hY : W.LowLattice Y s) (pos : ∀ᶠ i in I.𝒰, 0 < s' i) (h : I.Negligible fun i => s i / s' i) :
    W.LowLattice Y s' := ⟨hY.1, fun n t hn ht => (hY.low n t hn ht).mono pos h⟩

theorem low_std (hY : W.LowLattice Y s) (pos : ∀ i, 0 < s' i) (h : I.HasSize (s' / s) 0) : W.LowLattice Y s' :=
  low_mono hY (.of_forall pos) (h.inv₀.sizeLE.cast (by simp) le_rfl)

theorem exists_scale (hs : ∀ i, 0 < s i) (h : I.Negligible (Δ / s)) : ∃ s' : I → ℝ, (∀ i, 0 < s' i) ∧
    I.HasSize (s' / s) 0 ∧ ∀ k : ℕ, ∀ᶠ i in I.𝒰, Δ i * I.U i ^ k ≤ s' i := by
  have e : I.HasSize (fun i => |Δ i / s i| + 1) 0 :=
    Index.Negligible.hasSize (h.abs.add (.const 1)) (.of_forall fun i => by simp)
  refine ⟨fun i => (|Δ i / s i| + 1) * Real.exp √(I.U i) * s i, fun i => by have := hs i; positivity,
    (e.mul₀ I.hasSize_exp_sqrt).cast (fun i => by simp [(hs i).ne']) rfl, fun k => ?_⟩
  filter_upwards [I.admissible_exp_sqrt.large k] with i hi
  have := hs i; have := I.U_pos i
  have : Δ i ≤ (|Δ i / s i| + 1) * s i := (div_le_iff₀ (hs i)).1 (by linarith [le_abs_self (Δ i / s i)])
  rw [mul_right_comm]
  gcongr

theorem bdd_scalar {φ : W.Fibre I} (hY : φ.IsLattice Y) {c : I → R} {m u : I → ℤ} (hm : I.Negligible fun i => m i)
    (hu : I.SizeLE (fun i => u i) a) (e : ∀ᶠ i in I.𝒰, m i ≠ 0 ∧ m i * c i = u i) : φ.Bdd Y Y (fun i => c i • .id) a := by
  refine Fibre.Bdd.of_zsmul (m := m) ((hY.smul u a hu).of_eq (e.mono fun i e => ?_)) hY hY
    (Index.Negligible.hasSize hm.abs (e.mono fun i e => by exact_mod_cast Int.one_le_abs e.1))
  rw [← Int.cast_smul_eq_zsmul R, ← Int.cast_smul_eq_zsmul R, smul_smul, e.2]

theorem box_zero {y : ∀ i, W.Flag (Res R M (n i))} (h : (W.generic I).Box y fun i => (Res.down R M (n i) (t i)).ker)
    (ht : t ≤ n) (z : Tendsto (fun i => n i / I.U i) I.𝒰 (𝓝 0)) : (W.generic I).Same y fun _ => 0 := by
  have z' : Tendsto (fun i => t i / I.U i) I.𝒰 (𝓝 0) := squeeze_zero (fun i => div_nonneg (Nat.cast_nonneg _) (I.U_nonneg i))
    (fun i => div_le_div_of_nonneg_right (Nat.cast_le.2 (ht i)) (I.U_nonneg i)) z
  rw [Fibre.same_iff_pairing h.toState.normed .zero, h.pairing_self, I.lim_eq (a := 0)]
  · simp
  · have := z'.mul_const (finrank R M * Real.log (Adic.L R))
    rw [zero_mul] at this
    refine this.congr fun i => ?_
    rw [Res.index_ker_down R M (ht i)]; push_cast; rw [Real.log_pow]; push_cast; ring

theorem bounded_div (hn : I.Modulus t) : I.Bounded fun i => t i / I.U i := hn.imp fun _ h => h.mono fun i h => by
  rwa [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (I.U_nonneg i)), div_le_iff₀ (I.U_pos i)]

theorem lim_index (hn : I.Modulus n) (ht : t ≤ n) : (I.lim fun i => Real.log (Res.down R M (n i) (t i)).ker.index / I.U i) =
    finrank R M * Real.log (Adic.L R) * I.lim fun i => t i / I.U i := by
  rw [← (bounded_div (hn.mono ht)).lim_const_mul]
  refine I.lim_congr (.of_forall fun i => ?_)
  rw [Res.index_ker_down R M (ht i)]; push_cast; rw [Real.log_pow]; push_cast; ring

theorem contr_comp (k : ℕ) (z : O) : (Res.map k (contr M l)).comp (Res.map k ((LinearMap.mulRight R z).rTensor M)) =
    Res.map k (contr M (formAt l z)) := by
  rw [← Res.map_comp]; congr 1; ext; simp

variable [Module.Free R O] [Module.Finite R O] [Nontrivial O] (hV : Small V tr)
include hV

theorem rank_pos : (0 : ℝ) < finrank R O := by
  have : Nontrivial R := Module.nontrivial R O
  exact_mod_cast (finrank_pos_iff_of_free R O).2 inferInstance

theorem average_contr_of_form (hA : Frames V A) (hx : Large x) (hs : ∀ᶠ i in I.𝒰, 0 < s i) (hY : W.LowLattice Y s) (h : SmallOn V l x a)
    (hn : I.Modulus n) (ht : t ≤ n) (ht' : t' ≤ n)
    (le : I.SizeLE (fun i => (Adic.L R : ℝ) ^ t i / (Adic.L R : ℝ) ^ t' i) (-a)) :
    (W.generic I).Mor (spreadFlag W V A x s fun i => Y i (n i) (t i)) (fun i => ((finrank R O : ℝ) • Y i (n i) (t' i)))
      fun i => Res.map (n i) (contr M l) := by
  obtain ⟨B, r, h⟩ := h
  refine hA.mor_average_finrank_smul hV hx hs hn (hY.box n t hn ht).toState (hY.box n t' hn ht').toState (hY.low n t' hn ht').light r
    fun v hv => ?_
  obtain ⟨m, u, hm, hu, e⟩ := h v hv
  simpa only [GalRep.contr_comp_markHom] using bdd_scalar hY.1 hm hu e n t t' hn ht ht' le

theorem frames_frob (hA : Frames V A) {ω : I → W.Place} (d : DegOne W V ω) (j : I → ℕ) :
    Frames V fun i => {σ | σ * (W.frob (ω i) ^ j i)⁻¹ ∈ A i} := by
  simpa only [one_mul] using hA.translate (a := fun _ => 1) (.of_forall fun _ => one_mem _)
    (d.mono fun i h => inv_mem (pow_mem h (j i)))

omit hV in
theorem one_le_pow (hp : Good V p) (j : I → ℕ) : ∀ᶠ i in I.𝒰, (1 : ℝ) ≤ (p i : ℝ) ^ j i :=
  hp.prime.mono fun _ h => one_le_pow₀ (by exact_mod_cast h.one_le)

omit hV in
theorem size_self (t : I → ℕ) : I.SizeLE (fun i => (Adic.L R : ℝ) ^ t i / (Adic.L R : ℝ) ^ t i) (-0) :=
  (Index.SizeLE.const 1).cast (fun _ => (div_self (pow_pos (Adic.pos_real R) _).ne').symm) (by simp)

variable [HasCross W]

theorem average_contr_formAt_frob_pow (hA : Frames V A) (hx : I.Admissible x) (hs : ∀ i, 0 < s i) (hY : W.LowLattice Y s)
    (hp : Good V p) (mod : I.Moderate fun i => (p i : ℝ) ^ j i) (h : SmallOn V l (fun i => (p i : ℝ) ^ j i * x i) a)
    (hΔ : ∀ k : ℕ, ∀ᶠ i in I.𝒰, Δ i * I.U i ^ k ≤ s i) (hn : I.Modulus n) (ht : t ≤ n) :
    HoldsAtPlacesOverPrimeSequence W V p fun ω => ∀ t' ≤ n, I.SizeLE (fun i => (Adic.L R : ℝ) ^ t i / (Adic.L R : ℝ) ^ t' i) (-a) →
      (W.fibre I ω Δ).Mor (spreadFlag W V A x s fun i => Y i (n i) (t i)) (fun i => ((finrank R O : ℝ) • Y i (n i) (t' i)))
        fun i => Res.map (n i) (contr M (formAt l ((V i).ρ (W.frob (ω i)) ^ j i))) := by
  have hy := (hY.box n t hn ht).toState
  refine Eventually.mono (HasCross.cross hV hA hx hs hn hy (hY.low n t hn ht) hp mod hΔ) fun ω c d t' ht' le => ?_
  have one := one_le_pow hp j
  have pos : ∀ᶠ i in I.𝒰, 0 < (p i : ℝ) ^ j i * s i := one.mono fun i h => mul_pos (one_pos.trans_le h) (hs i)
  have hY' := low_mono hY pos <| (Index.SizeLE.const 1).of_le <| by
    filter_upwards [one, pos] with i h k
    rw [abs_of_pos (div_pos (hs i) k), div_le_one k]
    exact le_mul_of_one_le_left (hs i).le h
  have hA' := frames_frob hV hA d j
  have hx' := hx.toLarge.mul_left one
  have fi := W.generic_finer (W.fibre I ω Δ)
  simpa only [contr_comp] using (fi.mor (average_contr_of_form hV hA' hx' pos hY' h hn ht ht' le)).comp (c d)
    (fi.state (hA.state_spreadFlag hV hx.toLarge (.of_forall hs) hn hy)) (fi.state (hA'.state_spreadFlag hV hx' pos hn hy))
    (fi.state ((hY.box n t' hn ht').toState.smul (Nat.cast_nonneg _)))

theorem covectors (hA : Frames V A) (hx : I.Admissible x) (hs : ∀ i, 0 < s i) (hY : W.LowLattice Y s)
    (hΔ : ∀ k : ℕ, ∀ᶠ i in I.𝒰, Δ i * I.U i ^ k ≤ s i) (hn : I.Modulus n) (ht : t ≤ n) :
    Covectors W V tr (spreadFlag W V A x s fun i => Y i (n i) (t i)) (fun i => Y i (n i) (t i)) (fun _ => .id _) Δ := by
  intro p hp neg
  have neg' : I.Negligible fun i => (p i : ℝ) ^ 1 := neg.pow 1
  refine (average_contr_formAt_frob_pow (j := fun _ => 1) hV hA hx hs hY hp neg'.moderate
    (hV.smallOn (hx.mul_left neg' (one_le_pow hp _))) hΔ hn ht).mono fun ω h => ?_
  simpa only [pow_one, AddMonoidHom.comp_id] using h t ht (size_self t)

omit hV in
theorem small_depth (le : ∀ i, s' i ≤ s i) (pos : ∀ i, 0 < s' i) (k : ℕ) :
    ∀ᶠ i in I.𝒰, s' i / Real.exp √(I.U i) * I.U i ^ k ≤ s i := by
  filter_upwards [I.admissible_exp_sqrt.large k] with i hi
  refine le_trans ?_ (le i)
  rw [div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left hi (pos i).le

variable [Nakayama] [HasShort W]

theorem box_average_ker_down (hA : Frames V A) (hx : I.Admissible x) (hs : ∀ i, 0 < s i) (hY : W.LowLattice Y s)
    (hn : I.Modulus n) (ht : t ≤ n) :
    (W.generic I).Box (spreadFlag W V A x s fun i => Y i (n i) (t i)) fun i => (Res.down R (O ⊗[R] M) (n i) (t i)).ker := by
  have : Nontrivial R := Module.nontrivial R O
  have hy := hY.box n t hn ht
  have ly := hY.low n t hn ht
  have hZ := hA.state_spreadFlag (s := s) hV hx.toLarge (.of_forall hs) hn hy.toState
  refine hZ.box ?_ ?_
  · have r := rk_id_le_of_covectors (Δ := fun i => s i / Real.exp √(I.U i)) (H := fun i => s i * I.U i) hV hn ht
      (.of_forall fun i => div_pos (hs i) (Real.exp_pos _)) (.of_forall fun i => mul_pos (hs i) (I.U_pos i))
      ((I.hasSize_U.mul₀ I.hasSize_exp_sqrt).sizeLE.cast (fun i => by have := hs i; simp only [Pi.div_apply]; field_simp) le_rfl)
      hZ (hA.light_average_of_tame hV hx.toLarge hy.tame (.of_forall hs)) hy
      (ly.light.mono one_pos (.of_forall fun i => by nlinarith [hs i, I.one_le i]))
      (covectors hV hA hx hs hY (small_depth (fun _ => le_rfl) hs) hn ht)
    refine le_trans (le_of_eq ?_) (r.trans (hZ.rk_mono (.of_forall fun i => by simp)))
    rw [hA.rk_average_eq_finrank_mul hV hx.toLarge (.of_forall hs) hn hy.toState, hy.rk_id, lim_index hn ht, lim_index hn ht,
      finrank_tensorProduct]
    push_cast; ring
  · rw [lim_index hn ht, Fibre.pairing_self, finrank_tensorProduct]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have b : I.Bounded fun i => ‖spreadFlag W V A x s (fun i => Y i (n i) (t i)) i‖ ^ 2 / I.U i := by
      simpa [FiniteCoverTheory.Flags.pair_eq] using hZ.normed.bounded_pair hZ.normed
    refine le_of_tendsto_of_tendsto b.tendsto (((bounded_div (hn.mono ht)).tendsto.const_mul _).add_const ε) ?_
    filter_upwards [HasShort.short hV hA hx hs hn ht hy ly ε hε] with i h
    rw [div_le_iff₀ (I.U_pos i)]
    refine h.trans_eq ?_
    have := I.U_pos i
    push_cast; field_simp

theorem mor_id_spreadFlag (hA : Frames V A) (hA' : Frames V A') (hx : I.Admissible x) (hx' : I.Admissible x') (hs : ∀ i, 0 < s i)
    (hs' : ∀ i, 0 < s' i) (std : I.HasSize (s' / s) 0) (hY : W.LowLattice Y s) (hn : I.Modulus n) (ht : t ≤ n) :
    (W.generic I).Mor (spreadFlag W V A' x' s' fun i => Y i (n i) (t i)) (spreadFlag W V A x s fun i => Y i (n i) (t i))
      fun _ => .id _ := by
  have hY' := low_std hY hs' std
  have hy := hY.box n t hn ht
  have pos (i) := lt_min (hs i) (hs' i)
  refine mor_of_covectors (Δ := fun i => min (s i) (s' i) / Real.exp √(I.U i)) (H := fun i => max (s i) (s' i) * I.U i)
    hV hn ht (.of_forall fun i => div_pos (pos i) (Real.exp_pos _))
    (.of_forall fun i => mul_pos (lt_max_of_lt_left (hs i)) (I.U_pos i)) ?_ (box_average_ker_down hV hA' hx' hs' hY' hn ht)
    ((hA'.light_average_of_tame hV hx'.toLarge hy.tame (.of_forall hs')).mono one_pos
      (.of_forall fun i => by nlinarith [le_max_right (s i) (s' i), I.U_pos i])) (box_average_ker_down hV hA hx hs hY hn ht)
    ((hA.light_average_of_tame hV hx.toLarge hy.tame (.of_forall hs)).mono one_pos
      (.of_forall fun i => by nlinarith [le_max_left (s i) (s' i), I.U_pos i])) hy
    ((hY.low n t hn ht).light.mono one_pos (.of_forall fun i => by nlinarith [le_max_left (s i) (s' i), hs i, I.one_le i]))
    (covectors hV hA hx hs hY (small_depth (fun _ => min_le_left _ _) pos) hn ht)
    (covectors hV hA' hx' hs' hY' (small_depth (fun _ => min_le_right _ _) pos) hn ht)
  refine (((Index.HasSize.one.max std).div₀ (Index.HasSize.one.min std)).mul₀
    (I.hasSize_U.mul₀ I.hasSize_exp_sqrt)).sizeLE.cast (fun i => ?_) le_rfl
  have := hs i; have := pos i
  simp only [Pi.div_apply]
  rw [← div_self (hs i).ne', max_div_div_right (hs i).le, min_div_div_right (hs i).le]
  field_simp

theorem same_spreadFlag_indep (hA : Frames V A) (hA' : Frames V A') (hx : I.Admissible x) (hx' : I.Admissible x') (hs : ∀ i, 0 < s i)
    (std : I.HasSize (s' / s) 0) (hY : W.LowLattice Y s) (hn : I.Modulus n) (ht : t ≤ n) :
    (W.generic I).Same (spreadFlag W V A' x' s' fun i => Y i (n i) (t i)) (spreadFlag W V A x s fun i => Y i (n i) (t i)) := by
  obtain ⟨s₁, hs₁, e⟩ : ∃ s₁ : I → ℝ, (∀ i, 0 < s₁ i) ∧ ∀ᶠ i in I.𝒰, s' i = s₁ i :=
    ⟨fun i => if 0 < s' i then s' i else 1, fun i => by dsimp only; split_ifs with h; exacts [h, one_pos],
      std.pos.mono fun i h => by simp [(div_pos_iff_of_pos_right (hs i)).1 h]⟩
  have std₁ : I.HasSize (s₁ / s) 0 := std.congr (e.mono fun i e => by simp [e])
  have hY₁ := low_std hY hs₁ std₁
  refine .trans (.of_eq (e.mono fun i e => by simp only [spreadFlag, e])) ((mor_id_spreadFlag hV hA hA' hx hx' hs hs₁ std₁ hY hn ht).same
    (mor_id_spreadFlag hV hA' hA hx' hx hs₁ hs (std₁.inv₀.cast (by simp) rfl) hY₁ hn ht)
    (box_average_ker_down hV hA' hx' hs₁ hY₁ hn ht).toState (box_average_ker_down hV hA hx hs hY hn ht).toState)

theorem same_tensor (hA : Frames V A) (hx : I.Admissible x) (hs : ∀ i, 0 < s i) (std : I.HasSize (s' / s) 0)
    (hY : W.LowLattice Y s) (hn : I.Modulus n) (ht : t ≤ n) :
    (W.generic I).Same (spreadFlag W V A x s' fun i => Y i (n i) (t i)) fun i => tensor W V s Y i (n i) (t i) := by
  rcases hn.admissible_or with h | h
  · exact same_spreadFlag_indep hV hV.frames hA h hx hs std hY hn ht
  · have z (x) := hV.same_average_zero (.of_forall fun i => ⟨_, (V i).stable_frame⟩) (box_zero (hY.box n t hn ht) ht h) x s
    exact ((same_spreadFlag_indep hV hV.frames hA hx hx hs std hY hn ht).trans (z x)).trans (z _).symm

omit hV in
theorem std_self (hs : ∀ i, 0 < s i) : I.HasSize (s / s) 0 := Index.HasSize.one.cast (fun i => by simp [(hs i).ne']) rfl

theorem same_std (hs : ∀ i, 0 < s i) (hY : W.LowLattice Y s) (hn : I.Modulus n) (ht : t ≤ n) :
    (W.generic I).Same (spreadFlag W V (fun i => (V i).frame) (fun i => Real.exp √(I.U i)) s fun i => Y i (n i) (t i))
      fun i => tensor W V s Y i (n i) (t i) := same_tensor hV hV.frames I.admissible_exp_sqrt hs (std_self hs) hY hn ht

theorem bdd_tensor {M' : Type} [AddCommGroup M'] [Module R M'] [Module.Free R M'] [Module.Finite R M']
    {Y' : I → W.Boxes R M'} {f : I → M →ₗ[R] M'} (hs : ∀ i, 0 < s i) (hY : W.LowLattice Y s) (hY' : W.LowLattice Y' s)
    (h : (W.generic I).Bdd Y Y' f a) : (W.generic I).Bdd (tensor W V s Y) (tensor W V s Y') (fun i => (f i).lTensor O) a :=
  fun n t t' hn ht ht' le => (hV.frames.mor_average_map_lTensor hV I.admissible_exp_sqrt.toLarge (.of_forall hs) hn
    (hY.box n t hn ht).toState (hY'.box n t' hn ht').toState (h n t t' hn ht ht' le)).congr
    (same_std hV hs hY hn ht) (same_std hV hs hY' hn ht')

theorem low_tensor (hs : ∀ i, 0 < s i) (hY : W.LowLattice Y s) : W.LowLattice (tensor W V s Y) s where
  box n t hn ht := (box_average_ker_down hV hV.frames I.admissible_exp_sqrt hs hY hn ht).congr (same_std hV hs hY hn ht)
  smul m a h := (bdd_tensor hV hs hY hY (hY.smul m a h)).of_eq <| .of_forall fun i => by
    ext; simp
  down n n' t hn le ht := (hV.frames.mor_average_down hV I.admissible_exp_sqrt.toLarge (.of_forall hs) hn
    (hY.box n t hn (ht.trans le)).toState (hn.mono le) (hY.box n' t (hn.mono le) ht).toState (hY.down n n' t hn le ht)).congr
    (same_std hV hs hY hn (ht.trans le)) (same_std hV hs hY (hn.mono le) ht)
  low n t hn ht := HeightedPlaceSystem.low_of_light fun m hm => by
    have std : I.HasSize ((fun i => s i / m i / I.U i) / s) 0 :=
      (hm.inv₀.div₀ I.hasSize_U).cast (fun i => by have := (hs i).ne'; simp only [Pi.div_apply]; field_simp) rfl
    exact ((hV.frames.light_average_of_tame hV I.admissible_exp_sqrt.toLarge (hY.box n t hn ht).tame
      (hm.pos.mono fun i h => div_pos (div_pos (hs i) h) (I.U_pos i))).mono one_pos
      (.of_forall fun i => by simp [I.U_ne_zero i])).congr (same_tensor hV hV.frames I.admissible_exp_sqrt hs std hY hn ht)

omit hV in
theorem at_bdd {M' : Type} [AddCommGroup M'] [Module R M'] [Module.Free R M'] [Module.Finite R M']
    {Y' : I → W.Boxes R M'} {f : (I → W.Place) → I → M →ₗ[R] M'}
    (h : ∀ n t t' : I → ℕ, I.Modulus n → t ≤ n → t' ≤ n →
      I.SizeLE (fun i => (Adic.L R : ℝ) ^ t i / (Adic.L R : ℝ) ^ t' i) (-a) → HoldsAtPlacesOverPrimeSequence W V p fun ω =>
      (W.fibre I ω Δ).Mor (fun i => Y i (n i) (t i)) (fun i => Y' i (n i) (t' i)) fun i => Res.map (n i) (f ω i)) :
    HoldsAtPlacesOverPrimeSequence W V p fun ω => (W.fibre I ω Δ).IsLattice Y → (W.fibre I ω Δ).IsLattice Y' → (W.fibre I ω Δ).Bdd Y Y' (f ω) a := by
  have L := Adic.one_lt_real (R := R)
  have key (k q q' : ℚ) : ∀ᶠ ω in I.nearly fun i => W.above (p i), 0 ≤ (q : ℝ) → 0 ≤ (q' : ℝ) → (q : ℝ) ≤ k →
      (q' : ℝ) ≤ k → q + a ≤ q' → DegOne W V ω → (W.fibre I ω Δ).Mor
      (fun i => Y i (I.digits (Adic.L R) k i) (I.digits (Adic.L R) q i))
      (fun i => Y' i (I.digits (Adic.L R) k i) (I.digits (Adic.L R) q' i))
      fun i => Res.map (I.digits (Adic.L R) k i) (f ω i) := by
    simp only [eventually_imp_distrib_left]
    exact fun a b c d e => h _ _ _ (I.modulus_digits L _) (I.digits_mono L c) (I.digits_mono L d)
      (((I.hasSize_digits L a).div (I.hasSize_digits L b)).sizeLE.mono (by linarith))
  filter_upwards [Index.nearly_forall fun k => Index.nearly_forall fun q => Index.nearly_forall (key k q)] with ω h d l l'
  exact Loc.bdd_of_rat l l' fun k q q' a b c e f => h k q q' a b c e f d

theorem mor_of_rank {φ : W.Fibre I} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)]
    [∀ i, Finite (X i)] [∀ i, Finite (X' i)] {y : ∀ i, W.Flag (X i)} {y' : ∀ i, W.Flag (X' i)} {D D' f}
    (h : φ.Box y D) (h' : φ.Box y' D') (m : φ.Mor y (fun i => ((finrank R O : ℝ) • y' i)) f) : φ.Mor y y' f :=
  h.mor_of_smul h' one_pos (rank_pos hV) (by simpa only [GaussianFoundations.Flag.one_smul] using m)

theorem form (hs : ∀ i, 0 < s i) (hY : W.LowLattice Y s) (hp : Good V p) (mod : I.Moderate fun i => (p i : ℝ) ^ j i)
    (hx : I.Admissible x) (h : SmallOn V l (fun i => (p i : ℝ) ^ j i * x i) a) (hΔ : I.Negligible (Δ / s)) :
    HoldsAtPlacesOverPrimeSequence W V p fun ω => (W.fibre I ω Δ).Bdd (tensor W V s Y) Y
      (fun i => contr M (formAt l ((V i).ρ (W.frob (ω i)) ^ j i))) a := by
  obtain ⟨s₁, hs₁, std₁, le₁⟩ := exists_scale hs hΔ
  obtain ⟨s₂, hs₂, std₂, le₂⟩ := exists_scale hs std₁.sizeLE
  have load := W.load_above p (.of_forall hs₁)
  have lat : HoldsAtPlacesOverPrimeSequence W V p _ := .of_nearly
    ((load.isLattice (low_std (low_tensor hV hs hY) hs₁ std₁)).and (load.isLattice (low_std hY hs₁ std₁)))
  refine (lat.and (at_bdd (Δ := s₁) (Y := tensor W V s Y) (Y' := Y) (a := a)
    (f := fun ω i => contr M (formAt l ((V i).ρ (W.frob (ω i)) ^ j i))) fun n t t' hn ht ht' le => ?_)).mono fun ω k =>
    (W.fibre_finer ω 1 zero_le_one (by simpa using le₁ 0)).bdd (k.2 k.1.1 k.1.2)
  exact (lat.and (average_contr_formAt_frob_pow hV hV.frames hx hs₂ (low_std hY hs₂ std₂) hp mod h le₂ hn ht)).mono fun ω k =>
    mor_of_rank hV (k.1.1.box n t hn ht) (k.1.2.box n t' hn ht')
      ((k.2 t' ht' le).congr ((W.generic_finer _).same (same_tensor hV hV.frames hx hs std₂ hY hn ht)) (.refl _))

theorem right (hs : ∀ i, 0 < s i) (hY : W.LowLattice Y s) (hp : Good V p) (neg : I.Negligible fun i => p i)
    (hΔ : I.Negligible (Δ / s)) : HoldsAtPlacesOverPrimeSequence W V p fun ω => (W.fibre I ω Δ).Bdd (tensor W V s Y) (tensor W V s Y)
      (fun i => (LinearMap.mulRight R ((V i).ρ (W.frob (ω i)))).rTensor M) 0 := by
  obtain ⟨s₁, hs₁, std₁, le₁⟩ := exists_scale hs hΔ
  obtain ⟨s₂, hs₂, std₂, le₂⟩ := exists_scale hs std₁.sizeLE
  have hx := I.admissible_exp_sqrt
  have neg' : I.Negligible fun i => (p i : ℝ) ^ 1 := neg.pow 1
  have lat : HoldsAtPlacesOverPrimeSequence W V p _ := .of_nearly ((W.load_above p (.of_forall hs₁)).isLattice (low_std (low_tensor hV hs hY) hs₁ std₁))
  have hZ := low_tensor hV hs hY
  refine (lat.and (at_bdd (Δ := s₁) (Y := tensor W V s Y) (Y' := tensor W V s Y) (a := 0)
    (f := fun ω i => (LinearMap.mulRight R ((V i).ρ (W.frob (ω i)))).rTensor M) fun n t t' hn ht ht' le => ?_)).mono
    fun ω k => (W.fibre_finer ω 1 zero_le_one (by simpa using le₁ 0)).bdd (k.2 k.1 k.1)
  refine Eventually.mono (HasCross.cross (j := fun _ => 1) hV hV.frames hx hs₂ hn (hY.box n t hn ht).toState
    ((low_std hY hs₂ std₂).low n t hn ht) hp neg'.moderate le₂) fun ω c d => ?_
  have fi := W.generic_finer (W.fibre I ω s₁)
  have m := (c d).congr (fi.same (same_tensor hV hV.frames hx hs std₂ hY hn ht))
    (fi.same (same_tensor hV (frames_frob hV hV.frames d _) (hx.mul_left neg' (one_le_pow hp _)) hs
      (((neg'.hasSize (one_le_pow hp _)).mul₀ std₂).cast (fun i => by simp [mul_div_assoc]) rfl) hY hn ht))
  simpa only [pow_one, Res.map_id, AddMonoidHom.id_comp] using (fi.mor (hZ.1.bdd_id n t t' hn ht ht' le)).comp m
    (fi.state (hZ.box n t hn ht).toState) (fi.state (hZ.box n t hn ht).toState) (fi.state (hZ.box n t' hn ht').toState)

theorem core (hs : ∀ i, 0 < s i) (hY : W.LowLattice Y s) : Core W V tr s Y where
  low := low_tensor hV hs hY
  spread e g x s' fr hx std n t hn ht := same_tensor hV ⟨e, fr.mono fun i h => ⟨_, h, rfl⟩⟩ hx hs std hY hn ht
  scale s' std n t hn ht := by
    rcases hn.admissible_or with h | h
    · exact same_tensor hV hV.frames h hs std hY hn ht
    · have z := hV.same_average_zero (.of_forall fun i => ⟨_, (V i).stable_frame⟩) (box_zero (hY.box n t hn ht) ht h)
        fun i => GalRep.win (n i)
      exact (z s').trans (z s).symm
  trace n t t' hn ht ht' le := mor_of_rank hV ((low_tensor hV hs hY).box n t hn ht) (hY.box n t' hn ht')
    ((average_contr_of_form hV hV.frames I.admissible_exp_sqrt.toLarge (.of_forall hs) hY (hV.smallOn I.admissible_exp_sqrt)
      hn ht ht' le).congr (same_std hV hs hY hn ht) (.refl _))
  form _ _ _ _ _ _ hp mod hx _ h hΔ := form hV hs hY hp mod hx h hΔ
  right _ _ := right hV hs hY
  mor_of_frame Y' D n t f e v Δ box low hn ht std fr good neg h := by
    have := box.finite
    obtain ⟨s₂, hs₂, std₂, le₂⟩ := exists_scale hs std.sizeLE
    have hZ := low_tensor hV hs hY
    refine mor_of_primes hV hn ht e v hs std box low (hZ.box n t hn ht) (hZ.low n t hn ht) (hY.box n t hn ht)
      (hY.low n t hn ht) fr good neg (fun p hp np => ?_) h
    exact (covectors hV hV.frames I.admissible_exp_sqrt hs₂ (low_std hY hs₂ std₂) le₂ hn ht p hp np).mono fun ω m =>
      m.congr ((W.generic_finer _).same (same_tensor hV hV.frames I.admissible_exp_sqrt hs std₂ hY hn ht)) (.refl _)
  map hY' := bdd_tensor hV hs hY hY'

end Steps

instance hasCore [Chebotarev] [HeightAverageLaws] [StateTheory] [ElementFunctorNoiseTheory] [Nakayama] {W : HeightedPlaceSystem} [HasCross W] [HasShort W] :
    HasCore W where
  core hV hs hY := have := hV.free; have := hV.finite; have := hV.nontrivial; Steps.core hV hs hY

end ShtukaTheory.Shtuka
