module

public import AbcConjecture.Foundations.WittJets.LiouvillePoints.Locality
public import AbcConjecture.Foundations.WittJets.Definitions.LimitStructures
public import AbcConjecture.Foundations.Heights.ShearWords.InvariantShears
import AbcConjecture.Foundations.Heights.AlmostIsometry.Variables
import AbcConjecture.Foundations.Heights.PairSizes.Shear

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AbcFoundations.WittJets.BlockFrames
open Heights Heights.Regime

section Frames
variable {n : ℕ}

theorem fr_zero (Z : BlockName₂ n → IntVariableSeq) : fr (0 : Pt IntegerSeq) Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [fr]

def frS (s : Finset (Blk n)) (y : Pt IntegerSeq) (Z : BlockName₂ n → IntVariableSeq) : BlockName₂ n → IntVariableSeq
  | (β, false) => if β ∈ s then Z (β, false) + y β.l • Z (β, true) else Z (β, false)
  | (β, true) => Z (β, true)

theorem partialFrame_empty (y : Pt IntegerSeq) (Z : BlockName₂ n → IntVariableSeq) : frS ∅ y Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [frS]

theorem partialFrame_univ (y : Pt IntegerSeq) (Z : BlockName₂ n → IntVariableSeq) : frS Finset.univ y Z = fr y Z := by
  funext ⟨β, b⟩
  cases b <;> simp [frS, fr]

theorem partialFrame_insert {s : Finset (Blk n)} {β : Blk n} (hβ : β ∉ s) (y : Pt IntegerSeq) (Z : BlockName₂ n → IntVariableSeq) :
    frS (insert β s) y Z = ShearWords.shear (β, false) (β, true) (y β.l) (frS s y Z) := by
  funext ⟨γ, b⟩
  cases b
  · by_cases hγ : γ = β
    · simp [frS, ShearWords.shear, hγ, hβ]
    · simp [frS, ShearWords.shear, hγ]
  · simp [frS, ShearWords.shear]

theorem fr_induction {P : (BlockName₂ n → IntVariableSeq) → Prop} {y : Pt IntegerSeq} {Z : BlockName₂ n → IntVariableSeq} (base : P Z)
    (step : ∀ V β, P V → P (ShearWords.shear (β, false) (β, true) (y β.l) V)) : P (fr y Z) := by
  rw [← partialFrame_univ]
  induction (Finset.univ : Finset (Blk n)) using Finset.induction_on with
  | empty => rwa [partialFrame_empty]
  | insert β s hβ ih => exact partialFrame_insert hβ y Z ▸ step _ β ih

def frHom {A : Type} [CommRing A] (y : Pt A) : (BlockName₂ n → A) →+ (BlockName₂ n → A) where
  toFun := fr y
  map_zero' := by
    funext ⟨β, b⟩
    cases b <;> simp [fr]
  map_add' v w := by
    funext ⟨β, b⟩
    cases b
    · simp only [fr, Pi.add_apply, smul_eq_mul]
      ring
    · rfl

theorem frHom_surjective {A : Type} [CommRing A] (y : Pt A) : Function.Surjective (frHom (n := n) y) := fun v =>
  ⟨fr (-y) v, by
    funext ⟨β, b⟩
    cases b <;> simp [frHom, fr]⟩

end Frames

section Weights
variable {n : ℕ}

theorem l_eq_six {β : Blk n} : β.l = 6 ↔ β = none := by
  rcases β with _ | ⟨l, j⟩
  · simp [Blk.l]
  · simpa [Blk.l] using (Fin.castSucc_lt_last l).ne

theorem j_lt (hn : 0 < n) (β : Blk n) : β.j < n := by
  rcases β with _ | ⟨l, j⟩
  exacts [hn, j.2]

def ord (hn : 0 < n) (β : Blk n) : Fin n := ⟨β.j, j_lt hn β⟩

def pick (s t : Blk n → ℝ≥0) (α : BlockName₂ n) : ℝ≥0 := if α.2 then t α.1 else s α.1

theorem wt_eq_ordWt (hn : 0 < n) (s t : Blk n → ℝ≥0) : wt s t = ordWt (fun α => ord hn α.1) (pick s t) := by
  funext q
  simp [wt, ordWt, sing, ord, pick, Fin.ext_iff]

theorem wt_false (hn : 0 < n) (s t : Blk n → ℝ≥0) (β : Blk n) (j : Fin n) :
    wt s t ((β, false), j) = sing (ord hn β) (s β) j := by
  simp [wt_eq_ordWt hn, ordWt, pick]

theorem wt_true (hn : 0 < n) (s t : Blk n → ℝ≥0) (β : Blk n) (j : Fin n) :
    wt s t ((β, true), j) = sing (ord hn β) (t β) j := by
  simp [wt_eq_ordWt hn, ordWt, pick]

theorem wt_add (s s' t t' : Blk n → ℝ≥0) : wt (s + s') (t + t') = wt s t + wt s' t' := by
  funext q
  simp only [wt, Pi.add_apply]
  split_ifs <;> simp

theorem wt_smul (ξ : ℝ≥0) (s t : Blk n → ℝ≥0) : wt (ξ • s) (ξ • t) = ξ • wt s t := by
  funext q
  simp only [wt, Pi.smul_apply]
  split_ifs <;> simp

theorem wt_eq_zero (hn : 0 < n) {s t : Blk n → ℝ≥0} : wt s t = 0 ↔ s = 0 ∧ t = 0 := by
  refine ⟨fun h => ⟨funext fun β => ?_, funext fun β => ?_⟩, ?_⟩
  · simpa [wt_false hn, sing] using congrFun h ((β, false), ord hn β)
  · simpa [wt_true hn, sing] using congrFun h ((β, true), ord hn β)
  · rintro ⟨rfl, rfl⟩
    funext q
    simp [wt]

theorem wt_six (hn : 0 < n) {s : Blk n → ℝ≥0} (hs : ∀ β, s β = if Blk.l β = 6 then 1 else 0) :
    wt s 0 = fun p => if p.1 = (none, false) then sing (ord hn none) 1 p.2 else 0 := by
  funext ⟨⟨β, b⟩, j⟩
  cases b
  · by_cases hβ : β = none <;> simp [wt_false hn, hs, l_eq_six, hβ, sing]
  · simp [wt]

end Weights

theorem K_eq_zero {R : Regime} (W : LimData R) {σ : Type} [Fintype σ] {Z : σ → IntVariableSeq} (h : LimData.Fam R Z)
    {a : σ × Fin R.n → ℝ≥0} (e : W.K Z a = 0) : a = 0 := by
  have sum := W.inner_cone_cone h a a
  rw [e, BoxCone.cone_inner_zero_right, eq_comm] at sum
  have κ := W.κ_pos
  funext ⟨α, j⟩
  have h₁ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 sum α (Finset.mem_univ _)
  have h₂ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 h₁ j (Finset.mem_univ _)
  have h₃ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 h₂ j (Finset.mem_univ _)
  have h₄ := (mul_eq_zero.1 h₃).resolve_right (by positivity)
  simpa using h₄

variable {R : Regime}

theorem tendsto_logScaleSq : Tendsto (fun i => R.LogScaleSq i / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp tendsto_J

theorem tendsto_mul_J (t : ℝ) : Tendsto (fun i => t * R.J i / R.J i) (R.U : Filter ℕ) (𝓝 t) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_J.eventually_gt_atTop 0] with i hJ
  rw [mul_div_cancel_right₀ _ hJ.ne']

theorem isSize_logScaleSq : R.IsSize R.LogScaleSq ∧ R.sz R.LogScaleSq = 0 :=
  isSize_of_tendsto (Eventually.of_forall fun _ => le_rfl) two_pos tendsto_logScaleSq

theorem isSize_mul_J {t : ℝ} (h0 : 0 < t) (h2 : t < 2) :
    R.IsSize (fun i => t * R.J i) ∧ R.sz (fun i => t * R.J i) = t := by
  refine isSize_of_tendsto ?_ h2 (tendsto_mul_J t)
  filter_upwards [tendsto_logScaleSq.eventually_le_const h0, tendsto_J.eventually_gt_atTop 0] with i hi hJ
  rwa [div_le_iff₀ hJ] at hi

theorem tendsto_posLog_div {u : IntegerSeq} (h : R.Exp u) : Tendsto (fun i => Real.log (max 1 |(u i : ℝ)|) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.sz fun i => Real.log (max 1 |(u i : ℝ)|))) := by
  have e : ∀ i, Real.log (max 1 |(u i : ℝ)|) = Real.log ((u i).natAbs : ℕ) := fun i => by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rcases (u i).natAbs.eq_zero_or_pos with h0 | h0
    · simp [h0]
    · rw [max_eq_right (by exact_mod_cast h0)]
  simp only [e]
  obtain ⟨C, hC⟩ := h
  exact (Exp.tendsto_log ⟨C, hC.mono fun i hi => by simpa using hi⟩).1

theorem tendsto_posLog_const_div (c : ℤ) :
    Tendsto (fun i => Real.log (max 1 |(c : ℝ)|) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_J

theorem mul_exp_logScaleSq_le {u : IntegerSeq} {r t : ℝ}
    (h : Tendsto (fun i => Real.log (max 1 |(u i : ℝ)|) / R.J i) (R.U : Filter ℕ) (𝓝 r)) (ht : r < t) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (R.LogScaleSq i) ≤ Real.exp (t * R.J i) := by
  have lim := (PairSizes.tendsto_log_J.add h).add tendsto_logScaleSq
  rw [zero_add, add_zero] at lim
  filter_upwards [lim.eventually_le_const ht, tendsto_J.eventually_gt_atTop 0] with i hi hJ
  rw [← add_div, ← add_div, div_le_iff₀ hJ] at hi
  refine le_trans ?_ (Real.exp_le_exp.2 hi)
  rw [Real.exp_add, Real.exp_add, Real.exp_log hJ, Real.exp_log (one_pos.trans_le (le_max_left _ _))]
  gcongr
  exact le_max_right _ _

theorem small_smul {X : IntVariableSeq} (h : R.HasSize X R.LogScaleSq) (c : ℤ) : R.Small ((c : IntegerSeq) • X) := fun ε hε => by
  refine ShearWords.below_smul h.below _ ?_
  filter_upwards [mul_exp_logScaleSq_le (u := c) (tendsto_posLog_const_div c) hε, tendsto_J.eventually_ge_atTop 1] with i hi hJ
  refine le_trans ?_ hi
  rw [mul_assoc]
  exact le_mul_of_one_le_left (by positivity) hJ

theorem negl_pair_smul_prod_of_config {σ : Type} [Fintype σ] {Z : σ → IntVariableSeq} {z} (h : R.Config Z z) {α γ : σ} (hne : γ ≠ α)
    (u : IntegerSeq) : R.IsNegligible₂ fun i => tv (UniformNameMeasure.map fun ω => (Z α i ω, (u • Z γ) i ω))
      ((UniformNameMeasure.map (Z α i)).prod (UniformNameMeasure.map ((u • Z γ) i))) :=
  AlmostIsometry.negligible_pair_of_family (V := fun _ : Unit => u • Z γ) (h.1 α) (fun _ i => (h.1 γ i).comp (u i * ·))
    ((h.nInd α (fun _ : Unit => γ) fun _ => hne).comp (h.1 α) (fun _ => h.1 γ) fun _ i x => u i * x ()) ()

end AbcFoundations.WittJets.BlockFrames
