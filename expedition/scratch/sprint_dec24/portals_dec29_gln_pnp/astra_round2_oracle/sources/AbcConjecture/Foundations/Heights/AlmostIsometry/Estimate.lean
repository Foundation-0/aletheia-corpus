module

public import AbcConjecture.Foundations.Heights.LimitSpace.Locality
public import AbcConjecture.Foundations.Heights.AlmostIsometry.Variables

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights.AlmostIsometry
open Regime LimData

variable {R : Regime} (W : LimData R) {σ : Type} [Fintype σ]

def only [DecidableEq σ] (n : ℕ) (t : ℝ≥0) (α : σ) (p : σ × Fin n) : ℝ≥0 := if p.1 = α then top n t p.2 else 0

theorem K_only [DecidableEq σ] {Z : σ → IntVariableSeq} (h : Fam R Z) (t : ℝ≥0) (α : σ) :
    W.K Z (only R.n t α) = W.ζ t (Z α) := W.K_single h α (top R.n t)

theorem ζ_mem {Z : σ → IntVariableSeq} (h : Fam R Z) (t : ℝ≥0) (α : σ) : W.ζ t (Z α) ∈ Set.range (W.K Z) := by
  classical
  exact ⟨_, K_only W h t α⟩

theorem inner_zeta_eq_zero_of_ne {Z : σ → IntVariableSeq} (h : Fam R Z) {α γ : σ} (hne : α ≠ γ) (s t : ℝ≥0) :
    ip (W.ζ s (Z α)) (W.ζ t (Z γ)) = 0 := by
  classical
  rw [← K_only W h, ← K_only W h, W.inner_cone_cone h]
  refine Finset.sum_eq_zero fun δ _ => ?_
  by_cases hδ : δ = α
  · simp [only, hδ, hne]
  · simp [only, hδ]

theorem K_top_pair {X Y : IntVariableSeq} (h : Fam R ![X, Y]) (t : ℝ≥0) :
    W.K ![X, Y] (fun p => top R.n t p.2) = W.ζ t X ⊞ W.ζ t Y := W.K_pair h _

theorem update_shear (X V : IntVariableSeq) (β : IntegerSeq) :
    Function.update ![X, V] 0 (β • ![X, V] 0 + (1 : IntegerSeq) • ![X, V] 1) = ![V + β • X, V] := by
  funext a
  fin_cases a
  · simp [add_comm]
  · simp

theorem fam_shear {X V : IntVariableSeq} (h : Fam R ![X, V]) {β : IntegerSeq} (hβ : R.Exp β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) {z} (hs : R.HasSize (V + β • X) z) : Fam R ![V + β • X, V] := by
  rw [← update_shear]
  exact h.shear zero_ne_one hβ h0 ⟨z, by simpa [add_comm] using hs⟩

theorem ζ_shear {X V : IntVariableSeq} (h : Fam R ![X, V]) {β : IntegerSeq} (hβ : R.Exp β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) {z} (hs : R.HasSize (V + β • X) z) (t : ℝ≥0) :
    (W.ζ t (V + β • X) ⊞ W.ζ t V : W.X) = W.ζ t X ⊞ W.ζ t V := by
  rw [← K_top_pair W h, ← K_top_pair W (fam_shear h hβ h0 hs), ← update_shear]
  exact W.K_shear _ 0 1 β 1 _ zero_ne_one h.1 h.2 hβ (exp_const 1) h0 ⟨z, by simpa [add_comm] using hs⟩
    fun _ => le_rfl

theorem crossDefect_smul₂ {𝔭 : LimitPlaceIndex} (h𝔭 : 𝔭.IsAdmissiblePlace R) (t : ℝ≥0) (z x : W.X) : W.cd 𝔭 (t • z) x = t * W.cd 𝔭 z x := by
  rw [cd, cd, W.b_smul _ _ _ _ h𝔭, BoxCone.cone_inner_smul_right, mul_sub]

theorem dist_nu_box_sq_of_le {𝔭 : LimitPlaceIndex} (h𝔭 : 𝔭.IsAdmissiblePlace R) {x' x'' ω : W.X} (h : ip x' ω ≤ ip x'' ω) {δ : ℝ}
    (hδ : dist (W.ν 𝔭 x') (W.ν 𝔭 x'') ≤ δ) :
    dist (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) ^ 2 ≤ 8 * δ * nrm ω + 4 * δ ^ 2 + 8 * W.cd 𝔭 ω x' := by
  refine (W.dist_nu_box_sq_le h𝔭 x' x'' ω h).trans ?_
  gcongr

structure IsoData (R : Regime) (𝔭 : LimitPlaceIndex) (r : ℕ) (z : ℕ → ℕ → ℝ) (X L Y : IntVariableSeq) (zX zL : ℕ → ℝ) (β : IntegerSeq) : Prop where
  sizeX : R.HasSize X zX
  sizeL : R.HasSize L zL
  locY : ∀ i, Loc (Y i)
  exp : R.Exp β
  ne : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0
  form : R.AlmostEqual L (β • X + (𝔭.mult ^ r) • Y)
  below : R.Below Y fun i => Real.exp (z r i) / R.J i
  big : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |β i| * Real.exp (zX i) ≤ Real.exp (z 0 i)

variable {𝔭 : LimitPlaceIndex} {𝔖 : Set (ℕ → ℝ)} {r : ℕ} {z : ℕ → ℕ → ℝ} {X L Y V : IntVariableSeq} {zX zL : ℕ → ℝ} {β : IntegerSeq}

theorem IsoData.loc (d : IsoData R 𝔭 r z X L Y zX zL β) (α i) : Loc (![X, L, Y] α i) := by
  fin_cases α
  exacts [d.sizeX.1 () i, d.sizeL.1 () i, d.locY i]

theorem IsoData.size_shift (d : IsoData R 𝔭 r z X L Y zX zL β) (hV : R.HasSize V (z 0))
    (hi : R.NearlyIndependent V ![X, L, Y]) : R.HasSize (V + β • X) (z 0) ∧ R.NearlyIndependent (V + β • X) ![X, L, Y] := by
  refine add_smul_member hV d.loc hi β 0 (below_smul d.sizeX.below ?_)
  filter_upwards [d.big, ShearDivision.eventually_J_pos] with i hi hJ
  rw [le_div_iff₀ hJ]
  push_cast at hi
  linarith

theorem IsoData.add_almostEq (d : IsoData R 𝔭 r z X L Y zX zL β) (V : IntVariableSeq) :
    R.AlmostEqual (V + L) (V + β • X + (𝔭.mult ^ r) • Y) := by
  rw [add_assoc]
  exact almostEq_add_left V d.form

theorem IsoData.size_sum (d : IsoData R 𝔭 r z X L Y zX zL β) (hl : W.Ladder 𝔭 𝔖 r z) (hV : R.HasSize V (z 0))
    (hi : R.NearlyIndependent V ![X, L, Y]) : R.HasSize (V + β • X + (𝔭.mult ^ r) • Y) (z 0) := by
  obtain ⟨hW, hi'⟩ := d.size_shift hV hi
  refine (add_smul_member hW d.loc hi' _ 2 (below_smul d.below ?_)).1
  filter_upwards [pow_mul_exp_le (mult_nonneg 𝔭) fun α hα => (hl.2 α hα).2, ShearDivision.eventually_J_pos] with i hi hJ
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hi hJ.le

theorem IsoData.step (d : IsoData R 𝔭 r z X L Y zX zL β) (h𝔭 : 𝔭.IsAdmissiblePlace R) (hc : W.SClean 𝔭 𝔖)
    (hl : W.Ladder 𝔭 𝔖 r z) (hV : R.HasSize V (z 0)) (hi : R.NearlyIndependent V ![X, L, Y]) :
    dist (W.ν 𝔭 (W.ζ r X ⊞ W.ζ r V)) (W.ν 𝔭 (W.ζ r L ⊞ W.ζ r V)) ^ 2 ≤
      (32 * R.n * r + 64 * R.n ^ 2) * W.z2 + 8 * r * W.cd 𝔭 (W.ζ 1 V) (W.ζ r (V + β • X)) := by
  obtain ⟨hW, hi'⟩ := d.size_shift hV hi
  have hsum := d.size_sum W hl hV hi
  have lVL : ∀ i, Loc ((V + L) i) := fun i => ((hV.1 () i).pair (d.sizeL.1 () i)).comp fun c => c.1 + c.2
  have hVL : R.HasSize (V + (1 : IntegerSeq) • L) (z 0) := by
    rw [one_smul]
    exact hasSize_of_almostEq hsum lVL (d.add_almostEq V).symm
  have h1 : ∀ᶠ i in (R.U : Filter ℕ), (1 : IntegerSeq) i ≠ 0 := Eventually.of_forall fun _ => one_ne_zero
  have fX : Fam R ![X, V] := .of_config (config_swap (config_member hV d.loc hi 0 d.sizeX))
  have fL : Fam R ![L, V] := .of_config (config_swap (config_member hV d.loc hi 1 d.sizeL))
  have h5 := W.locality h𝔭 hc hl hW d.locY (negligible_pair_of_family (hW.1 ()) d.loc hi' 2) d.below
  have e : W.ζ r (V + β • X + (𝔭.mult ^ r) • Y) = W.ζ r (V + (1 : IntegerSeq) • L) := by
    rw [one_smul]
    exact W.K_almostEq _ _ _ (fun _ => ⟨_, hsum⟩) (fun _ => lVL) fun _ => (d.add_almostEq V).symm
  rw [e] at h5
  have p₁ : ip (W.ζ r (V + β • X)) (W.ζ r V) = 0 := inner_zeta_eq_zero_of_ne W (fam_shear fX d.exp d.ne hW) zero_ne_one r r
  have p₂ : ip (W.ζ r (V + (1 : IntegerSeq) • L)) (W.ζ r V) = 0 :=
    inner_zeta_eq_zero_of_ne W (fam_shear fL (exp_const 1) h1 hVL) zero_ne_one r r
  have h4 := dist_nu_box_sq_of_le W h𝔭 (p₁.trans p₂.symm).le h5
  rw [ζ_shear W fX d.exp d.ne hW, ζ_shear W fL (β := 1) (exp_const 1) h1 hVL, W.nrm_ζ hV] at h4
  refine h4.trans_eq ?_
  have hz : √W.z2 ^ 2 = W.z2 := Real.sq_sqrt (mul_nonneg R.n.cast_nonneg W.κ_pos.le)
  rw [W.ζ_smul hV r, crossDefect_smul₂ W h𝔭, NNReal.coe_natCast]
  linear_combination (32 * R.n * r + 64 * R.n ^ 2) * hz

theorem crossDefect_eq_of_jointLaw (h𝔭 : 𝔭.IsAdmissiblePlace R) {V' : IntVariableSeq} {v} (h : R.Config ![V, X] ![v, zX]) (h' : R.Config ![V', X] ![v, zX])
    (hs : R.HasSize (V + β • X) v) (t : ℝ≥0) :
    W.cd 𝔭 (W.ζ 1 V') (W.ζ t (V' + β • X)) = W.cd 𝔭 (W.ζ 1 V) (W.ζ t (V + β • X)) := by
  obtain ⟨g, hg⟩ := W.inv h.1 h'.1 (h.sameLaw h')
  have e₁ : g • W.ζ 1 V = W.ζ 1 V' := hg (fun (_ : Unit) _ x => x 0) (fun _ => ⟨v, h.hasSize 0⟩) _
  have e₂ : g • W.ζ t (V + β • X) = W.ζ t (V' + β • X) :=
    hg (fun (_ : Unit) i x => x 0 + β i * x 1) (fun _ => ⟨v, hs⟩) _
  rw [← e₁, ← e₂, W.crossDefect_smul h𝔭]

theorem cancel_copies (h𝔭 : 𝔭.IsAdmissiblePlace R) (hc : W.SClean 𝔭 𝔖) (hX : R.HasSize X zX) (hL : R.HasSize L zL)
    (hX' : zX ∈ 𝔖) (hL' : zL ∈ 𝔖) (hY : ∀ i, Loc (Y i)) {v} (hv : R.IsSize v) (hv' : v ∈ 𝔖) (t : ℝ≥0) {e : ℝ}
    (h : ∀ V, R.HasSize V v → R.NearlyIndependent V ![X, L, Y] →
      dist (W.ν 𝔭 (W.ζ t X ⊞ W.ζ t V)) (W.ν 𝔭 (W.ζ t L ⊞ W.ζ t V)) ≤ e) :
    dist (W.ν 𝔭 (W.ζ t X)) (W.ν 𝔭 (W.ζ t L)) ≤ e := by
  have l : ∀ α i, Loc (![X, L, Y] α i) := fun α i => by
    fin_cases α
    exacts [hX.1 () i, hL.1 () i, hY i]
  refine W.cancel_K h𝔭 _ _ e (t * √W.z2) fun m => ?_
  obtain ⟨V, hV, hi, hconf⟩ := fresh_config l (w := fun _ : Fin m => v) fun _ => hv
  have cX : R.Config (Sum.elim (fun _ : Unit => X) V) _ := hconf (fun _ _ x => x 0) _ hX
  have cL : R.Config (Sum.elim (fun _ : Unit => L) V) _ := hconf (fun _ _ x => x 1) _ hL
  have fX := Fam.of_config cX
  have fL := Fam.of_config cL
  refine ⟨Unit ⊕ Fin m, inferInstance, _, _, only R.n t (.inl ()), only R.n t (.inl ()),
    fun l => only R.n t (.inr l), fun l => only R.n t (.inr l), fX, fL,
    hc _ _ cX (by rintro (_ | _) <;> assumption), hc _ _ cL (by rintro (_ | _) <;> assumption),
    K_only W fX t _, K_only W fL t _, fun k => ?_, fun k => ?_, fun k k' hk => ?_, fun k => ?_⟩
  · rw [K_only W fX, K_only W fL]
    rfl
  · rw [K_only W fX]
    exact (W.nrm_ζ (hV.hasSize k) t).le
  · simp only [K_only W fX]
    exact inner_zeta_eq_zero_of_ne W fX (Sum.inr_injective.ne hk) t t
  · rw [W.K_add fX, W.K_add fL, K_only W fX, K_only W fX, K_only W fL, K_only W fL]
    exact h (V k) (hV.hasSize k) (nInd_of_indepFun (hV.1 k) l fun i =>
      (hi i).comp (measurable_pi_apply k) measurable_id)

end AbcFoundations.Heights.AlmostIsometry
