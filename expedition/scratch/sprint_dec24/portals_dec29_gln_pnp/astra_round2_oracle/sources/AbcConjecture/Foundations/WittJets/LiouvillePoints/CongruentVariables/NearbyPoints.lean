module

public import AbcConjecture.Foundations.WittJets.LiouvillePoints.Locality
public import AbcConjecture.Foundations.Heights.LimitSpace.CongruentVariables
public import AbcConjecture.Foundations.Heights.AlmostIsometry.Estimate

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights.FreshCopies
open Regime LimData AlmostIsometry

variable {R : Regime} (W : LimData R) {σ : Type} [Fintype σ] (o : Fin R.n)

def singleOrderWeight [DecidableEq σ] {n : ℕ} (o : Fin n) (t : ℝ≥0) (α : σ) (p : σ × Fin n) : ℝ≥0 :=
  if p.1 = α then sing o t p.2 else 0

theorem K_singleOrderWeight [DecidableEq σ] {Z : σ → IntVariableSeq} (h : Fam R Z) (t : ℝ≥0) (α : σ) :
    W.K Z (singleOrderWeight o t α) = W.ζo o t (Z α) := W.K_single h α (sing o t)

theorem inner_orderClass_eq_zero_of_ne {Z : σ → IntVariableSeq} (h : Fam R Z) {α γ : σ} (hne : α ≠ γ) (s t : ℝ≥0) :
    ip (W.ζo o s (Z α)) (W.ζo o t (Z γ)) = 0 := by
  classical
  rw [← K_singleOrderWeight W o h, ← K_singleOrderWeight W o h, W.inner_cone_cone h]
  refine Finset.sum_eq_zero fun δ _ => ?_
  by_cases hδ : δ = α
  · simp [singleOrderWeight, hδ, hne]
  · simp [singleOrderWeight, hδ]

theorem K_sing_pair {X Y : IntVariableSeq} (h : Fam R ![X, Y]) (t : ℝ≥0) :
    W.K ![X, Y] (fun p => sing o t p.2) = W.ζo o t X ⊞ W.ζo o t Y := W.K_pair h _

theorem ζo_shear {X V : IntVariableSeq} (h : Fam R ![X, V]) {z} (hs : R.HasSize (V + (1 : IntegerSeq) • X) z) (t : ℝ≥0) :
    (W.ζo o t (V + (1 : IntegerSeq) • X) ⊞ W.ζo o t V : W.X) = W.ζo o t X ⊞ W.ζo o t V := by
  have h1 : ∀ᶠ i in (R.U : Filter ℕ), (1 : IntegerSeq) i ≠ 0 := Eventually.of_forall fun _ => one_ne_zero
  rw [← K_sing_pair W o h, ← K_sing_pair W o (fam_shear h (β := 1) (exp_const 1) h1 hs), ← update_shear]
  exact W.K_shear _ 0 1 1 1 _ zero_ne_one h.1 h.2 (exp_const 1) (exp_const 1) h1
    ⟨z, by simpa [add_comm] using hs⟩ fun _ => le_rfl

theorem z2_nonneg : 0 ≤ W.z2 := mul_nonneg R.n.cast_nonneg W.κ_pos.le

variable {𝔭 : LimitPlaceIndex} {𝔖 : Set (ℕ → ℝ)} {r : ℕ} {z : ℕ → ℕ → ℝ} {X L Y V : IntVariableSeq} {zX zL : ℕ → ℝ}

theorem iso_step (d : IsoData R 𝔭 r z X L Y zX zL 1) (h𝔭 : 𝔭.IsAdmissiblePlace R) (hc : W.SClean 𝔭 𝔖)
    (hl : W.Ladder 𝔭 𝔖 r z) (hV : R.HasSize V (z 0)) (hi : R.NearlyIndependent V ![X, L, Y])
    (hcd : W.cd 𝔭 (W.ζo o r V) (W.ζo o r (V + (1 : IntegerSeq) • X)) = 0) :
    dist (W.ν 𝔭 (W.ζo o r X ⊞ W.ζo o r V)) (W.ν 𝔭 (W.ζo o r L ⊞ W.ζo o r V)) ^ 2 ≤
      (32 * R.n * r + 64 * R.n ^ 2) * W.z2 := by
  obtain ⟨hW, hi'⟩ := d.size_shift hV hi
  have hsum := d.size_sum W hl hV hi
  have lVL : ∀ i, Loc ((V + L) i) := fun i => ((hV.1 () i).pair (d.sizeL.1 () i)).comp fun c => c.1 + c.2
  have hVL : R.HasSize (V + (1 : IntegerSeq) • L) (z 0) := by
    rw [one_smul]
    exact hasSize_of_almostEq hsum lVL (d.add_almostEq V).symm
  have fX : Fam R ![X, V] := .of_config (config_swap (config_member hV d.loc hi 0 d.sizeX))
  have fL : Fam R ![L, V] := .of_config (config_swap (config_member hV d.loc hi 1 d.sizeL))
  have h5 := W.dist_nu_shear_ord (o := o) h𝔭 hc hl hW d.locY (negligible_pair_of_family (hW.1 ()) d.loc hi' 2) d.below
  have e : W.ζo o r (V + (1 : IntegerSeq) • X + (𝔭.mult ^ r) • Y) = W.ζo o r (V + (1 : IntegerSeq) • L) := by
    rw [one_smul IntegerSeq L]
    exact W.K_almostEq _ _ _ (fun _ => ⟨_, hsum⟩) (fun _ => lVL) fun _ => (d.add_almostEq V).symm
  rw [e] at h5
  have h5' := h5.trans (show 4 * ((o : ℕ) : ℝ) * √W.z2 ≤ 4 * R.n * √W.z2 by gcongr; exact o.2.le)
  have p₁ : ip (W.ζo o r (V + (1 : IntegerSeq) • X)) (W.ζo o r V) = 0 :=
    inner_orderClass_eq_zero_of_ne W o (fam_shear fX d.exp d.ne hW) zero_ne_one r r
  have p₂ : ip (W.ζo o r (V + (1 : IntegerSeq) • L)) (W.ζo o r V) = 0 :=
    inner_orderClass_eq_zero_of_ne W o (fam_shear fL d.exp d.ne hVL) zero_ne_one r r
  have h4 := dist_nu_box_sq_of_le W h𝔭 (p₁.trans p₂.symm).le h5'
  rw [ζo_shear W o fX hW, ζo_shear W o fL hVL, hcd] at h4
  have hn : nrm (W.ζo o r V) ≤ r * √W.z2 := W.nrm_ζo_le hV r
  have hz : √W.z2 ^ 2 = W.z2 := Real.sq_sqrt (z2_nonneg W)
  refine h4.trans (le_trans (b := 8 * (4 * R.n * √W.z2) * (r * √W.z2) + 4 * (4 * R.n * √W.z2) ^ 2 + 8 * 0)
    (by gcongr) (le_of_eq ?_))
  linear_combination (32 * R.n * r + 64 * R.n ^ 2) * hz

theorem cancel_copiesO (h𝔭 : 𝔭.IsAdmissiblePlace R) (hc : W.SClean 𝔭 𝔖) (hX : R.HasSize X zX) (hL : R.HasSize L zL)
    (hX' : zX ∈ 𝔖) (hL' : zL ∈ 𝔖) (hY : ∀ i, Loc (Y i)) {v} (hv : R.IsSize v) (hv' : v ∈ 𝔖) (t : ℝ≥0) {e : ℝ}
    (h : ∀ V, R.HasSize V v → R.NearlyIndependent V ![X, L, Y] →
      dist (W.ν 𝔭 (W.ζo o t X ⊞ W.ζo o t V)) (W.ν 𝔭 (W.ζo o t L ⊞ W.ζo o t V)) ≤ e) :
    dist (W.ν 𝔭 (W.ζo o t X)) (W.ν 𝔭 (W.ζo o t L)) ≤ e := by
  have l : ∀ α i, Loc (![X, L, Y] α i) := fun α i => by
    fin_cases α
    exacts [hX.1 () i, hL.1 () i, hY i]
  refine W.cancel_K h𝔭 _ _ e (t * √W.z2) fun m => ?_
  obtain ⟨V, hV, hi, hconf⟩ := fresh_config l (w := fun _ : Fin m => v) fun _ => hv
  have cX : R.Config (Sum.elim (fun _ : Unit => X) V) _ := hconf (fun _ _ x => x 0) _ hX
  have cL : R.Config (Sum.elim (fun _ : Unit => L) V) _ := hconf (fun _ _ x => x 1) _ hL
  have fX := Fam.of_config cX
  have fL := Fam.of_config cL
  refine ⟨Unit ⊕ Fin m, inferInstance, _, _, singleOrderWeight o t (.inl ()), singleOrderWeight o t (.inl ()),
    fun l => singleOrderWeight o t (.inr l), fun l => singleOrderWeight o t (.inr l), fX, fL,
    hc _ _ cX (by rintro (_ | _) <;> assumption), hc _ _ cL (by rintro (_ | _) <;> assumption),
    K_singleOrderWeight W o fX t _, K_singleOrderWeight W o fL t _, fun k => ?_, fun k => ?_, fun k k' hk => ?_, fun k => ?_⟩
  · rw [K_singleOrderWeight W o fX, K_singleOrderWeight W o fL]
    rfl
  · rw [K_singleOrderWeight W o fX]
    exact W.nrm_ζo_le (hV.hasSize k) t
  · simp only [K_singleOrderWeight W o fX]
    exact inner_orderClass_eq_zero_of_ne W o fX (Sum.inr_injective.ne hk) t t
  · rw [W.K_add fX, W.K_add fL, K_singleOrderWeight W o fX, K_singleOrderWeight W o fX, K_singleOrderWeight W o fL, K_singleOrderWeight W o fL]
    exact h (V k) (hV.hasSize k) (nInd_of_indepFun (hV.1 k) l fun i =>
      (hi i).comp (measurable_pi_apply k) measurable_id)

theorem tower_mem {z : ℕ → ℝ} (h : Tower R 𝔖 z) : z ∈ 𝔖 := by simpa using h 0

theorem ladder_of_tower {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.win i) (hg : W.Good 𝔖 P)
    {z} (hz : Tower R 𝔖 z) (hs : R.IsSize z) (r : ℕ) :
    W.Ladder (.fin P) 𝔖 r fun α i => z i + (r + 1 - α : ℕ) * rung R i := by
  refine ⟨fun α _ => ⟨hz _, isSize_add_mul_towerStep hs _⟩, fun α hα => ?_⟩
  have up : ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i ^ 2 * R.P₀ i * Real.exp (z i + (r + 1 - (α + 1) : ℕ) * rung R i) =
      Real.exp (z i + (r + 1 - α : ℕ) * rung R i) := by
    filter_upwards [tendsto_J.eventually_ge_atTop 1] with i hJ
    rw [← exp_towerStep hJ, ← Real.exp_add, show r + 1 - α = r + 1 - (α + 1) + 1 by omega]
    push_cast
    ring_nf
  refine ⟨hg.2.2 _ (hz _) _ (hz _) (up.mono fun i hi => hi.le), ?_⟩
  filter_upwards [up, hP, tendsto_J.eventually_ge_atTop 1] with i hi hPi hJ
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hi.le
  have hle : (P i : ℝ) ≤ 2 * R.P₀ i := by exact_mod_cast (R.prime_and_bounds_of_mem_window hPi hJ).2.2.2
  calc R.J i * ((LimitPlaceIndex.fin P).mult i : ℝ) = R.J i * P i := by simp [LimitPlaceIndex.mult]
    _ ≤ R.J i ^ 2 * (2 * R.P₀ i) := by
      gcongr
      exact le_self_pow₀ hJ two_ne_zero
    _ = 2 * R.J i ^ 2 * R.P₀ i := by ring

theorem far_above (z : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i * Real.exp (z i) ≤ Real.exp (z i + k * rung R i) := by
  filter_upwards [tendsto_J.eventually_ge_atTop 1] with i hJ
  rw [Real.exp_add, Real.exp_nat_mul, exp_towerStep hJ, mul_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_self_pow₀ (one_le_step hJ) (by omega))) (Real.exp_pos _).le
  calc 2 * R.J i = 2 * R.J i * 1 := (mul_one _).symm
    _ ≤ 2 * R.J i ^ 2 * R.P₀ i := by
      gcongr
      exacts [le_self_pow₀ hJ two_ne_zero, one_le_P₀ hJ]

theorem isoData_of_congr {P : ℕ → ℕ} {x} {X₂ : IntVariableSeq} (h : R.HasSize X x) (h₂ : R.HasSize X₂ x)
    (hc : R.Congr (fun i => P i ^ r) X X₂) :
    IsoData R (.fin P) r (fun α i => x i + (r + 1 - α : ℕ) * rung R i) X X₂ (quot (fun i => P i ^ r) X X₂) x x 1 := by
  refine ⟨h, h₂, loc_quot _ (h.1 ()) (h₂.1 ()), exp_const 1, Eventually.of_forall fun _ => one_ne_zero, ?_,
    below_quot _ h h₂ ?_, ?_⟩
  · have e : (LimitPlaceIndex.fin P).mult ^ r = cst fun i => P i ^ r := funext fun i => by simp [LimitPlaceIndex.mult]
    rw [one_smul, e]
    exact almostEq_add_smul_quot hc
  · filter_upwards [far_above (R := R) x (k := r + 1 - r) (by omega), ShearDivision.eventually_J_pos] with i hi hJ
    rw [le_div_iff₀ hJ]
    linarith
  · filter_upwards [far_above (R := R) x (k := r + 1 - 0) (by omega), ShearDivision.eventually_J_pos] with i hi hJ
    simp only [Pi.one_apply, abs_one, Int.cast_one, mul_one]
    linarith [mul_pos hJ (Real.exp_pos (x i))]

theorem congr_dist_sq {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.win i) (hg : W.Good 𝔖 P) {x}
    (hx : Tower R 𝔖 x) {X₂ : IntVariableSeq} (h : R.HasSize X x) (h₂ : R.HasSize X₂ x) (r : ℕ)
    (hc : R.Congr (fun i => P i ^ r) X X₂) :
    dist (W.ν (.fin P) (W.ζo o r X)) (W.ν (.fin P) (W.ζo o r X₂)) ^ 2 ≤ (32 * R.n * r + 64 * R.n ^ 2) * W.z2 := by
  have hl := ladder_of_tower W hP hg hx (h.2.1 ()) r
  have d := isoData_of_congr h h₂ hc
  have top := hl.1 0 r.zero_le
  have h0 : 0 ≤ (32 * R.n * r + 64 * R.n ^ 2) * W.z2 := by
    have := z2_nonneg W
    positivity
  refine (Real.le_sqrt dist_nonneg h0).1 (cancel_copiesO W o (admissible_of_mem_window hP) hg.1 h h₂ (tower_mem hx) (tower_mem hx)
    d.locY top.2 top.1 r fun V hV hi => Real.le_sqrt_of_sq_le ?_)
  refine iso_step W o d (admissible_of_mem_window hP) hg.1 hl hV hi ?_
  have cV : R.Config ![V, X] _ := config_member hV d.loc hi 0 h
  have fam : Fam R ![V + (1 : IntegerSeq) • X, V] :=
    fam_shear (.of_config (config_swap cV)) d.exp d.ne (d.size_shift hV hi).1
  rw [one_smul] at fam ⊢
  have clean : W.Clean (.fin P) (Set.range (W.K ![V + X, V])) :=
    hg.2.1 _ _ cV (Fin.forall_fin_two.2 ⟨top.1, tower_mem hx⟩) (by simpa using d.big)
  exact clean _ (W.ζo_mem fam r 0) _ (W.ζo_mem fam r 1)

end AbcFoundations.Heights.FreshCopies
