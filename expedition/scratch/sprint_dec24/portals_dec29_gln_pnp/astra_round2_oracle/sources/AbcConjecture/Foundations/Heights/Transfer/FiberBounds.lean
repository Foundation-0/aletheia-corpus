module

public import AbcConjecture.Foundations.Heights.Transfer.LimitData
import AbcConjecture.Foundations.Heights.LimitSpace.FlatCones
import AbcConjecture.Foundations.Heights.TameOperations.RoundingAndShifts
import AbcConjecture.Foundations.Heights.FiberClasses.Curve
import AbcConjecture.Foundations.Heights.FiberClasses.Limit

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights

open HCone FiberClasses
namespace Setup
variable {R : Regime} (S : Setup R)
structure FibData {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IntVariableSeq) (α γ : σ) (w : σ × Fin R.n → ℝ≥0) (k : ℕ)
    (N : Fin k → ℤ) (a : ℝ≥0) where
  g : Fin k → GroupSeq
  g_one : ∀ v, N v = 0 → g v = 1
  g_Z : ∀ v δ, R.AlmostEqual (g v • Z δ) (Function.update Z α (Z α + (fun _ => N v : IntegerSeq) • Z γ) δ)
  zt : ℕ → S.A.M.F
  rep : S.Rep zt (S.clip a (S.K Z w)).1
  ht : S.ht zt ≤ S.D (S.K Z w)
  E : ℕ → Arith.IntegerNodeData S.A k
  gz : ∀ i v, (E i).gz v = !![1, -N v; 0, 1]
  z : ∀ i v, (E i).z v = g v i • zt i
  range : ∀ i v, (E i).R v = ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊
  H : ℕ
  H_eq : ∀ i, (E i).H = H

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IntVariableSeq} {z : σ → ℕ → ℝ} {α γ : σ} {w : σ × Fin R.n → ℝ≥0}
  {k : ℕ} {N : Fin k → ℤ} {a : ℝ≥0}

private theorem exists_shift (hZ : R.Config Z z) (hne : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (u : ℤ) : ∃ g : GroupSeq, (u = 0 → g = 1) ∧
      ∀ δ, R.AlmostEqual (g • Z δ) (Function.update Z α (Z α + (fun _ => u : IntegerSeq) • Z γ) δ) := by
  by_cases hu : u = 0
  · refine ⟨1, fun _ => rfl, fun δ => ?_⟩
    have same : Z α + (fun _ => u : IntegerSeq) • Z γ = Z α := by
      funext i ω
      simp [hu]
    rw [same, Function.update_eq_self, one_smul]
    exact .refl _
  · have small : R.Below (fun i ω => u * Z γ i ω) fun i => |(u : ℝ)| * Real.exp (z α i) / R.J i := by
      refine (hZ.hasSize γ).below.mono' (.of_forall fun _ => measureReal_nonneg) ?_
      filter_upwards [hz, Regime.tendsto_J.eventually_gt_atTop 0] with i hi hJ
      refine measureReal_mono fun ω (hω : _ < _) => lt_of_le_of_lt (b := Real.exp (z α i) / R.J i) ?_ ?_
      · rwa [le_div_iff₀ hJ, ← Real.exp_log hJ, ← Real.exp_add, Real.exp_le_exp]
      · rwa [Int.cast_mul, abs_mul, mul_div_assoc, mul_lt_mul_iff_right₀ (abs_pos.2 (Int.cast_ne_zero.2 hu))] at hω
    obtain ⟨conf, law⟩ := Regime.config_update_add_small hZ α (fun _ x => u * x γ)
      (fun _ _ _ h => congrArg (u * ·) (h γ hne.symm)) ⟨_, small⟩
    obtain ⟨g, hg⟩ := Regime.match_sameLaw hZ.1 conf.1 law
    exact ⟨g, fun h => absurd h hu, hg⟩

theorem exists_fibData (hZ : R.Config Z z) (hne : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (w) (hN : Function.Injective N) (a) :
    Nonempty (S.FibData Z α γ w k N a) := by
  choose g g_one g_Z using fun v => exists_shift hZ hne hz (N v)
  obtain ⟨y, rep, least⟩ := S.exists_least (S.K Z w)
  obtain ⟨zt, rep', height, -, lab⟩ := rep.clip a
  let D : ℕ → HarderNarasimhan.Data S.A.M k := fun i =>
    { g := fun v => intCastMatrix₂ ℚ (node (N v))
      det := fun v => by simp [intCastMatrix₂, Matrix.det_fin_two]
      apart := fun v v' h => by simpa [intCastMatrix₂] using hN.ne h.symm
      z := fun v => g v i • zt i
      R := fun _ => ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊
      int := fun v => TameOperations.intLab_mv (lab i) (g v i) }
  let E : ℕ → Arith.IntegerNodeData S.A k := fun i =>
    { D i with
      gz := fun v => node (N v)
      cast := fun _ => rfl
      one := fun v => by simp [Matrix.det_fin_two]
      fin := fun v => (rep'.1.fin i).mv (g v i)
      H := Finset.univ.sup fun v => supNorm (node (N v))
      bound := fun v => Finset.le_sup (f := fun v => supNorm (node (N v))) (Finset.mem_univ v) }
  exact ⟨⟨g, g_one, g_Z, zt, rep', height.trans_eq least, E, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, _,
    fun _ => rfl⟩⟩

namespace FibData
variable {S} (F : S.FibData Z α γ w k N a)

private theorem rep_label (v : Fin k) : S.Rep (fun i => (F.E i).z v) (F.g v • S.clip a (S.K Z w)).1 := by
  simp only [F.z]
  exact (F.rep.mv (F.g v)).1

private theorem labels : Labels S F.E N F.H (k * (2 * a + 1)) where
  gz := F.gz
  adm v := (F.rep_label v).1
  range := (ceil_le S (2 * a)).mono fun i hi => by
    simp only [HarderNarasimhan.Data.RR, F.range, Finset.sum_const, Finset.card_fin, smul_eq_mul, Nat.cast_mul, NNReal.coe_mul,
      NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, mul_assoc (k : ℝ)] at hi ⊢
    exact mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg k)
  H_eq := F.H_eq

private theorem red_node (hZ : R.Config Z z) (hne : α ≠ γ) {E} (hE : R.Hat Z E) (v : Fin k) :
    S.Red (F.g v • S.K Z w) (atNode S E α γ w (N v)) := by
  rw [S.K_g Z _ w fun δ => ⟨_, hZ.hasSize δ⟩]
  exact S.K_red (fun δ => ⟨_, (hZ.smul (F.g v)).hasSize δ⟩)
    ((hat_node hE hne (N v)).aeq fun δ => (F.g_Z v δ).symm) w

private theorem tendsto_gap (hZ : R.Config Z z) (hne : α ≠ γ) {E} (hE : R.Hat Z E) :
    Tendsto (fun p => (∑ v, dist (S.A.reduceFiltration p.2 ((F.E p.1).z v)) (atNode S E α γ w (N v) p)) / S.lam p.1) R.mostP
      (𝓝 (k * dist (S.K Z w) (S.clip a (S.K Z w)))) := by
  have each : ∀ v, Tendsto (fun p => dist (S.A.reduceFiltration p.2 ((F.E p.1).z v)) (atNode S E α γ w (N v) p) / S.lam p.1)
      R.mostP (𝓝 (dist (S.K Z w) (S.clip a (S.K Z w)))) := fun v =>
    ((S.data.g_dist (F.g v) _ _).trans (dist_comm _ _)) ▸
      (red_rep (F.rep_label v)).tendsto_dist (F.red_node hZ hne hE v)
  simpa only [← Finset.sum_div, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
    tendsto_finsetSum Finset.univ fun v _ => each v

private theorem tendsto_size : Tendsto (fun p : ℕ × Nat.Primes =>
    (∑ v, HCone.nrm (S.A.reduceFiltration p.2 ((F.E p.1).z v))) / S.lam p.1) R.mostP (𝓝 (k * nrm (S.clip a (S.K Z w)))) := by
  have each : ∀ v, Tendsto (fun p : ℕ × Nat.Primes => HCone.nrm (S.A.reduceFiltration p.2 ((F.E p.1).z v)) / S.lam p.1)
      R.mostP (𝓝 (nrm (S.clip a (S.K Z w)))) := fun v => by
    rw [nrm, ← S.data.g_dist (F.g v), S.data.g_zero]
    exact (red_rep (F.rep_label v)).tendsto_nrm
  simpa only [← Finset.sum_div, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
    tendsto_finsetSum Finset.univ fun v _ => each v
end FibData

theorem fiber_bounds (hn : 0 < R.n) (F : S.FibData Z α γ w k N a)
    (hZ : R.Config Z z) (hne : α ≠ γ) (hk : 0 < k) (hN : Function.Injective N)
    (hw : Interlace (fun j => w (α, j)) fun j => w (γ, j)) (s₁ s₂ : IntegerSeq) (h₁ : R.Exp s₁) (h₂ : R.Exp s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ IsCoprime (s₁ i) (s₂ i) ∧ ∀ v, s₁ i ≠ N v * s₂ i)
    (hL : ∃ zL, R.HasSize (s₂ • Z α + s₁ • Z γ) zL) :
    let z₀ := S.K Z w
    let tl := dist z₀ (S.clip a z₀)
    let m := mass R.n S.κ (fun j => w (α, j)) - mass R.n S.κ fun j => w (γ, j)
    ∃ (x : S.X) (y : ℕ → S.A.M.F), S.Rep y x.1 ∧
      (∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).fib (qq (s₁ i, s₂ i)) ∧ HarderNarasimhan.IsIntegerLabel (y i) (F.E i).RR) ∧
      k * nrm z₀ ^ 2 - m - k * tl * nrm z₀ ≤ nrm x * nrm z₀ ∧ nrm x ≤ k * nrm z₀ ∧
      dist ((k : ℝ≥0)⁻¹ • x) (S.K (Function.update Z α (s₂ • Z α + s₁ • Z γ)) w) ≤ tl + √(2 * m / k) := by
  intro z₀ tl m
  have unit := hs.mono fun _ hi => hi.1
  have fam := LimData.Fam.of_config hZ
  obtain ⟨E, hE⟩ := Regime.exists_hat hZ.1 fam.2
  obtain ⟨x, y, rep, fibre⟩ := F.labels.exists_class h₁ h₂ hs
  have hx := F.labels.red hN h₁ h₂ (hs.mono fun _ hi => ⟨hi.1, hi.2.2⟩) rep (fibre.mono fun _ hi => hi.1)
  have hz : S.Red _ (atPoint S E α γ w s₁ s₂) := S.K_red (fam.shear hne h₂ unit hL).1 (hE.shear hne h₂ unit) w
  have norm : nrm (S.K (Function.update Z α (s₂ • Z α + s₁ • Z γ)) w) = nrm z₀ := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, BoxCone.nrm_sq, BoxCone.nrm_sq]
    exact (S.data.inner_cone_cone (fam.shear hne h₂ unit hL) w w).trans (S.data.inner_cone_cone fam w w).symm
  have lip := strong_lip S hN (fun v p => S.A.reduceFiltration p.2 ((F.E p.1).z v)) (fun v => atNode S E α γ w (N v)) s₁ s₂
  obtain ⟨lower, near⟩ := limit hk hx hz (lip.mono fun _ hp => hp.1) (F.tendsto_gap hZ hne hE)
    (by simpa only [← sub_div] using (tendsto_mass S fun j => w (α, j)).sub (tendsto_mass S fun j => w (γ, j)))
    (nrm_curve_le S w hE hne hN h₂ unit) (inner_curve_atPoint_ge S w hn hE hne hN hw h₂ unit)
  refine ⟨x, y, rep, fibre, ?_, ?_, near⟩
  · rw [← norm]
    exact lower.trans (le_of_abs_le (BoxCone.abs_cone_inner_le _ _))
  · refine le_trans (le_of_tendsto_of_tendsto hx.tendsto_nrm F.tendsto_size (lip.mono fun p hp => ?_))
      (mul_le_mul_of_nonneg_left (S.clip_nrm_le a z₀) (Nat.cast_nonneg k))
    exact div_le_div_of_nonneg_right hp.2 (Nat.cast_nonneg _)
end Setup

end AbcFoundations.Heights
