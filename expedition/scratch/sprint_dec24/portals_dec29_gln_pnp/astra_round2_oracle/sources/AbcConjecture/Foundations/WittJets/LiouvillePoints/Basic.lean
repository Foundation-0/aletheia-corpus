module

public import AbcConjecture.Foundations.WittJets.LiouvillePoints.HeightLowerBound
import AbcConjecture.Foundations.WittJets.LiouvillePoints.PlaceSequences.PlaceSequence

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights

namespace LimData
variable {R : Regime} (W : LimData R) {σ : Type} [Fintype σ] {𝔭 : LimitPlaceIndex}

theorem Top.upper {W : LimData R} (h𝔭 : 𝔭.IsAdmissiblePlace R) (hd : 𝔭.depth R = 1) {w Θ : W.X} (hw : W.Top 𝔭 w)
    (hD : W.D Θ = 0) (hi : 0 ≤ ip w Θ) (x : W.X) : W.auxiliaryFunction₃ 𝔭 x (W.ν 𝔭 (w ⊞ Θ)) ≤ W.D x + ip x Θ := by
  have upper : ∀ y, W.auxiliaryFunction₃ 𝔭 y (W.ν 𝔭 (w ⊞ Θ)) - W.D y ≤ nrm y * nrm Θ := fun y => by
    have near : dist (W.ν 𝔭 (w ⊞ Θ)) (W.ν 𝔭 w) ≤ nrm Θ := by
      rw [dist_comm]
      exact (W.ν_lip 𝔭 _ _ h𝔭).trans (BoxCone.dist_box_le w Θ)
    linarith [W.lipschitz_busemann_sub_le_norm_mul_dist h𝔭 y (W.ν 𝔭 (w ⊞ Θ)) (W.ν 𝔭 w), hw y,
      mul_le_mul_of_nonneg_left near (dist_nonneg : 0 ≤ nrm y)]
  have lower : nrm Θ ^ 2 ≤ W.auxiliaryFunction₃ 𝔭 Θ (W.ν 𝔭 (w ⊞ Θ)) := by
    linarith [BoxCone.nrm_sq Θ, BoxCone.inner_add_le_box Θ w Θ, W.inner_le_busemann 𝔭 Θ (w ⊞ Θ) h𝔭, BoxCone.ip_comm w Θ]
  refine TwistBlocks.le_of_forall_add_mul (nrm x ^ 2 / 2) fun ς pos _ => ?_
  have col := W.col (fun _ : Unit => 𝔭) (fun _ => W.ν 𝔭 (w ⊞ Θ)) Θ (ς • x) (fun _ => h𝔭) Subsingleton.pairwise
  simp only [Fintype.sum_unique, hd, one_mul, hD, W.D_smul, W.b_smul 𝔭 ς x _ h𝔭] at col
  have box : nrm (Θ ⊞ ς • x) ^ 2 = nrm Θ ^ 2 + ς ^ 2 * nrm x ^ 2 + 2 * (ς * ip x Θ) := by
    rw [BoxCone.nrm_sq, BoxCone.norm_box, ← BoxCone.nrm_sq, ← BoxCone.nrm_sq, BoxCone.nrm_smul, BoxCone.cone_inner_smul_right,
      mul_pow, BoxCone.ip_comm]
  refine le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 pos)
  linarith [upper (Θ ⊞ ς • x), sq_nonneg (nrm (Θ ⊞ ς • x) - nrm Θ)]

private theorem dist_ν_line (h𝔭 : 𝔭.IsAdmissiblePlace R) {Z : σ → IntVariableSeq} (h : Fam R Z) (hc : W.Clean 𝔭 (Set.range (W.K Z))) (a b)
    {s t : ℝ≥0} (hst : s ≤ t) :
    dist (W.ν 𝔭 (W.K Z (a + s • b))) (W.ν 𝔭 (W.K Z (a + t • b))) = (t - s) * nrm (W.K Z b) := by
  have nonneg : 0 ≤ ((t : ℝ) - s) * nrm (W.K Z b) := mul_nonneg (sub_nonneg.2 hst) dist_nonneg
  rw [W.dist_nu_of_clean h𝔭 hc ⟨_, rfl⟩ ⟨_, rfl⟩, ← sq_eq_sq₀ dist_nonneg nonneg, mul_pow, BoxCone.nrm_sq, W.dist_K_sq h, W.inner_cone_cone h]
  simp only [Finset.mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_add, NNReal.coe_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem ray_of_clean (h𝔭 : 𝔭.IsAdmissiblePlace R) {Z : σ → IntVariableSeq} (h : Fam R Z) (hc : W.Clean 𝔭 (Set.range (W.K Z))) (a b) :
    W.Ray 𝔭 (W.K Z a) (W.K Z b) := by
  intro x
  refine TwistBlocks.le_of_forall_add_mul (W.auxiliaryFunction₃ 𝔭 x (W.ν 𝔭 (W.K Z a)) - ip x (W.K Z a)) fun ε pos le => ?_
  have mem : (ε : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨ε.coe_nonneg, le⟩
  have ne : (ε : ℝ) ≠ 0 := (NNReal.coe_pos.2 pos).ne'
  have whole := W.dist_ν_line h𝔭 h hc a b (zero_le (a := ε⁻¹))
  have first := W.dist_ν_line h𝔭 h hc a b zero_le_one
  have second := W.dist_ν_line h𝔭 h hc a b ((one_le_inv₀ pos).2 le)
  have geo := Hadamard.geo_unique mem (first.trans (by rw [whole]; push_cast; field_simp; ring)).le
    (second.trans (by rw [whole]; push_cast; field_simp; ring)).le
  have concave := W.b_concave 𝔭 x h𝔭 (W.ν 𝔭 (W.K Z (a + (0 : ℝ≥0) • b))) (W.ν 𝔭 (W.K Z (a + ε⁻¹ • b))) ε mem
  rw [← geo, zero_smul, add_zero, one_smul, W.K_add h a b] at concave
  have far : ip x (W.K Z a) + (ε : ℝ)⁻¹ * ip x (W.K Z b) ≤ W.auxiliaryFunction₃ 𝔭 x (W.ν 𝔭 (W.K Z (a + ε⁻¹ • b))) := by
    refine le_trans ?_ (W.inner_le_busemann 𝔭 x _ h𝔭)
    rw [W.K_add h, W.K_smul h, ← NNReal.coe_inv, ← BoxCone.cone_inner_smul_right]
    exact BoxCone.inner_add_le_box _ _ _
  have far' := mul_le_mul_of_nonneg_left far ε.coe_nonneg
  rw [mul_add, mul_inv_cancel_left₀ ne] at far'
  linarith

end LimData

namespace LimitHeightInequalities
variable {R : Regime} {a b c : ℕ → ℕ} (W : LimitHeightInequalities R a b c) {σ : Type} [Fintype σ] {𝔭 : LimitPlaceIndex}

theorem height_eq_innerProduct (hn : 0 < R.n) {Z : σ → IntVariableSeq} {z} (h : R.Config Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0}
    (ht : ∀ α, (t α : ℝ) = R.sz (z α)) {w : σ × Fin R.n → ℝ≥0} (hw : ∀ α j, o α < j → w (α, j) = 0 ∨ t α = 0) :
    W.D (W.K Z w) = ip (W.K Z w) (W.K Z (ordWt o t)) := by
  rw [W.height_K_eq hn h, W.toLimData.inner_cone_cone (.of_config h)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [mass, Finset.sum_mul, ← ht]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (o α) (fun j' _ hj' => by simp [ordWt, sing, hj']) (by simp)]
  simp only [ordWt, sing, ite_true]
  rcases le_or_gt j (o α) with hj | hj
  · rw [min_eq_left (Fin.le_def.1 hj)]
    ring
  · rcases hw α j hj with e | e <;> simp [e]

theorem top_ord (hn : 0 < R.n) (h𝔭 : 𝔭.IsAdmissiblePlace R) (hd : 𝔭.depth R = 1) {Z : σ → IntVariableSeq} {z} (h : R.Config Z z)
    (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ (t α : ℝ) = R.sz (z α)) :
    W.toLimData.Top 𝔭 (W.K Z (ordWt o t)) := by
  intro x
  have height := W.height_eq_innerProduct hn h o (fun α => (ht α).2) (w := ordWt o t) fun α j hj => by simp [ordWt, sing, hj.ne']
  set w := W.K Z (ordWt o t) with hw
  have defect : ∀ ς : ℝ≥0, W.D w + W.D (ς • x) - W.D (w ⊞ ς • x) ≤ ς * (W.D x - ip x w) := fun ς => by
    have low := W.inner_K_ordWt_le_D h o (fun α => ⟨(ht α).1, (ht α).2.le⟩) (w ⊞ ς • x)
    have add := BoxCone.inner_add_le_box w w (ς • x)
    rw [BoxCone.cone_inner_smul_right, BoxCone.ip_comm w x, BoxCone.ip_comm w (w ⊞ ς • x)] at add
    rw [W.D_smul, height]
    linarith
  have bound := W.toLimData.sum_depth_mul_crossDefect_le (fun _ : Unit => 𝔭) (fun _ => h𝔭) Subsingleton.pairwise w x _
    (Eventually.of_forall defect) fun _ => 1
  rw [Fintype.sum_unique, one_smul, hd, one_mul, LimData.cd, BoxCone.ip_comm w x] at bound
  linarith

private theorem dist_ν_small (hn : 0 < R.n) (h𝔭 : 𝔭.IsAdmissiblePlace R) (hd : 0 < 𝔭.depth R) (o : Fin R.n) {Z Y : IntVariableSeq} {z}
    (hZ : R.HasSize Z z) {ρ : ℕ} (hρ : (ρ + 1) * 𝔭.depth R < R.sz z) (hY : ∀ i, Loc (Y i))
    (hi : R.IsNegligible₂ fun i => tv (UniformNameMeasure.map fun ω => (Z i ω, Y i ω)) ((UniformNameMeasure.map (Z i)).prod (UniformNameMeasure.map (Y i))))
    (hb : R.Small Y) :
    dist (W.ν 𝔭 (W.toLimData.ζo o ρ Z)) (W.ν 𝔭 (W.toLimData.ζo o ρ (Z + (𝔭.mult ^ ρ) • Y))) ≤
      4 * (o : ℕ) * √W.toLimData.z2 :=
  W.toLimData.dist_nu_shear_ord h𝔭 (W.height_K_eq' hn h𝔭 hd) (TwistBlocks.ladder W hn h𝔭 hd (hZ.2.1 ()) hρ) (TwistBlocks.rung_zero_eq.symm ▸ hZ) hY hi
    (TwistBlocks.below_of_small hb (TwistBlocks.tendsto_loweredSize_div h𝔭 (hZ.2.1 ()) ρ) (by linarith))

private theorem dist_ν_scaled (hn : 0 < R.n) {u : ℕ → ℕ} (hu : (LimitPlaceIndex.inf u).IsAdmissiblePlace R) {r : ℝ≥0}
    (hd : r * (LimitPlaceIndex.inf u).depth R = 1) (o : Fin R.n) {Z Y : IntVariableSeq} {z} (hZ : R.HasSize Z z)
    (hZ' : R.HasSize (Z + Y) z) {t : ℝ≥0} (htz : t ≤ R.sz z) (hrt : 2 ≤ r * t) (hY : ∀ i, Loc (Y i))
    (hi : R.IsNegligible₂ fun i => tv (UniformNameMeasure.map fun ω => (Z i ω, Y i ω)) ((UniformNameMeasure.map (Z i)).prod (UniformNameMeasure.map (Y i))))
    (hb : R.Small Y) :
    dist (W.ν (.inf u) (r • W.toLimData.ζo o t (Z + Y))) (W.ν (.inf u) (r • W.toLimData.ζo o t Z)) ≤
      (4 * (o : ℕ) + 6) * √W.toLimData.z2 := by
  have pos := hu.2.2 u rfl
  obtain ⟨ρ, hρ⟩ := Nat.exists_eq_add_of_le' (Nat.le_floor (n := 2) (a := (r * t : ℝ)) (by exact_mod_cast hrt))
  have low : (ρ : ℝ) + 2 ≤ r * t := by exact_mod_cast hρ ▸ Nat.floor_le (by positivity : (0 : ℝ) ≤ r * t)
  have up : (r : ℝ) * t < ρ + 3 := by
    have := Nat.lt_floor_add_one (r * t : ℝ)
    rw [hρ] at this
    push_cast at this
    linarith
  have depth : (ρ + 1) * (LimitPlaceIndex.inf u).depth R < R.sz z := by
    calc (ρ + 1) * (LimitPlaceIndex.inf u).depth R < r * t * (LimitPlaceIndex.inf u).depth R := by gcongr; linarith
      _ = t := by rw [mul_right_comm, hd, one_mul]
      _ ≤ R.sz z := htz
  have step := W.dist_ν_small hn hu pos o hZ depth hY hi hb
  rw [LimitPlaceIndex.mult, one_pow, one_smul] at step
  have near : ∀ {X}, R.HasSize X z → dist (W.ν (.inf u) (r • W.toLimData.ζo o t X))
      (W.ν (.inf u) (W.toLimData.ζo o ρ X)) ≤ 3 * √W.toLimData.z2 := fun {X} hX => by
    refine (W.ν_lip _ _ _ hu).trans ?_
    rw [← W.toLimData.ζo_smul hX, ← mul_one (r * t), ← mul_one (ρ : ℝ≥0), W.toLimData.ζo_smul hX,
      W.toLimData.ζo_smul hX ρ, BoxCone.dist_smul_smul]
    refine mul_le_mul (abs_le.2 ⟨?_, ?_⟩) (by simpa using W.toLimData.nrm_ζo_le hX 1) dist_nonneg (by norm_num) <;>
      push_cast <;> linarith
  have sum := dist_triangle4_right (W.ν (.inf u) (r • W.toLimData.ζo o t (Z + Y)))
    (W.ν (.inf u) (r • W.toLimData.ζo o t Z)) (W.ν (.inf u) (W.toLimData.ζo o ρ (Z + Y)))
    (W.ν (.inf u) (W.toLimData.ζo o ρ Z))
  rw [dist_comm] at step
  linarith [near hZ, near hZ']

theorem ν_small (hn : 0 < R.n) (hs : W.toLimData.Scale) {u : ℕ → ℕ} (hu : (LimitPlaceIndex.inf u).IsAdmissiblePlace R)
    (hd : (LimitPlaceIndex.inf u).depth R = 1) (o : Fin R.n) {Z Y : IntVariableSeq} {z} (hZ : R.HasSize Z z) {t : ℝ≥0} (ht : 0 < t)
    (htz : t ≤ R.sz z) (hY : ∀ i, Loc (Y i))
    (hi : R.IsNegligible₂ fun i => tv (UniformNameMeasure.map fun ω => (Z i ω, Y i ω)) ((UniformNameMeasure.map (Z i)).prod (UniformNameMeasure.map (Y i))))
    (hb : R.Small Y) :
    W.ν (.inf u) (W.toLimData.ζo o t (Z + Y)) = W.ν (.inf u) (W.toLimData.ζo o t Z) := by
  have ht' : (0 : ℝ) < t := ht
  have hZ' := TwistBlocks.hasSize_add_small hZ (ht'.trans_le htz) hY hi hb
  have norm : nrm (W.toLimData.ζo o t (Z + Y)) = nrm (W.toLimData.ζo o t Z) := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, W.toLimData.nrm_ζo_sq hZ', W.toLimData.nrm_ζo_sq hZ]
  refine W.toLimData.nu_eq_of_le_busemann hu norm ?_
  rw [← norm]
  set x := W.toLimData.ζo o t (Z + Y) with hx
  set C := (4 * (o : ℕ) + 6) * √W.toLimData.z2 with hC
  refine TwistBlocks.le_of_forall_add_mul (t / 2 * (nrm x * C)) fun ε pos le => ?_
  have pos' : (0 : ℝ) < ε := pos
  obtain ⟨v, hv, dv⟩ := TwistBlocks.exists_inf (R := R) (s := ε * t / 2) (by positivity)
  set r : ℝ≥0 := 2 / (ε * t) with hr
  have inv : r * (LimitPlaceIndex.inf v).depth R = 1 := by
    rw [dv, hr]
    push_cast
    field_simp
  have large : 2 ≤ r * t := by
    rw [hr, div_mul_eq_mul_div, mul_div_mul_right _ _ ht.ne', le_div_iff₀ pos]
    exact mul_le_of_le_one_right zero_le_two le
  have near := W.dist_ν_scaled hn hv inv o hZ hZ' htz large hY hi hb
  have lip := W.toLimData.lipschitz_busemann_sub_le_norm_mul_dist hv x (W.ν _ (r • x)) (W.ν _ (r • W.toLimData.ζo o t Z))
  rw [W.toLimData.busemann_nu_smul_self hv] at lip
  have low : r * nrm x ^ 2 - nrm x * C ≤ W.auxiliaryFunction₃ _ x (W.ν (.inf v) (r • W.toLimData.ζo o t Z)) := by
    linarith [mul_le_mul_of_nonneg_left near (dist_nonneg : 0 ≤ nrm x)]
  have scale := hs v u r 1 x (W.toLimData.ζo o t Z) hv hu (by rw [inv, hd, mul_one, NNReal.coe_one])
  have low' := mul_le_mul_of_nonneg_left low (hv.2.2 v rfl).le
  rw [scale, hd, one_mul, one_smul, mul_sub, ← mul_assoc, mul_comm _ (r : ℝ), inv, dv] at low'
  linarith

theorem ν_con {u : ℕ → ℕ} (hu : (LimitPlaceIndex.fin u).IsAdmissiblePlace R) (hd : 0 < (LimitPlaceIndex.fin u).depth R) {o : Fin R.n} (ho : (o : ℕ) = 0)
    {Z Y : IntVariableSeq} {z} (hZ : R.HasSize Z z) (hz : 2 * (LimitPlaceIndex.fin u).depth R < R.sz z) (hY : ∀ i, Loc (Y i))
    (hi : R.IsNegligible₂ fun i => tv (UniformNameMeasure.map fun ω => (Z i ω, Y i ω)) ((UniformNameMeasure.map (Z i)).prod (UniformNameMeasure.map (Y i))))
    (hb : R.Small Y) :
    W.ν (.fin u) (W.toLimData.ζo o 1 (Z + cst u • Y)) = W.ν (.fin u) (W.toLimData.ζo o 1 Z) := by
  have step := W.dist_ν_small o.pos hu hd o hZ (ρ := 1) (by push_cast; linarith) hY hi hb
  rw [ho, LimitPlaceIndex.mult, pow_one, Nat.cast_one, Nat.cast_zero, mul_zero, zero_mul] at step
  exact (dist_le_zero.1 step).symm

end LimitHeightInequalities
end AbcFoundations.Heights
