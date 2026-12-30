module

public import AbcConjecture.Foundations.Heights.Variables.Shear
import AbcConjecture.Foundations.Heights.PairSizes.Shear
import AbcConjecture.Foundations.Heights.PairSizes.BlockResidues

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights

namespace Regime
open ShearDivision PairSizes
variable {R : Regime} {κ τ : Type} [Fintype κ] [Fintype τ]
structure Pairs (R : Regime) (X Y : κ → IntVariableSeq) (W : τ → IntVariableSeq) (x y : ℕ → ℝ) (w : τ → ℕ → ℝ) (u : ℕ → ℕ) : Prop where
  conf : R.Config (Sum.elim X (Sum.elim Y W)) (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w))
  xy : ∀ᶠ i in (R.U : Filter ℕ), x i = y i + 2 * Real.log (R.J i)
  yu : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i ∧ Real.log (u i) + Real.log (R.J i) ≤ y i
  depth : 0 < R.sz fun i => Real.log (u i)
  sizeY : R.IsSize y
  size : R.IsSize fun i => x i + Real.log (u i)
variable {X Y : κ → IntVariableSeq} {W : τ → IntVariableSeq} {x y w u}

private theorem Pairs.tendsto_u (h : R.Pairs X Y W x y w u) : Tendsto (fun i => Real.log (u i) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.sz fun i => Real.log (u i))) := by
  obtain ⟨c, -, hc⟩ := h.sizeY.2
  refine (Exp.tendsto_log ⟨c, ?_⟩).1
  filter_upwards [hc, h.yu, one_le_log_J] with i hc hu hJ
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast hu.1.trans_lt' two_pos
  rw [Int.cast_natCast, Nat.abs_cast, ← Real.log_le_iff_le_exp hu0]
  linarith [hu.2]

private theorem Pairs.tendsto_x (h : R.Pairs X Y W x y w u) :
    Tendsto (fun i => x i / R.J i) (R.U : Filter ℕ) (𝓝 (R.sz y)) := by
  have := h.sizeY.tendsto.add (tendsto_log_J.const_mul 2)
  rw [mul_zero, add_zero] at this
  refine this.congr' (h.xy.mono fun i hi => ?_)
  simp only [hi, add_div, mul_div_assoc]

private theorem Pairs.tendsto_add (h : R.Pairs X Y W x y w u) {z : ℕ → ℝ} {t : ℝ}
    (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) :
    Tendsto (fun i => (z i + Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 (t + R.sz fun i => Real.log (u i))) := by
  simpa only [add_div] using hz.add h.tendsto_u

private theorem Pairs.tendsto_sub (h : R.Pairs X Y W x y w u) {z : ℕ → ℝ} {t : ℝ}
    (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) :
    Tendsto (fun i => (z i - Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 (t - R.sz fun i => Real.log (u i))) := by
  simpa only [sub_div] using hz.sub h.tendsto_u

private theorem Pairs.cond_inf (h : R.Pairs X Y W x y w u) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧
    R.J i * u i ≤ Real.exp (y i) ∧ R.J i * ((1 : ℕ) * Real.exp (y i)) ≤ u i * Real.exp (x i) := by
  filter_upwards [h.xy, h.yu, one_le_log_J, eventually_J_pos] with i hx hu hl hJ
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast hu.1.trans_lt' two_pos
  have hlu := Real.log_natCast_nonneg (u i)
  rw [Nat.cast_one, one_mul, ← Real.exp_log hu0, ← Real.exp_log hJ, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp, Real.exp_le_exp]
  exact ⟨by omega, by linarith [hu.2], by linarith⟩

private theorem Pairs.cond_fin (h : R.Pairs X Y W x y w u) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧
    R.J i * u i ≤ Real.exp (x i) ∧ R.J i * ((1 : ℕ) * Real.exp (x i)) ≤ u i * Real.exp (y i) := by
  have h3 := tendsto_log_J (R := R).const_mul 3
  rw [mul_zero] at h3
  filter_upwards [h.xy, h.yu, one_le_log_J, eventually_J_pos, h3.eventually_lt h.tendsto_u h.depth]
    with i hx hu hl hJ hd
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast hu.1.trans_lt' two_pos
  rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hJ] at hd
  rw [Nat.cast_one, one_mul, ← Real.exp_log hu0, ← Real.exp_log hJ, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp, Real.exp_le_exp]
  exact ⟨by omega, by linarith [hu.2], by linarith⟩

private theorem Pairs.size' (h : R.Pairs X Y W x y w u) : R.IsSize fun i => y i + Real.log (u i) := by
  obtain ⟨c, hc, hx⟩ := h.size.2
  refine ⟨?_, c, hc, ?_⟩
  · filter_upwards [h.sizeY.1] with i hi using hi.trans (le_add_of_nonneg_right (Real.log_natCast_nonneg _))
  · filter_upwards [hx, h.xy, one_le_log_J] with i h₁ h₂ h₃
    linarith

private theorem cst_one_smul (Z : IntVariableSeq) : cst (fun _ => 1) • Z = Z := by
  funext i ω
  simp

theorem Pairs.size_fin (h : R.Pairs X Y W x y w u) (k : κ) :
    R.HasSize (X k + cst u • Y k) fun i => y i + Real.log (u i) := by
  have := size_shear h.conf (α := .inr (.inl k)) (γ := .inl k) (by simp) (a := fun _ => 1)
    (Eventually.of_forall fun i => Nat.coprime_one_left (u i)) h.cond_fin h.size'
  rwa [cst_one_smul, add_comm] at this
theorem Pairs.size_inf (h : R.Pairs X Y W x y w u) (k : κ) :
    R.HasSize (cst u • X k + Y k) fun i => x i + Real.log (u i) := by
  have := size_shear h.conf (α := .inl k) (γ := .inr (.inl k)) (by simp) (a := fun _ => 1)
    (Eventually.of_forall fun i => Nat.coprime_one_left (u i)) h.cond_inf h.size
  rwa [cst_one_smul] at this
theorem Pairs.rates (h : R.Pairs X Y W x y w u) : R.sz (fun i => Real.log (u i)) ≤ R.sz y ∧ R.sz x = R.sz y ∧
    R.sz (fun i => x i + Real.log (u i)) = R.sz y + R.sz (fun i => Real.log (u i)) ∧
    R.sz (fun i => y i + Real.log (u i)) = R.sz y + R.sz fun i => Real.log (u i) := by
  refine ⟨le_of_tendsto_of_tendsto h.tendsto_u h.sizeY.tendsto ?_, lim_eq h.tendsto_x,
    lim_eq (h.tendsto_add h.tendsto_x), lim_eq (h.tendsto_add h.sizeY.tendsto)⟩
  filter_upwards [h.yu, one_le_log_J, eventually_J_pos] with i hu hl hJ
  exact div_le_div_of_nonneg_right (by linarith [hu.2]) hJ.le
theorem Pairs.uniform_residues_finite (h : R.Pairs X Y W x y w u) :
    R.JointlyUniformResidues (Sum.elim (fun k => X k + cst u • Y k) (Sum.elim Y W))
      (Sum.elim (fun _ => R.sz y + R.sz fun i => Real.log (u i))
        (Sum.elim (fun _ => R.sz y - R.sz fun i => Real.log (u i)) fun β => R.sz (w β))) := by
  have hswap : R.Config (Sum.elim Y (Sum.elim X W)) (Sum.elim (fun _ => y) (Sum.elim (fun _ => x) w)) := by
    let e : κ ⊕ κ ⊕ τ → κ ⊕ κ ⊕ τ := Sum.elim (fun k => .inr (.inl k)) (Sum.elim .inl fun β => .inr (.inr β))
    have he : Function.Involutive e := by rintro (k | k | β) <;> rfl
    convert h.conf.comp ⟨e, he.injective⟩ using 1 <;> funext s <;> rcases s with k | k | β <;> rfl
  simpa only [add_comm (X _)] using
    uniformResidues_shear hswap h.cond_fin (h.tendsto_add h.sizeY.tendsto) (h.tendsto_sub h.tendsto_x)
theorem Pairs.uniform_residues_infinite (h : R.Pairs X Y W x y w u) :
    R.JointlyUniformResidues (Sum.elim (fun k => cst u • X k + Y k) (Sum.elim X W))
      (Sum.elim (fun _ => R.sz y + R.sz fun i => Real.log (u i))
        (Sum.elim (fun _ => R.sz y - R.sz fun i => Real.log (u i)) fun β => R.sz (w β))) :=
  uniformResidues_shear h.conf h.cond_inf (h.tendsto_add h.tendsto_x) (h.tendsto_sub h.sizeY.tendsto)
theorem indepGroups_keep_residues {σ ι : Type} [Fintype σ] [DecidableEq κ] [DecidableEq ι] {Z : σ → IntVariableSeq} (l : ∀ α i, Loc (Z α i))
    (blk : σ → ι) (c : κ → ι) (Q : κ → ℕ → ℕ) (hQ : ∀ᶠ i in (R.U : Filter ℕ), (∀ b, 2 ≤ Q b i) ∧
      Pairwise fun b b' => Nat.Coprime (Q b i) (Q b' i))
    (hu : R.UnifRes Z fun α i => ∏ b with c b = blk α, Q b i) :
    ∃ H : κ → Set GroupSeq, IndepGroups H ∧ ∀ b, ∀ g ∈ H b, ∀ α, blk α = c b → R.Congr (Q b) (Z α) (g • Z α) := by
  obtain ⟨idx⟩ := nonempty_embedding_nat (κ × σ)
  let I : κ → ℕ → Finset Name := fun b i => Finset.univ.image fun α => JetTheory.nm (Q b i) (idx (b, α))
  choose! g hg using fun i (hi : (∀ b, 2 ≤ Q b i) ∧ Pairwise fun b b' => Nat.Coprime (Q b i) (Q b' i)) =>
    exists_chart blk c (fun α => l α i) hi.1 hi.2 idx
  refine ⟨_, ⟨g, I, fun i b b' hb => ?_, fun _ => rfl⟩, fun b h hh α hα => ?_⟩
  · refine Finset.disjoint_left.2 fun m hm hm' => ?_
    obtain ⟨α, -, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨α', -, e⟩ := Finset.mem_image.1 hm'
    exact hb (congrArg Prod.fst (idx.injective (congrArg Prod.snd e))).symm
  · refine (IsNegligible₂.const_mul hu 2).mono' (Eventually.of_forall fun _ => measureReal_nonneg) (hQ.mono fun i hi => ?_)
    exact hg i hi b α hα (h i) fun ω => hh i ω _ (Finset.mem_image_of_mem _ (Finset.mem_univ α))
end Regime

end AbcFoundations.Heights
