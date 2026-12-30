module
public import AbcConjecture.Foundations.WittJets.ExactJets.ProfileIntegrals.StepFunctionJets
import AbcConjecture.Foundations.JetTheory.WindowStep.RaisingLevel

@[expose] public section
open Filter Topology
open scoped NNReal
noncomputable section
namespace AbcFoundations.WittJets.StepJets
open HCone JetTheory
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {n j j' : ℕ}

structure App (D : Digits W) (γ : ℝ → ℝ≥0) where
  δ : ℕ → ℝ → ℝ≥0
  X : ℕ → ∀ j, UniformVariablePoint W j
  p7 : 7 ≤ p
  approxIsBoundedBorelProfile : IsBoundedBorelProfile p γ
  fam : ∀ k, Fam D (δ k) (X k)
  lim : Tendsto (fun k => profileLogSqDist p γ (δ k)) atTop (𝓝 0)

variable {D : Digits W} {γ γ' : ℝ → ℝ≥0}

def App.Z (A : App D γ) (j : ℕ) : UniformVariablePoint W j := fun E => limUnder atTop fun k => A.X k j E

theorem near_of_tendsto {Ξ a b : W.M.F} {x y : ℕ → W.M.F} (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b))
    (h : ∀ k, Near Ξ (x k) (y k)) : Near Ξ a b := by
  refine le_antisymm (ge_of_tendsto' (x := atTop) (f := fun k => dist a (x k) + dist b (y k)) ?_ fun k => ?_)
    (dRay_nonneg _ _ _)
  · simpa using ((tendsto_const_nhds (x := a)).dist hx).add ((tendsto_const_nhds (x := b)).dist hy)
  · have h₁ := dRay_triangle Ξ a (x k) b
    rw [(h k).dRay_eq] at h₁
    linarith [dRay_le Ξ a (x k), dRay_le Ξ (y k) b, dist_comm b (y k)]

section Cone
variable {Y : Type} [MetricSpace Y] [HCone Y] [Hadamard Y] {a b : Y} {x y : ℕ → Y}
omit [Hadamard Y] in
theorem tendsto_inner₂ (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun k => ip (x k) (y k)) atTop (𝓝 (ip a b)) := by
  have := ((HCone.continuous_coneInner (X := Y)).tendsto (a, b)).comp (hx.prodMk_nhds hy)
  simpa only [Function.comp_def] using this
theorem tendsto_box (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun k => x k ⊞₂ y k) atTop (𝓝 (a ⊞₂ b)) := by
  have := ((HCone.continuous_box (X := Y)).tendsto (a, b)).comp (hx.prodMk_nhds hy)
  simpa only [Function.comp_def] using this
end Cone

variable [W.IsDense]
variable (D) in
theorem exists_app (hp : 7 ≤ p) (h : IsWindowProfile p γ) : Nonempty (App D γ) := by
  choose δ X F lt using fun k : ℕ => exists_fam D hp h (Nat.one_div_pos_of_nat (n := k))
  exact ⟨⟨δ, X, hp, h.1, F, squeeze_zero (fun _ => MeasureTheory.integral_nonneg fun _ => sq_nonneg _)
    (fun k => (lt k).le) tendsto_one_div_add_atTop_nhds_zero_nat⟩⟩

theorem dist_low (hp : 7 ≤ p) {E : NameSampleSpace → ZMod (p ^ n)} (hE : Unif E) (h : IsBoundedBorelProfile p γ) (h' : IsBoundedBorelProfile p γ') (hj : j ≤ n) :
    dist (low D n γ j E) (low D n γ' j E) ^ 2 = j * profileLogSqDist p γ γ' := by
  rw [dist_sq_eq, ← coneInner_self, ← coneInner_self, inner_low_eq_min_mul hp hE h h hj, inner_low_eq_min_mul hp hE h' h' hj, inner_low_eq_min_mul hp hE h h' hj,
    profileLogSqDist_eq h h', min_self]
  ring

namespace App
variable (A : App D γ) {E : NameSampleSpace → ZMod (p ^ n)}

theorem tendsto_low (hj : j ≤ n) (hE : Unif E) :
    Tendsto (fun k => low D n (A.δ k) j E) atTop (𝓝 (low D n γ j E)) := by
  refine tendsto_iff_dist_tendsto_zero.2 ?_
  have := (A.lim.const_mul (j : ℝ)).sqrt
  simp only [← dist_low (D := D) A.p7 hE A.approxIsBoundedBorelProfile (A.fam _).familyIsBoundedBorelProfile hj, Real.sqrt_sq dist_nonneg] at this
  simpa only [dist_comm, mul_zero, Real.sqrt_zero] using this

theorem tendsto_Z {E : NameSampleSpace → ZMod (p ^ j)} (hE : Unif E) : Tendsto (fun k => A.X k j E) atTop (𝓝 (A.Z j E)) := by
  refine CauchySeq.tendsto_limUnder (Metric.cauchySeq_iff.2 fun ε hε => ?_)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (A.tendsto_low (le_refl j) hE).cauchySeq ε hε
  refine ⟨N, fun a ha b hb => ?_⟩
  have := (A.fam a).dist_eq A.p7 (A.fam b) le_rfl hE
  rw [up_self, up_self] at this
  exact this.trans_lt (hN a ha b hb)
theorem tendsto_up (hj : j ≤ n) (hE : Unif E) :
    Tendsto (fun k => (A.X k j).up n E) atTop (𝓝 ((A.Z j).up n E)) := A.tendsto_Z (WindowStep.unif_red hj hE)

theorem near_up (hj : j ≤ n) (hE : Unif E) : Near (ResidueFiltrationSum W n E) ((A.Z j).up n E) (low D n γ j E) :=
  near_of_tendsto (A.tendsto_up hj hE) (A.tendsto_low hj hE) fun k => (A.fam k).near A.p7 hj hE
theorem near {E : NameSampleSpace → ZMod (p ^ j)} (hE : Unif E) : Near (ResidueFiltrationSum W j E) (A.Z j E) (digitSum D j (fun _ => γ) E) := by
  have := A.near_up le_rfl hE
  rwa [up_self, low, WindowJets.digitSum_congr (γ' := fun _ => γ) fun i hi => by simp [profileOnLowDigits, hi]] at this

theorem gram (A' : App D γ') (hj : j ≤ n) (hj' : j' ≤ n) (hE : Unif E) :
    ip ((A.Z j).up n E) ((A'.Z j').up n E) = (min j j' : ℕ) * profileInnerProduct p γ γ' := by
  rw [← inner_low_eq_min_mul (D := D) A.p7 hE A.approxIsBoundedBorelProfile A'.approxIsBoundedBorelProfile hj]
  refine tendsto_nhds_unique (tendsto_inner₂ (A.tendsto_up hj hE) (A'.tendsto_up hj' hE)) ?_
  simp only [fun k => (A.fam k).inner_up_eq_inner_low A.p7 (A'.fam k) hj hj' hE]
  exact tendsto_inner₂ (A.tendsto_low hj hE) (A'.tendsto_low hj' hE)

theorem mass {E : NameSampleSpace → ZMod (p ^ j)} (hE : Unif E) : ip (FZ W E) (A.Z j E) = j * profileLogIntegral p γ := by
  rw [← inner_FZ_low_eq_mul_profileIntegral (D := D) A.p7 hE A.approxIsBoundedBorelProfile le_rfl, ← up_self (A.Z j)]
  refine tendsto_nhds_unique (tendsto_inner₂ tendsto_const_nhds (A.tendsto_up le_rfl hE)) ?_
  simp only [fun k => (A.fam k).mass A.p7 le_rfl hE]
  exact tendsto_inner₂ tendsto_const_nhds (A.tendsto_low le_rfl hE)

theorem zero {E : NameSampleSpace → ZMod (p ^ 0)} (hE : Unif E) : A.Z 0 E = 0 := by
  have := A.gram A le_rfl le_rfl hE
  rw [up_self, coneInner_self, min_self, Nat.cast_zero, zero_mul] at this
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

theorem isNormalPoint₂ (j : ℕ) : IsNormalPoint (A.Z j) where
  eqv g E hE := by
    refine tendsto_nhds_unique ((A.tendsto_Z hE).const_smul g) ?_
    simp only [fun k => (A.fam k).eqv j g E hE]
    exact A.tendsto_Z (hE.variableMap₃ g)
  inN E hE := normal_of_near_digitSum A.p7 hE (fun _ => A.approxIsBoundedBorelProfile) (A.near hE)

omit [W.IsDense] in
theorem unit (β : (ZMod (p ^ j))ˣ) {E : NameSampleSpace → ZMod (p ^ j)} (hE : Unif E) : A.Z j (fun ω => β * E ω) = A.Z j E := by
  simp only [Z, fun k => (A.fam k).unit j β E hE]

theorem sh (i : Fin 2) (hj : j ≤ n) (hj' : j' ≤ n) (hi : j ≤ j' + i) :
    WindowJets.Sh ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((A.Z j).up n) ((A.Z j').up n) := fun E E' hE => by
  obtain ⟨h₁, h₂, -⟩ := unif_pair_iff.1 hE
  refine tendsto_nhds_unique (tendsto_box (A.tendsto_up hj (unif_pair_iff.1 (WindowJets.unif_shear_one hE _)).1)
    (A.tendsto_up hj' h₂)) ?_
  simp only [fun k => (A.fam k).sh n j j' i hj hj' hi E E' hE]
  exact tendsto_box (A.tendsto_up hj h₁) (A.tendsto_up hj' h₂)

theorem eq_fam {X : ∀ j, UniformVariablePoint W j} (F : Fam D γ X) {E : NameSampleSpace → ZMod (p ^ j)} (hE : Unif E) : A.Z j E = X j E := by
  rw [← up_self (A.Z j), ← up_self (X j)]
  refine tendsto_nhds_unique (A.tendsto_up le_rfl hE) (tendsto_iff_dist_tendsto_zero.2 ?_)
  simp only [fun k => (A.fam k).dist_eq A.p7 F le_rfl hE]
  exact tendsto_iff_dist_tendsto_zero.1 (A.tendsto_low le_rfl hE)

end App

end AbcFoundations.WittJets.StepJets
