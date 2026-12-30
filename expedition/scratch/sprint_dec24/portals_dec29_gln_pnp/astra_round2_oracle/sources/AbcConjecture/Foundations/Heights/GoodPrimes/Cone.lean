module

public import AbcConjecture.Foundations.Heights.LimitSpace.FlatCones
public import AbcConjecture.Foundations.Heights.LimitSpace.CrossDefect

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

namespace AbcFoundations.Heights

theorem Regime.Config.hasSize_add {R : Regime} {σ : Type} [Fintype σ] {Z : σ → IntVariableSeq} {z} (h : R.Config Z z) {α γ : σ}
    (hne : α ≠ γ) {u : IntegerSeq}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (z γ i) ≤ Real.exp (z α i)) :
    R.HasSize (Z α + u • Z γ) (z α) := by
  refine (Regime.hasSize_nearlyIndependent_add_small (h.hasSize α) (V := Z ∘ fun _ : Unit => γ) (fun _ => h.1 γ) (h.nInd α _ fun _ => hne.symm)
    (fun i v => u i * v ()) ⟨1, ?_⟩).1
  refine Regime.IsNegligible₂.mono' (h.hasSize γ).below (.of_forall fun _ => MeasureTheory.measureReal_nonneg) ?_
  filter_upwards [hu, Regime.tendsto_J.eventually_gt_atTop 0] with i hi hJ
  refine MeasureTheory.measureReal_mono fun ω hω => ?_
  rw [Set.mem_ofPred_eq, ← not_le] at hω ⊢
  refine fun small => hω ?_
  rw [Int.cast_mul, abs_mul, one_mul, le_div_iff₀' hJ, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_left small (by positivity)).trans hi

namespace LimData
variable {R : Regime} (W : LimData R) {𝔭 : LimitPlaceIndex} {σ τ : Type} [Fintype σ] [Fintype τ] {Z Z' : σ → IntVariableSeq}

def Super (𝔭 : LimitPlaceIndex) (x z : W.X) : Prop := ∀ p, W.auxiliaryFunction₃ 𝔭 x p + W.auxiliaryFunction₃ 𝔭 z p ≤ W.auxiliaryFunction₃ 𝔭 (x ⊞ z) p

theorem crossDefect_le_of_superadditive (h𝔭 : 𝔭.IsAdmissiblePlace R) {x z : W.X} {ς : ℝ≥0} (hς : 0 < ς) (h : W.Super 𝔭 x (ς • z)) :
    W.cd 𝔭 z x ≤ ς * (nrm z ^ 2 / 2) := by
  have col := h (W.ν 𝔭 x)
  have self := W.busemann_nu_smul_self h𝔭 1 x
  have lip := W.lipschitz_busemann_sub_le_norm_mul_dist h𝔭 (x ⊞ ς • z) (W.ν 𝔭 x) (W.ν 𝔭 0)
  have norm := BoxCone.norm_box x (ς • z)
  rw [one_smul, NNReal.coe_one, one_mul] at self
  rw [W.b_base _ _ h𝔭, W.ν_nrm _ _ h𝔭] at lip
  rw [← BoxCone.nrm_sq, ← BoxCone.nrm_sq, ← BoxCone.nrm_sq, BoxCone.nrm_smul, BoxCone.cone_inner_smul_right] at norm
  rw [W.b_smul _ _ _ _ h𝔭, self] at col
  refine le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 hς)
  rw [cd]
  nlinarith [sq_nonneg (nrm (x ⊞ ς • z) - nrm x)]

theorem super_of_dense (h𝔭 : 𝔭.IsAdmissiblePlace R) (hZ : Fam R Z) {T : Set (σ × Fin R.n → ℝ≥0)} (hT : Dense T)
    (h : ∀ a ∈ T, ∀ b ∈ T, W.Super 𝔭 (W.K Z a) (W.K Z b)) (a b) : W.Super 𝔭 (W.K Z a) (W.K Z b) := fun p => by
  have auxiliaryFunction₃ : Continuous fun x => W.auxiliaryFunction₃ 𝔭 x p := (W.continuous_busemann h𝔭).comp (continuous_id.prodMk continuous_const)
  have fst := (W.continuous_K hZ).comp (continuous_fst (Y := σ × Fin R.n → ℝ≥0))
  have snd := (W.continuous_K hZ).comp (continuous_snd (X := σ × Fin R.n → ℝ≥0))
  exact closure_minimal (fun c hc => h c.1 hc.1 c.2 hc.2 p)
    (isClosed_le ((auxiliaryFunction₃.comp fst).add (auxiliaryFunction₃.comp snd)) (auxiliaryFunction₃.comp (BoxCone.continuous_box.comp (fst.prodMk snd))))
    (hT.prod hT (a, b))

theorem clean_of_super (h𝔭 : 𝔭.IsAdmissiblePlace R) (hZ : Fam R Z) (h : ∀ a b, W.Super 𝔭 (W.K Z a) (W.K Z b)) :
    W.Clean 𝔭 (Set.range (W.K Z)) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  refine le_antisymm ?_ (W.crossDefect_nonneg h𝔭 _ _)
  have lim : Tendsto (fun ς : ℝ≥0 => (ς : ℝ) * (nrm (W.K Z b) ^ 2 / 2)) (𝓝[>] 0) (𝓝 0) :=
    ((NNReal.continuous_coe.mul continuous_const).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim (eventually_mem_nhdsWithin.mono fun ς hς => W.crossDefect_le_of_superadditive h𝔭 hς ?_)
  rw [← W.K_smul hZ]
  exact h _ _

theorem clean_of_smul (h𝔭 : 𝔭.IsAdmissiblePlace R) {g : GroupSeq} (hg : ∀ a, g • W.K Z a = W.K Z' a)
    (h : W.Clean 𝔭 (Set.range (W.K Z))) : W.Clean 𝔭 (Set.range (W.K Z')) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rw [← hg, ← hg, W.crossDefect_smul h𝔭]
  exact h _ ⟨a, rfl⟩ _ ⟨b, rfl⟩

theorem clean_reindex (hZ : Fam R Z) (e : τ ≃ σ) (h : W.Clean 𝔭 (Set.range (W.K Z))) :
    W.Clean 𝔭 (Set.range (W.K (Z ∘ e))) := by
  have sub : Set.range (W.K (Z ∘ e)) ⊆ Set.range (W.K Z) := by
    rintro _ ⟨a, rfl⟩
    exact ⟨fun p => a (e.symm p.1, p.2), by simpa using (W.K_reindex hZ e fun p => a (e.symm p.1, p.2)).symm⟩
  exact fun x hx z hz => h x (sub hx) z (sub hz)

theorem clean_of_config (h𝔭 : 𝔭.IsAdmissiblePlace R) {z} (hZ : R.Config Z z) (hZ' : R.Config Z' z)
    (h : W.Clean 𝔭 (Set.range (W.K Z))) : W.Clean 𝔭 (Set.range (W.K Z')) := by
  obtain ⟨g, hg⟩ := W.inv hZ.1 hZ'.1 (hZ.sameLaw hZ')
  exact W.clean_of_smul h𝔭 (hg (fun α _ v => v α) fun α => ⟨_, hZ.hasSize α⟩) h

theorem fam_pair {Z : Fin 2 → IntVariableSeq} {z} (hZ : R.Config Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) : Fam R ![Z 0 + Z 1, Z 0] := by
  have size : R.HasSize (Z 0 + (1 : IntegerSeq) • Z 1) (z 0) := hZ.hasSize_add zero_ne_one (by simpa using hz)
  have shear := (Fam.of_config hZ).shear (α := 1) (γ := 0) one_ne_zero (β := 1) (χ := 1) (Regime.exp_const 1)
    (.of_forall fun _ => one_ne_zero) ⟨z 0, by rwa [add_comm, one_smul _ (Z 0)]⟩
  convert shear.comp (Equiv.swap 0 1).toEmbedding using 1
  funext α
  fin_cases α <;> simp [add_comm]

theorem clean_pair_of_config (h𝔭 : 𝔭.IsAdmissiblePlace R) {Z Z' : Fin 2 → IntVariableSeq} {z} (hZ : R.Config Z z) (hZ' : R.Config Z' z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i))
    (h : W.Clean 𝔭 (Set.range (W.K ![Z 0 + Z 1, Z 0]))) : W.Clean 𝔭 (Set.range (W.K ![Z' 0 + Z' 1, Z' 0])) := by
  obtain ⟨g, hg⟩ := W.inv hZ.1 hZ'.1 (hZ.sameLaw hZ')
  have form : ∀ Y : Fin 2 → IntVariableSeq, (fun γ i ω => ![fun _ v => v 0 + v 1, fun _ (v : Fin 2 → ℤ) => v 0] γ i
      fun α => Y α i ω) = ![Y 0 + Y 1, Y 0] := fun Y => by
    funext γ
    fin_cases γ <;> rfl
  have move := hg ![fun _ v => v 0 + v 1, fun _ v => v 0] (by
    simpa only [fun γ => congrFun (form Z) γ] using (fam_pair hZ hz).1)
  rw [form, form] at move
  exact W.clean_of_smul h𝔭 move h

section Step
variable [DecidableEq σ] [DecidableEq τ] {α γ : σ} {u : IntegerSeq}

def StepAt (𝔭 : LimitPlaceIndex) (u : IntegerSeq) (Z : σ → IntVariableSeq) (α γ : σ) : Prop :=
  ∀ a, Interlace (fun j => a (α, j)) (fun j => a (γ, j)) →
    W.ν 𝔭 (W.K (Function.update Z α (Z α + u • Z γ)) a) = W.ν 𝔭 (W.K Z a)

theorem Fam.update_add (hZ : Fam R Z) (hne : α ≠ γ) (hs : ∃ y, R.HasSize (Z α + u • Z γ) y) :
    Fam R (Function.update Z α (Z α + u • Z γ)) := by
  simpa only [one_smul] using hZ.shear hne (β := 1) (χ := u) (Regime.exp_const 1) (.of_forall fun _ => one_ne_zero)
    (by simpa only [one_smul] using hs)

omit [DecidableEq σ] in
theorem nrm_K_eq (hZ : Fam R Z) (hZ' : Fam R Z') (a) : nrm (W.K Z' a) = nrm (W.K Z a) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, BoxCone.nrm_sq, BoxCone.nrm_sq, W.inner_cone_cone hZ, W.inner_cone_cone hZ']

theorem stepAt_of_dense (h𝔭 : 𝔭.IsAdmissiblePlace R) (hZ : Fam R Z) (hne : α ≠ γ) (hs : ∃ y, R.HasSize (Z α + u • Z γ) y)
    {T : Set (σ × Fin R.n → ℝ≥0)} (hT : {a | Interlace (fun j => a (α, j)) fun j => a (γ, j)} ⊆ closure T)
    (h : ∀ a ∈ T, W.ν 𝔭 (W.K (Function.update Z α (Z α + u • Z γ)) a) = W.ν 𝔭 (W.K Z a)) :
    W.StepAt 𝔭 u Z α γ := fun _ ha => by
  have ν : Continuous (W.ν 𝔭) := (LipschitzWith.mk_one fun x y => W.ν_lip 𝔭 x y h𝔭).continuous
  exact closure_minimal h
    (isClosed_eq (ν.comp (W.continuous_K (hZ.update_add hne hs))) (ν.comp (W.continuous_K hZ))) (hT ha)

theorem stepAt_reindex (hZ : Fam R Z) (e : τ ≃ σ) {α γ : τ} (hne : α ≠ γ)
    (hs : ∃ y, R.HasSize (Z (e α) + u • Z (e γ)) y) (h : W.StepAt 𝔭 u Z (e α) (e γ)) :
    W.StepAt 𝔭 u (Z ∘ e) α γ := fun a ha => by
  have step := h (fun p => a (e.symm p.1, p.2)) (by simpa using ha)
  rw [← W.K_reindex hZ e, ← W.K_reindex (hZ.update_add (e.injective.ne hne) hs) e,
    Function.update_comp_eq_of_injective _ e.injective] at step
  simpa using step

theorem stepAt_of_config (h𝔭 : 𝔭.IsAdmissiblePlace R) {z} (hZ : R.Config Z z) (hZ' : R.Config Z' z) (hne : α ≠ γ)
    (hs : ∃ y, R.HasSize (Z α + u • Z γ) y) (h : W.StepAt 𝔭 u Z α γ) : W.StepAt 𝔭 u Z' α γ := fun a ha => by
  obtain ⟨g, hg⟩ := W.inv hZ.1 hZ'.1 (hZ.sameLaw hZ')
  have form : ∀ Y : σ → IntVariableSeq, (fun δ i ω => (fun δ i (v : σ → ℤ) => if δ = α then v α + u i * v γ else v δ) δ i
      fun β => Y β i ω) = Function.update Y α (Y α + u • Y γ) := fun Y => by
    funext δ i ω
    by_cases hδ : δ = α <;> simp [hδ]
  have move := hg (fun δ i v => if δ = α then v α + u i * v γ else v δ) (by
    simpa only [← form Z] using ((Fam.of_config hZ).update_add hne hs).1) a
  have same : g • W.K Z a = W.K Z' a := hg (fun δ _ v => v δ) (fun δ => ⟨_, hZ.hasSize δ⟩) a
  rw [form, form] at move
  rw [← move, ← same, W.ν_g _ _ _ h𝔭, W.ν_g _ _ _ h𝔭, h a ha]
end Step

theorem busemann_ge_of_near (h𝔭 : 𝔭.IsAdmissiblePlace R) {z₀ zs x₀ xs c : W.X} {e : ℝ} (hn : nrm zs = nrm z₀) (hx : nrm x₀ ≤ nrm z₀)
    (h₀ : dist x₀ z₀ ≤ e) (hs : dist xs zs ≤ e) (hc : dist z₀ c ≤ e) (hcn : nrm c ≤ nrm z₀)
    (h : nrm x₀ ^ 2 - dist c x₀ * nrm x₀ ≤ W.auxiliaryFunction₃ 𝔭 xs (W.ν 𝔭 c)) :
    nrm z₀ ^ 2 - 6 * e * nrm z₀ ≤ W.auxiliaryFunction₃ 𝔭 zs (W.ν 𝔭 z₀) := by
  have he : 0 ≤ e := dist_nonneg.trans hc
  have hz : 0 ≤ nrm z₀ := dist_nonneg
  have low : nrm z₀ - e ≤ nrm x₀ := by
    linarith [dist_triangle_left z₀ 0 x₀]
  have near : dist c x₀ * nrm x₀ ≤ 2 * e * nrm z₀ :=
    mul_le_mul (by linarith [dist_triangle_left c x₀ z₀, dist_comm x₀ z₀]) hx dist_nonneg (by positivity)
  have class' := W.lipschitz_busemann_sub_le_dist_mul h𝔭 xs zs (W.ν 𝔭 c)
  have point := W.lipschitz_busemann_sub_le_norm_mul_dist h𝔭 zs (W.ν 𝔭 c) (W.ν 𝔭 z₀)
  rw [W.ν_nrm _ _ h𝔭] at class'
  rw [hn] at point
  have e₁ : dist xs zs * nrm c ≤ e * nrm z₀ := mul_le_mul hs hcn dist_nonneg he
  have e₂ : nrm z₀ * dist (W.ν 𝔭 c) (W.ν 𝔭 z₀) ≤ nrm z₀ * e :=
    mul_le_mul_of_nonneg_left ((W.ν_lip 𝔭 c z₀ h𝔭).trans ((dist_comm c z₀).trans_le hc)) hz
  nlinarith [sq_nonneg (nrm x₀ - nrm z₀), mul_le_mul_of_nonneg_left low hz]

end LimData
end AbcFoundations.Heights
