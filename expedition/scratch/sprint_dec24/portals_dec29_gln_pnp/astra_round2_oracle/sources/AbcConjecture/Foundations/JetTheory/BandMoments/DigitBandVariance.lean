module

public import AbcConjecture.Foundations.JetTheory.BandMoments.Basic

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} [W.IsDense] (D : Digits W)
namespace Digits
variable {σ : Type} [Fintype σ] [DecidableEq σ] {β : σ → ℝ → ℝ≥0} (hβ : ∀ α, IsBoundedBorelProfile p (β α))
  {E : Option σ → NameSampleSpace → ZMod p} (hE : Unif fun ω o => E o ω) {γ γ' : ℝ → ℝ≥0} (a : ℝ)

def sqRest (β : σ → ℝ → ℝ≥0) (E : Option σ → NameSampleSpace → ZMod p) (a : ℝ) (γ : ℝ → ℝ≥0) : ℝ :=
  Fil.sqOn (D.band γ (E none)) (D.bandBoxSum β fun α => E (some α)) a

include hβ hE
omit [W.IsDense] in
private theorem fix_rest : Fix (fun ω α => E (some α) ω) (D.bandBoxSum β fun α => E (some α)) :=
  D.fix_bandSum hβ (hE.reindex (Option.some_injective σ))

omit [W.IsDense] in
theorem sqRest_conj (hγ : IsBoundedBorelProfile p γ) {E' : Option σ → NameSampleSpace → ZMod p} (hE' : Unif fun ω o => E' o ω) :
    D.sqRest β E a γ = D.sqRest β E' a γ := by
  obtain ⟨g, hg⟩ := hE.exists_conj hE'
  rw [sqRest, ← sqOn_g g, D.eqv γ hγ g _ (hE.one none), D.smul_bandSum g hβ (hE.reindex (Option.some_injective σ))]
  simp only [hg, sqRest]

private theorem exists_flat_rest (hγ : IsBoundedBorelProfile p γ) (hγ' : IsBoundedBorelProfile p γ') :
    ∃ (ν : Measure (Bool ⊕ σ → ℝ)) (_ : IsFiniteMeasure ν) (Φ : Fil.Flat (W.M.Sub Unit) ν) (f f' g : _ → ℝ),
      Φ.Rep f (D.band γ (E none)) ∧ Φ.Rep f' (D.band γ' (E none)) ∧ Φ.Rep g (D.bandBoxSum β fun α => E (some α)) := by
  obtain ⟨ν, fin, Φ, rep⟩ := D.exists_flat hE (J := Bool ⊕ σ) (Sum.elim (fun _ => none) some)
    (Sum.elim (fun b => cond b γ γ') β) (by rintro (⟨_ | _⟩ | α); exacts [hγ', hγ, hβ α])
  exact ⟨ν, fin, Φ, _, _, _, rep (.inl true), rep (.inl false), rep_finsetBox _ fun α => rep (.inr α)⟩

theorem sqRest_smul (hγ : IsBoundedBorelProfile p γ) (c : ℝ≥0) : D.sqRest β E a (c • γ) = c ^ 2 * D.sqRest β E a γ := by
  obtain ⟨ν, _, Φ, f, -, g, rf, -, rg⟩ := D.exists_flat_rest hβ hE hγ hγ
  rw [sqRest, D.smul hγ (hE.one none), Fil.Flat.sqOn_smul rf rg, sqRest]

theorem sqRest_lip (hγ : IsBoundedBorelProfile p γ) (hγ' : IsBoundedBorelProfile p γ') :
    |√(D.sqRest β E a γ) - √(D.sqRest β E a γ')| ≤ dist (D.band γ (E none)) (D.band γ' (E none)) := by
  obtain ⟨ν, _, Φ, f, f', g, rf, rf', rg⟩ := D.exists_flat_rest hβ hE hγ hγ'
  exact Fil.Flat.abs_sqrt_sqOn_sub_le rf rf' rg a

theorem sqRest_add (hγ : IsBoundedBorelProfile p γ) (hγ' : IsBoundedBorelProfile p γ') (h : ∀ μ, γ μ * γ' μ = 0) :
    D.sqRest β E a (γ + γ') = D.sqRest β E a γ + D.sqRest β E a γ' := by
  obtain ⟨ν, _, Φ, f, f', g, rf, rf', rg⟩ := D.exists_flat_rest hβ hE hγ hγ'
  have rest := D.fix_rest hβ hE
  rw [sqRest, D.add hγ hγ' (hE.one none)]
  refine D.sqOn_box hγ (hE.one none) hE.1 (D.fix_band_of_unif hγ' hE none)
    (rest.mono fun _ _ e => funext fun α => congrFun e (some α)) ?_
    (D.inner_band_eq_zero_of_fix hγ hE (fun α => Option.some_ne_none α) rest) rf rf' rg a
  simp only [D.inner_band_eq_integral hγ hγ' (hE.one none), ← NNReal.coe_mul, h, NNReal.coe_zero, integral_zero]

theorem sqRest_one : D.sqRest β E a 1 = val ((D.bandBoxSum β fun α => E (some α)).step a) * Real.log p := by
  rw [sqRest, D.one _ (hE.one none),
    Fil.sqOn_of_indep (val_step_inf_eq_mul (hE.indep_of_ne fun α => Option.some_ne_none α) (D.fix_rest hβ hE)),
    norm_sq_varFiltration (hE.one none).1, (hE.one none).H, ZMod.card]

private abbrev twoOne (σ : Type) : Option σ → ℕ
  | none => 2
  | some _ => 1

theorem sqRest_rot (hγ : IsBoundedBorelProfile p γ) : D.sqRest β E a (γ ∘ rot p √2) = D.sqRest β E a γ := by
  have hr : IsBoundedBorelProfile p (γ ∘ rot p √2) := hγ.rot (Real.sqrt_pos.2 two_pos)
  obtain ⟨E', hE'⟩ := exists_unif_family p (Σ o, Fin (twoOne σ o))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', -, hx⟩ := D.power (twoOne σ) (by rintro (_ | _) <;> simp) hE hE'
  let i : Fin 2 → Option σ → Σ o, Fin (twoOne σ o) := fun l o => o.elim ⟨none, l⟩ fun α => ⟨some α, 0⟩
  have hi : ∀ l, Function.Injective (i l) := fun l =>
    Function.LeftInverse.injective (g := Sigma.fst) (by rintro (_ | _) <;> rfl)
  have unif := fun l => hE'.reindex (hi l)
  set y := D.bandBoxSum β fun α => E' ⟨some α, 0⟩ with hy
  have fy : Fix (fun ω α => E' ⟨some α, 0⟩ ω) y := D.fix_rest hβ (unif 0)
  have transfer : D.sqRest β E a γ = Fil.sqOn ((NNReal.sqrt 2)⁻¹ • finsetBoxSum Finset.univ fun l : Fin 2 =>
      D.band (γ ∘ rot p √2) (E' ⟨none, l⟩)) y a := by
    have left : FiniteLengthSystem.mapFiltration₂ φ hφ (finsetBoxSum Finset.univ fun α => x (some α, ⟨β α, hβ α⟩)) = D.bandBoxSum β fun α => E (some α) := by
      rw [mapFiltration_finsetBox]
      exact congrArg _ (funext fun α => (hx (some α) ⟨β α, hβ α⟩).1)
    have right : FiniteLengthSystem.mapFiltration₂ ψ hψ (finsetBoxSum Finset.univ fun α => x (some α, ⟨β α, hβ α⟩)) = y := by
      rw [mapFiltration_finsetBox]
      refine congrArg _ (funext fun α => (hx (some α) ⟨β α, hβ α⟩).2.trans ?_)
      simpa [finsetBoxSum] using D.band_comp_rotation_of_even_pow (hβ α) (hE'.one _) (q := 1) (n := 0) rfl
    rw [sqRest, ← (hx none ⟨γ, hγ⟩).1, ← left, sqOn_mapFiltration, ← sqOn_mapFiltration ψ hψ, right, (hx none ⟨γ, hγ⟩).2]
    simp only [Nat.cast_ofNat]
  obtain ⟨ν, _, Φ, rep⟩ := D.exists_flat hE' id (fun j => j.1.elim (γ ∘ rot p √2) β)
    (by rintro ⟨_ | α, l⟩; exacts [hr, hβ α])
  have ry : Φ.Rep _ y := rep_finsetBox _ fun α => rep ⟨some α, 0⟩
  have rx : ∀ l : Fin 2, Φ.Rep (fun ω => ω ⟨none, l⟩) (D.band (γ ∘ rot p √2) (E' ⟨none, l⟩)) := fun l => rep ⟨none, l⟩
  have r₀ := rx 0
  have r₁ := rx 1
  have rsum := rep_finsetBox Finset.univ rx
  have two : (finsetBoxSum Finset.univ fun l : Fin 2 => D.band (γ ∘ rot p √2) (E' ⟨none, l⟩)) =
      D.band (γ ∘ rot p √2) (E' ⟨none, 0⟩) ⊞₂ D.band (γ ∘ rot p √2) (E' ⟨none, 1⟩) :=
    Fil.Flat.unique (by simpa only [Fin.sum_univ_two] using rsum) (Φ.add r₀ r₁)
  have orth : ip (D.band (γ ∘ rot p √2) (E' ⟨none, 0⟩)) (D.band (γ ∘ rot p √2) (E' ⟨none, 1⟩)) = 0 :=
    D.inner_band_eq_zero_of_fix hr hE' (i := fun _ : Unit => ⟨none, 1⟩) (by simp)
      (((D.eqv _ hr).fix (hE'.one _)).mono fun _ _ e => congrFun e ())
  rw [transfer, two, Fil.Flat.sqOn_smul (Φ.add r₀ r₁) ry, D.sqOn_box hr (hE'.one _) hE'.1 (D.fix_band_of_unif hr hE' _)
    (fy.mono fun _ _ e => funext fun α => congrFun e _) orth (D.inner_band_eq_zero_of_fix hr hE' (by simp) fy) r₀ r₁ ry]
  have e₀ := D.sqRest_conj hβ hE a hr (unif 0)
  have e₁ := D.sqRest_conj hβ hE a hr (unif 1)
  change _ = _ * (D.sqRest β (fun o => E' (i 0 o)) a _ + D.sqRest β (fun o => E' (i 1 o)) a _)
  rw [← e₀, ← e₁, NNReal.coe_inv, inv_pow, ← NNReal.coe_pow, NNReal.sq_sqrt, NNReal.coe_ofNat]
  ring

omit hβ in
private theorem nrm_indicator {I : Set ℝ} (hI : MeasurableSet I) :
    nrm (D.band (I.indicator 1) (E none)) ^ 2 = D.m.real I := by
  have prof : IsBoundedBorelProfile p (I.indicator 1) := (IsBoundedBorelProfile.const 1).indicator hI
  rw [← coneInner_self, D.inner_band_eq_integral prof prof (hE.one none), ← integral_indicator_one hI]
  congr 1
  ext μ
  by_cases hμ : μ ∈ I <;> simp [hμ]

theorem sqRest_indicator (hp : 3 ≤ p) {I : Set ℝ} (hI : MeasurableSet I) :
    D.sqRest β E a (I.indicator 1) = val ((D.bandBoxSum β fun α => E (some α)).step a) * D.m.real I := by
  have := D.m_finite
  have prof : ∀ {I : Set ℝ}, MeasurableSet I → IsBoundedBorelProfile p (I.indicator 1) := (IsBoundedBorelProfile.const 1).indicator
  have le : ∀ I, MeasurableSet I → D.sqRest β E a (I.indicator 1) ≤ D.m.real I := fun I hI =>
    (Fil.sqOn_le _ _ _).trans_eq (D.nrm_indicator hE hI)
  obtain ⟨ν, _, hν⟩ := exists_measure_of_le D.m (fun I => D.sqRest β E a (I.indicator 1))
    (fun _ _ => Fil.sqOn_nonneg _ _ _) le fun I I' hI hI' hd => by
      rw [Set.indicator_union_of_disjoint hd, ← D.sqRest_add hβ hE a (prof hI) (prof hI') fun μ => by
        rw [← Set.inter_indicator_mul, hd.inter_eq, Set.indicator_empty]]
      rfl
  have total := hν _ .univ
  rw [Set.indicator_univ, D.sqRest_one hβ hE] at total
  obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, val ((D.bandBoxSum β fun α => E (some α)).step a) = s := ⟨⟨_, RkLat.val_nonneg _⟩, rfl⟩
  rw [hs] at total ⊢
  rw [← hν I hI]
  rcases eq_or_ne s 0 with rfl | h0
  · exact le_antisymm ((measureReal_mono I.subset_univ).trans_eq (by simpa using total))
      (by simp)
  have supp : ν (Set.Ico 1 (p : ℝ))ᶜ = 0 := (measureReal_eq_zero_iff).1 (le_antisymm (by
    rw [hν _ measurableSet_Ico.compl]
    exact (le _ measurableSet_Ico.compl).trans_eq ((measureReal_eq_zero_iff).2 D.m_supp)) measureReal_nonneg)
  have inv : ν.map (rot p √2) = ν := Measure.ext fun I hI => (measureReal_eq_measureReal_iff).1 (by
    rw [map_measureReal_apply (measurable_rot _) hI, hν _ (measurable_rot _ hI), hν _ hI,
      ← D.sqRest_rot hβ hE a (prof hI)]
    rfl)
  have eq := eq_logMeasure_of_rotation hp (s⁻¹ • ν) (by rw [Measure.smul_apply, supp, _root_.smul_zero])
    (by rw [measureReal_nnreal_smul_apply, total, NNReal.coe_inv, inv_mul_cancel_left₀ (NNReal.coe_ne_zero.2 h0)])
    (by rw [Measure.map_smul _ (measurable_rot _).aemeasurable, inv])
  rw [D.m_log hp, ← eq, measureReal_nnreal_smul_apply, NNReal.coe_inv, mul_inv_cancel_left₀ (NNReal.coe_ne_zero.2 h0)]

private theorem sqRest_simpleFunc (hp : 3 ≤ p) (f : SimpleFunc ℝ ℝ≥0) :
    D.sqRest β E a f = val ((D.bandBoxSum β fun α => E (some α)).step a) * nrm (D.band f (E none)) ^ 2 := by
  induction f using SimpleFunc.induction with
  | @const c I hI =>
    have e : ⇑(SimpleFunc.piecewise I hI (SimpleFunc.const ℝ c) (SimpleFunc.const ℝ 0)) = c • I.indicator 1 := by
      ext μ
      by_cases hμ : μ ∈ I <;> simp [hμ]
    have prof : IsBoundedBorelProfile p (I.indicator 1) := (IsBoundedBorelProfile.const 1).indicator hI
    rw [e, D.sqRest_smul hβ hE a prof, D.smul prof (hE.one none), nrm_smul, mul_pow, D.nrm_indicator hE hI,
      D.sqRest_indicator hβ hE a hp hI]
    ring
  | @add f g hd hf hg =>
    have pf : IsBoundedBorelProfile p f := isBoundedBorelProfile_simpleFunc f
    have pg : IsBoundedBorelProfile p g := isBoundedBorelProfile_simpleFunc g
    have zero : ∀ μ, f μ * g μ = 0 := fun μ => by
      by_contra h
      exact Set.disjoint_left.1 hd (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)
    rw [SimpleFunc.coe_add, D.sqRest_add hβ hE a pf pg zero, hf, hg, D.add pf pg (hE.one none), nrm_box_sq,
      D.inner_band_eq_integral pf pg (hE.one none)]
    simp only [← NNReal.coe_mul, zero, NNReal.coe_zero, integral_zero]
    ring

theorem sqRest_eq (hp : 3 ≤ p) (hγ : IsBoundedBorelProfile p γ) :
    D.sqRest β E a γ = val ((D.bandBoxSum β fun α => E (some α)).step a) * nrm (D.band γ (E none)) ^ 2 := by
  have := D.m_finite
  obtain ⟨f, hf⟩ := hγ.exists_simpleFunc D.m_supp
  have near : Tendsto (fun n => dist (D.band (f n) (E none)) (D.band γ (E none))) atTop (𝓝 0) := by
    simpa only [← D.dist_sq (isBoundedBorelProfile_simpleFunc _) hγ (hE.one none), Real.sqrt_sq dist_nonneg, Real.sqrt_zero]
      using hf.sqrt
  have lim₁ : Tendsto (fun n => √(D.sqRest β E a (f n))) atTop (𝓝 √(D.sqRest β E a γ)) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => D.sqRest_lip hβ hE a (isBoundedBorelProfile_simpleFunc _) hγ) near)
  have lim₂ := ((((tendsto_iff_dist_tendsto_zero.2 near).dist (tendsto_const_nhds (x := 0))).pow 2).const_mul
    (val ((D.bandBoxSum β fun α => E (some α)).step a))).sqrt
  simp only [D.sqRest_simpleFunc hβ hE a hp] at lim₁
  exact (Real.sqrt_inj (Fil.sqOn_nonneg _ _ _) (mul_nonneg (RkLat.val_nonneg _) (sq_nonneg _))).1
    (tendsto_nhds_unique lim₁ lim₂)
end Digits

end AbcFoundations.JetTheory
