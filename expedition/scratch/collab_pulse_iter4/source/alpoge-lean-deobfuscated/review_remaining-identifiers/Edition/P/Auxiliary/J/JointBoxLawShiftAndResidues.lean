/- Reading edition
Shows that box laws and approximate independence survive shifting by bounded functions of
independent processes. Uniform prime-power residues and approximations are proved stable
under composition, scaling, shears and change of process.
-/

module

public import P.Auxiliary.P.PrimeWindowDensityFilter
public import P.Auxiliary.M.ModularEquidistributionTools

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.GrowthScaleModels

namespace GrowthScale
open ModularEquidistribution
variable {R : GrowthScale} {σ τ : Type} [Fintype σ] [Fintype τ]
theorem box_indep_add_small_shift {Z : IntegerProcess} {z} {V : τ → IntegerProcess} (h : R.BoxLaw Z z)
    (l : ∀ β i, Loc (V β i)) (hi : R.ApproxIndependent Z V) (f : ℕ → (τ → ℤ) → ℤ)
    (hb : ∃ C : ℝ, R.ImportedBelow (fun i ω => f i fun β => V β i ω) fun i => C * Real.exp (z i) / R.J i) :
    R.BoxLaw (fun i ω => Z i ω + f i fun β => V β i ω) z ∧
      R.ApproxIndependent (fun i ω => Z i ω + f i fun β => V β i ω) V := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨l₀, hz, -⟩ := level_iff.1 h
  have hLoc : ∀ i, Loc fun ω β => V β i ω := fun i => PrimeCoordinates.Loc.stack fun β => l β i
  refine JointlyUniformIndependent.level_and_indep_of_nearUniform (isBigO_of_le2 (IsInverseScaleError.add (nearUniformIndep_of_level h hi)
    (IsInverseScaleError.add (const_div_J_small (2 * |C|)) hC)) (fun _ => total_variation_nonneg _ _) ?_)
    (fun i => ((l₀ i).pair2 (hLoc i)).comp fun c => c.1 + f i c.2) l hz
  filter_upwards [eventually_J_pos] with i hIndexJ
  refine (tv_add_shift_le (l₀ i) (hLoc i) (z i) (f i) (C * Real.exp (z i) / R.J i)).trans_eq ?_
  rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hIndexJ]
  congr 2
  field_simp

theorem box_update_add_small_shift [DecidableEq σ] {Z : σ → IntegerProcess} {z : σ → ℕ → ℝ} (h : R.JointBoxLaw Z z)
    (α : σ) (f : ℕ → (σ → ℤ) → ℤ) (hf : ∀ i, DependsOn (f i) {α}ᶜ)
    (hb : ∃ C : ℝ, R.ImportedBelow (fun i ω => f i fun β => Z β i ω)
      fun i => C * Real.exp (z α i) / R.J i) :
    R.JointBoxLaw (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) z ∧
      R.ApproxEqualJointLaws Z (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) := by
  let e : {β // β ≠ α} ↪ σ := ⟨Subtype.val, Subtype.val_injective⟩
  have hf' : ∀ i (x : σ → ℤ), (f i fun β => if β = α then 0 else x β) = f i x :=
    fun i x => hf i fun β hβ => by simp_all
  obtain ⟨hs, hn⟩ := box_indep_add_small_shift (V := Z ∘ e) (h.coordinate2 α) (fun β => h.1 (e β))
    (h.approx_indep_of_other_coords α e fun β => β.2) (fun i x => f i fun β => if hβ : β = α then 0 else x ⟨β, hβ⟩)
    (by simpa [e, hf'] using hb)
  have hc : R.JointBoxLaw (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) z := by
    convert ((h.comp e).option hs hn).comp ⟨fun β => if hβ : β = α then none else some ⟨β, hβ⟩,
      fun β γ => by by_cases hβ : β = α <;> by_cases hγ : γ = α <;> simp_all⟩ using 1 <;>
      funext β <;> by_cases hβ : β = α <;> subst_vars <;> simp [*, e]
  exact ⟨hc, h.close_laws hc⟩

theorem box_indep_of_quotient_remainder {Z₁ Z₀ : IntegerProcess} {z} {V : τ → IntegerProcess} (l₁ : ∀ i, Loc (Z₁ i))
    (l₀ : ∀ i, Loc (Z₀ i)) (l : ∀ β i, Loc (V β i)) (hz : R.AdmissibleLogWidth z) (u : ℕ → ℕ)
    (hu : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧ R.J i * u i ≤ Real.exp (z i))
    (h : R.IsInverseScaleError fun i => totalVariationDistance (pairConsistencyIndicator.map fun ω => ((Z₁ i ω, Z₀ i ω), fun β => V β i ω))
      (((uniformExpIntervalMeasure (z i - Real.log (u i))).prod
        (ProbabilityTheory.uniformOn (Set.Ico (0 : ℤ) (u i)))).prod (pairConsistencyIndicator.map fun ω β => V β i ω))) :
    R.BoxLaw (constantLift u • Z₁ + Z₀) z ∧ R.ApproxIndependent (constantLift u • Z₁ + Z₀) V := by
  have l₂ : ∀ i, Loc fun ω => (Z₁ i ω, Z₀ i ω) := fun i => (l₁ i).pair2 (l₀ i)
  refine JointlyUniformIndependent.level_and_indep_of_nearUniform (isBigO_of_le2 (IsInverseScaleError.add h (small_of_J_mul_le_exp (hu.mono fun i hi => hi.2)))
    (fun _ => total_variation_nonneg _ _) ?_) (fun i => (l₂ i).comp fun c => (u i : ℤ) * c.1 + c.2) l hz
  filter_upwards [hu] with i hi
  have := isProbabilityMeasure_quotRemModel (z i) hi.1
  exact (tv_map_fst_le (l₂ i) (PrimeCoordinates.Loc.stack fun β => l β i) (quotRemModel (z i) (u i)) (uniformExpIntervalMeasure (z i))
    fun c => (u i : ℤ) * c.1 + c.2).trans (add_le_add le_rfl (tvDist_quotRemModel_reconstruct_le (z i) hi.1))

theorem JointBoxLaw.modular_uniform_below_budget {Z : σ → IntegerProcess} {z} (h : R.JointBoxLaw Z z) : R.UniformResiduesBelowDepth Z fun α => R.budget (z α) := by
  intro Q h1 hE hQ
  have hα : ∀ α, R.IsInverseScaleError fun i =>
      totalVariationDistance ((uniformExpIntervalMeasure (z α i)).map fun x => x % (Q α i : ℤ)) (uniformMod (Q α i)) := fun α => by
    rcases hQ α with e | e
    · exact zero_is_small.congr' (Eventually.of_forall fun i => by
      simp only [e, Pi.one_apply, Nat.cast_one, map_mod_one_eq_uniformMod_one, total_variation_self])
    · exact (small_of_J_mul_le_exp (eventually_J_mul_le_exp (h.2.1 α) (h1 α) (hE α) e)).mono
        (fun _ => total_variation_nonneg _ _) fun i => tvDist_box_mod_le _ (h1 α i)
  exact (h.2.2.add (IsInverseScaleError.sum2 hα)).mono (fun _ => total_variation_nonneg _ _) fun i =>
    (tv_mod_le (h.1 · i) _ (fun α => by exact_mod_cast h1 α i) _).trans
      (add_le_add le_rfl (tvDist_pi_box_mod_le_sum _ _ (h1 · i)))

theorem UniformResiduesBelowDepth.comp {Z : σ → IntegerProcess} {t} (h : R.UniformResiduesBelowDepth Z t) (l : ∀ α i, Loc (Z α i)) (e : τ ↪ σ) :
    R.UniformResiduesBelowDepth (Z ∘ e) (t ∘ e) := by
  intro Q h1 hE hQ
  have ext : ∀ P : σ → (ℕ → ℕ) → Prop, (∀ b, P (e b) (Q b)) → (∀ α, P α 1) →
      ∀ α, P α (Function.extend e Q 1 α) := fun P hb h1 α => by
    classical
    rw [Function.extend_def]
    split_ifs with h
    · have := hb h.choose
      rwa [h.choose_spec] at this
    exact h1 α
  have hExt := ext (fun _ q => ∀ i, 1 ≤ q i) h1 fun _ _ => le_rfl
  refine (h _ hExt (ext (fun _ q => R.ExpBounded (constantLift q)) hE fun _ => R.exponential_bound_const 1)
    (ext (fun α q => q = 1 ∨ R.budget (fun i => Real.log (q i)) < t α) hQ fun _ => Or.inl rfl)).mono
    (fun _ => total_variation_nonneg _ _) fun i => ?_
  have := fun α => isProbabilityMeasure_uniformMod (u := Function.extend e Q 1 α i) (by exact_mod_cast hExt α i)
  have h' := tv_map_le
    (PrimeCoordinates.Loc.stack fun α => (l α i).comp (· % (Function.extend e Q 1 α i : ℤ)))
    (fun x b => x (e b)) (Measure.pi fun α => uniformMod (Function.extend e Q 1 α i))
  rw [map_pi_comp_embedding] at h'
  simpa only [e.injective.extend_apply, Function.comp_apply] using h'

private theorem joint_box_law_of_mod_replacement {X Y W : IntegerProcess} {x y} (h : R.JointBoxLaw ![X, Y] ![x, y]) (hW : R.BoxLaw W x)
    (Q : ℕ → ℕ) (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (x i))
    (hi : ∀ i, ProbabilityTheory.IndepFun (W i) (fun ω => (X i ω, fun _ : Unit => Y i ω)) pairConsistencyIndicator) :
    R.JointBoxLaw ![constantLift Q • (fun i ω => W i ω / (Q i : ℤ)) + fun i ω => X i ω % (Q i : ℤ), Y]
      ![x, y] := by
  have hj : JointlyUniformIndependent R X x fun _ : Unit => Y :=
    nearUniformIndep_of_level (h.coordinate2 0) (h.approx_indep_of_other_coords 0 (fun _ => 1) (by decide))
  have hd := small_of_J_mul_le_exp (hQ.mono fun _ h => h.2)
  obtain ⟨h₁, h₂⟩ := box_indep_of_quotient_remainder (fun i => (hW.1 () i).comp (· / (Q i : ℤ)))
    (fun i => (h.1 0 i).comp (· % (Q i : ℤ))) (fun _ => h.1 1) (hW.2.1 ()) Q hQ
    (isBigO_of_le2 ((hW.box_total_variation_is_small.add hd).add (IsInverseScaleError.add hj hd)) (fun _ => total_variation_nonneg _ _)
      (hQ.mono fun i hq =>
        tv_div_mod_le (hW.1 () i) (h.1 0 i) (PrimeCoordinates.Loc.stack fun _ => h.1 1 i) (x i) hq.1 (hi i)))
  exact pair_level_of_indep h₁ (h.coordinate2 1) h₂

theorem exists_common_congruent_coordinate {X Y X₂ Y₂ : IntegerProcess} {x y} (h : R.JointBoxLaw ![X, Y] ![x, y])
    (h₂ : R.JointBoxLaw ![X₂, Y₂] ![x, y]) (Q : ℕ → ℕ)
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (x i)) (hX : R.CompatibleOrder Q X X₂) :
    ∃ X₃, R.JointBoxLaw ![X₃, Y] ![x, y] ∧ R.JointBoxLaw ![X₃, Y₂] ![x, y] ∧ R.CompatibleOrder Q X X₃ ∧
      R.CompatibleOrder Q X₃ X₂ := by
  obtain ⟨W, hW, hi⟩ := remove_basic_tensor (Z := Sum.elim ![X, Y] ![X₂, Y₂])
    (fun | .inl a => h.1 a | .inr a => h₂.1 a) (h.2.1 0)
  have c₁ := joint_box_law_of_mod_replacement h hW Q hQ fun i => (hi i).comp (φ := id)
    (ψ := fun v : Fin 2 ⊕ Fin 2 → ℤ => (v (.inl 0), fun _ : Unit => v (.inl 1)))
    measurable_id Measurable.of_discrete
  have c₂ := joint_box_law_of_mod_replacement h₂ hW Q hQ fun i => (hi i).comp (φ := id)
    (ψ := fun v : Fin 2 ⊕ Fin 2 → ℤ => (v (.inr 0), fun _ : Unit => v (.inr 1)))
    measurable_id Measurable.of_discrete
  have e : ∀ i ω, X i ω ≡ (constantLift Q • (fun i ω => W i ω / (Q i : ℤ)) + fun i ω => X i ω % (Q i : ℤ))
      i ω [ZMOD Q i] := fun i ω => by simp [Int.ModEq]
  refine ⟨_, c₁, c₂.of_close_laws ?l (close_laws_of_small_disagreement c₂.1 ?l fun α => ?_),
    IsInverseScaleError.mono hX (fun _ => measureReal_nonneg) fun i =>
      measureReal_mono fun ω hω => (hω (e i ω)).elim,
    IsInverseScaleError.mono hX (fun _ => measureReal_nonneg) fun i =>
      measureReal_mono fun ω hω h' => hω ((e i ω).symm.trans h')⟩
  · intro α; fin_cases α; exacts [c₁.1 0, h₂.1 1]
  fin_cases α
  exacts [IsInverseScaleError.mono hX (fun _ => measureReal_nonneg) fun i =>
    measureReal_mono fun ω hω h' => hω (by simp [h'.eq]), ApproxEqualProcesses.refl2 _]

section Bounds5
variable [DecidableEq σ] [DecidableEq τ]
theorem exists_residue_witness {Z : σ → IntegerProcess} (l : ∀ α i, Loc (Z α i)) (h : R.UniformPrimePowerResidues Z) :
    ∃ E, R.PrimePowerApproximation Z E := by
  choose E hE using fun p : ℕ × Nat.Primes =>
    exists_uniform_coupling (q := (p.2 : ℕ) ^ R.n) fun α => l α p.1
  exact ⟨E, Eventually.of_forall fun p => (hE p).1, isBigO_of_le2 (equidist_iff.1 h)
    (fun _ => prob_nonneg _) (Eventually.of_forall fun p => (hE p).2)⟩

theorem PrimePowerApproximation.modular_equidistribution {Z : σ → IntegerProcess} {E} (h : R.PrimePowerApproximation Z E) (l : ∀ α i, Loc (Z α i)) :
    R.UniformPrimePowerResidues Z :=
  equidist_iff.2 (isBigO_of_le2 h.2 (fun _ => total_variation_nonneg _ _)
    (h.1.mono fun p hp => tv_mod_le_prob_ne (fun α => l α p.1) hp))

theorem PrimePowerApproximation.comp {Z : σ → IntegerProcess} {E} (h : R.PrimePowerApproximation Z E) (e : τ ↪ σ) :
    R.PrimePowerApproximation (Z ∘ e) fun p => E p ∘ e :=
  tags_map_surjective h (fun _ => AddMonoidHom.mk' (· ∘ e) fun _ _ => rfl)
    (Eventually.of_forall fun _ => e.injective.surjective_comp_right) fun _ _ => rfl

theorem PrimePowerApproximation.smul {Z : σ → IntegerProcess} {E} (h : R.PrimePowerApproximation Z E) (l : ∀ α i, Loc (Z α i)) (g : ProjectiveVarieties2) :
    R.PrimePowerApproximation (fun α => g • Z α) fun p α => rename2 (g p.1) (E p α) := by
  refine ⟨h.1.mono fun p hp => hp.rename2 (g p.1), h.2.congr' ?_ EventuallyEq.rfl⟩
  filter_upwards [h.1] with p hp
  exact (PrimeCoordinates.prob_rename (g p.1) ((hp.1.pair2 (PrimeCoordinates.Loc.stack fun α => l α p.1)).comp
    fun c => ∃ α, c.1 α ≠ (c.2 α : ZMod _))).symm

theorem PrimePowerApproximation.of_small_disagreement {Z Z' : σ → IntegerProcess} {E} (h : R.PrimePowerApproximation Z E) (e : ∀ α, R.ApproxEqualProcesses (Z α) (Z' α)) :
    R.PrimePowerApproximation Z' E := by
  refine ⟨h.1, isBigO_of_le2 (h.2.add ((IsInverseScaleError.sum2 e).comp_tendsto R.tendsto_fst_primesFilter)) (fun _ => prob_nonneg _)
    (Eventually.of_forall fun p => le_trans ?_ ((measureReal_union_le _ _).trans
      (add_le_add le_rfl (measureReal_iUnion_fintype_le _))))⟩
  refine measureReal_mono fun ω ⟨α, hα⟩ => ?_
  by_cases hz : Z α p.1 ω = Z' α p.1 ω
  · exact Or.inl ⟨α, hz ▸ hα⟩
  · exact Or.inr (Set.mem_iUnion.2 ⟨α, hz⟩)

theorem PrimePowerApproximation.shearMatrix {Z : σ → IntegerProcess} {E} (h : R.PrimePowerApproximation Z E) {α γ : σ} (hNonzero : α ≠ γ) {β χ : IntegerSequence}
    (hβ : R.ExpBounded β) (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) :
    R.PrimePowerApproximation (Function.update Z α (β • Z α + χ • Z γ)) fun p =>
      Function.update (E p) α fun ω => (β p.1 : ZMod _) * E p α ω + (χ p.1 : ZMod _) * E p γ ω := by
  have e := tags_map_surjective (Z' := Function.update Z α (β • Z α + χ • Z γ)) h
    (fun p => rowOp α γ (β p.1 : ZMod ((p.2 : ℕ) ^ R.n)) (χ p.1))
    ((eventually_isUnit_mod hβ h0).mono fun p hp => rowOp_surjective hNonzero hp _) fun p ω => by
      funext δ; by_cases hδ : δ = α <;> simp [rowOp, hδ]
  convert e using 2 with p
  funext δ ω
  by_cases hδ : δ = α <;> simp [rowOp, hδ]

end Bounds5

theorem JointBoxLaw.prime_power_equidistribution {Z : σ → IntegerProcess} {z : σ → ℕ → ℝ} (h : R.JointBoxLaw Z z) : R.UniformPrimePowerResidues Z := by
  refine equidist_iff.2 (isBigO_of_le2 ((h.2.2.add (IsInverseScaleError.sum2 fun (_ : σ) => const_div_J_small 2)).comp_tendsto
    R.tendsto_fst_primesFilter) (fun _ => total_variation_nonneg _ _) ?_)
  filter_upwards [eventually_J_mul_pow_le_exp, R.tendsto_fst_primesFilter.eventually eventually_J_pos,
    eventually_all.2 fun α => R.tendsto_fst_primesFilter.eventually (h.2.1 α).1] with p hq hIndexJ hz
  have h1 : 1 ≤ (p.2 : ℕ) ^ R.n := Nat.one_le_pow _ _ p.2.2.pos
  refine (tv_mod_le (h.1 · p.1) _ (fun _ => by exact_mod_cast h1) _).trans (add_le_add le_rfl
    ((tvDist_pi_box_mod_le_sum (z · p.1) _ fun _ => h1).trans (Finset.sum_le_sum fun α _ =>
      (tvDist_box_mod_le _ h1).trans ((div_le_div_iff₀ (Real.exp_pos _) hIndexJ).2 ?_))))
  nlinarith [hq.trans (Real.exp_le_exp.2 (hz α))]

theorem UniformPrimePowerResidues.comp {Z : σ → IntegerProcess} (h : R.UniformPrimePowerResidues Z) (l : ∀ α i, Loc (Z α i)) (e : τ ↪ σ) :
    R.UniformPrimePowerResidues (Z ∘ e) := by
  refine isBigO_of_le2 h (fun _ => total_variation_nonneg _ _) ?_
  filter_upwards [eventually_prime] with p hp
  have := isProbabilityMeasure_uniformMod (u := (p.2 : ℤ) ^ R.n) (one_le_pow₀ (by exact_mod_cast hp.one_lt.le))
  have h' := tv_map_le (PrimeCoordinates.Loc.stack fun α => (l α p.1).comp (· % (p.2 : ℤ) ^ R.n))
    (fun x b => x (e b)) (Measure.pi fun _ => uniformMod ((p.2 : ℤ) ^ R.n))
  rwa [map_pi_comp_embedding] at h'

theorem UniformPrimePowerResidues.of_close_laws {Z Z' : σ → IntegerProcess} (h : R.UniformPrimePowerResidues Z) (l : ∀ α i, Loc (Z α i))
    (l' : ∀ α i, Loc (Z' α i)) (hl : R.ApproxEqualJointLaws Z Z') : R.UniformPrimePowerResidues Z' := by
  refine isBigO_of_le2 ((IsBigO.comp_tendsto hl.symm R.tendsto_fst_primeFilter).add h) (fun _ => total_variation_nonneg _ _) ?_
  filter_upwards [eventually_prime] with p hp
  have := isProbabilityMeasure_uniformMod (u := (p.2 : ℤ) ^ R.n) (one_le_pow₀ (by exact_mod_cast hp.one_lt.le))
  have h' := tv_map_le (PrimeCoordinates.Loc.stack (l' · p.1)) (fun x α => x α % (p.2 : ℤ) ^ R.n)
    (pairConsistencyIndicator.map fun ω α => Z α p.1 ω)
  rw [map_map_loc (PrimeCoordinates.Loc.stack (l · p.1))] at h'
  exact (total_variation_triangle _ _ _).trans (add_le_add h' le_rfl)

theorem UniformPrimePowerResidues.shearMatrix [DecidableEq σ] {Z : σ → IntegerProcess} (h : R.UniformPrimePowerResidues Z) (l : ∀ α i, Loc (Z α i))
    {α γ : σ} (hNonzero : α ≠ γ) {β χ : IntegerSequence} (hβ : R.ExpBounded β) (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) :
    R.UniformPrimePowerResidues (Function.update Z α (β • Z α + χ • Z γ)) := by
  obtain ⟨E, hE⟩ := exists_residue_witness l h
  refine (hE.shearMatrix hNonzero hβ h0).modular_equidistribution fun δ i => ?_
  by_cases hδ : δ = α
  · rw [hδ, Function.update_self]
    exact ((l α i).pair2 (l γ i)).comp fun c => β i * c.1 + χ i * c.2
  · rw [Function.update_of_ne hδ]
    exact l δ i

end GrowthScale

end AuxiliaryTheory.GrowthScaleModels
