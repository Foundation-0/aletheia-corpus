module

public import AbcConjecture.Foundations.Heights.Variables.MostPrimes
public import AbcConjecture.Foundations.Heights.ShearDivision.Residues

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights

namespace Regime
open ShearDivision
variable {R : Regime} {σ τ : Type} [Fintype σ] [Fintype τ]
theorem hasSize_nearlyIndependent_add_small {Z : IntVariableSeq} {z} {V : τ → IntVariableSeq} (h : R.HasSize Z z) (l : ∀ β i, Loc (V β i)) (hi : R.NearlyIndependent Z V)
    (f : ℕ → (τ → ℤ) → ℤ)
    (hb : ∃ C : ℝ, R.Below (fun i ω => f i fun β => V β i ω) fun i => C * Real.exp (z i) / R.J i) :
    R.HasSize (fun i ω => Z i ω + f i fun β => V β i ω) z ∧ R.NearlyIndependent (fun i ω => Z i ω + f i fun β => V β i ω) V := by
  obtain ⟨C, hb⟩ := hb
  obtain ⟨lZ, hz, -⟩ := hasSize_iff.1 h
  have lV := fun i => JetTheory.Loc.pi fun β => l β i
  refine Joint.hasSize_nInd ?_ (fun i => ((lZ i).pair (lV i)).comp fun c => c.1 + f i c.2) l hz
  refine isBigO_of_nonneg_of_le (IsBigO.add (joint_of h hi) (IsBigO.add (negligible_const_div (2 * |C|)) hb)) (fun _ => totalVariation_nonneg _ _) ?_
  filter_upwards [eventually_J_pos] with i hJ
  refine (totalVariation_joint_shear_le (lZ i) (lV i) (z i) (f i) (C * Real.exp (z i) / R.J i)).trans (le_of_eq ?_)
  rw [abs_div, abs_mul, abs_of_pos hJ, abs_of_pos (Real.exp_pos _)]
  congr 2
  field_simp
theorem config_update_add_small [DecidableEq σ] {Z : σ → IntVariableSeq} {z : σ → ℕ → ℝ} (h : R.Config Z z) (α : σ)
    (f : ℕ → (σ → ℤ) → ℤ) (hf : ∀ i, DependsOn (f i) {α}ᶜ)
    (hb : ∃ C : ℝ, R.Below (fun i ω => f i fun β => Z β i ω) fun i => C * Real.exp (z α i) / R.J i) :
    R.Config (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) z ∧
      R.SameLaw Z (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) := by
  let e : {β // β ≠ α} ↪ σ := Function.Embedding.subtype _
  let g : ℕ → ({β // β ≠ α} → ℤ) → ℤ := fun i v => f i fun β => if hβ : β = α then 0 else v ⟨β, hβ⟩
  have hg : ∀ i ω, (g i fun β => (Z ∘ e) β i ω) = f i fun β => Z β i ω := fun i ω =>
    hf i fun β hβ => dite_eq_right hβ
  have h₁ := hasSize_nearlyIndependent_add_small (h.hasSize α) (V := Z ∘ e) (fun β i => h.1 _ i) (h.nInd α e fun β => β.2) g
    (by simpa only [hg] using hb)
  simp only [hg] at h₁
  have h₂ := ((h.comp e).option h₁.1 h₁.2).comp (Equiv.optionSubtypeNe α).symm.toEmbedding
  have h₃ : R.Config (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) z := by
    convert h₂ using 1 <;> funext β <;> by_cases hβ : β = α
    · simp [hβ]
    · simp [hβ, e]
    · simp [hβ]
    · simp [hβ, e]
  exact ⟨h₃, h.sameLaw h₃⟩
theorem hasSize_quot_rem {Z₁ Z₀ : IntVariableSeq} {z} {V : τ → IntVariableSeq} (l₁ : ∀ i, Loc (Z₁ i)) (l₀ : ∀ i, Loc (Z₀ i)) (l : ∀ β i, Loc (V β i))
    (hz : R.IsSize z) (u : ℕ → ℕ) (hu : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧ R.J i * u i ≤ Real.exp (z i))
    (h : R.IsNegligible₂ fun i => tv (UniformNameMeasure.map fun ω => ((Z₁ i ω, Z₀ i ω), fun β => V β i ω))
      (((boxLaw (z i - Real.log (u i))).prod (ProbabilityTheory.uniformOn (Set.Ico (0 : ℤ) (u i)))).prod
        (UniformNameMeasure.map fun ω β => V β i ω))) :
    R.HasSize (cst u • Z₁ + Z₀) z ∧ R.NearlyIndependent (cst u • Z₁ + Z₀) V := by
  refine Joint.hasSize_nInd ?_ (fun i => ((l₁ i).pair (l₀ i)).comp fun c => u i * c.1 + c.2) l hz
  refine isBigO_of_nonneg_of_le (IsBigO.add h (negligible_div_exp (hu.mono fun _ h => h.2))) (fun _ => totalVariation_nonneg _ _) ?_
  filter_upwards [hu] with i hu
  have := divLaw_prob (z i) hu.1
  exact (totalVariation_joint_map_fst_le ((l₁ i).pair (l₀ i)) (JetTheory.Loc.pi fun β => l β i) _ _ fun c => (u i : ℤ) * c.1 + c.2).trans
    (add_le_add le_rfl (totalVariation_divLaw_boxLaw_le _ hu.1))
theorem Config.un {Z : σ → IntVariableSeq} {z} (h : R.Config Z z) : R.JointlyUniformResidues Z fun α => R.sz (z α) := by
  intro Q h1 hE hQ
  have hα : ∀ α, R.IsNegligible₂ fun i => tv ((boxLaw (z α i)).map fun x => x % (Q α i : ℤ)) (resLaw (Q α i)) := fun α => by
    rcases hQ α with hQ | hQ
    · simp only [hQ, Pi.one_apply, Nat.cast_one, map_emod_one, totalVariation_self]
      exact isBigO_zero _ _
    · exact isBigO_of_nonneg_of_le (negligible_div_exp (mul_le_exp_of_sz_lt (h.2.1 α) (h1 α) (hE α) hQ)) (fun _ => totalVariation_nonneg _ _)
        (Eventually.of_forall fun i => totalVariation_boxLaw_emod_le _ (h1 α i))
  refine isBigO_of_nonneg_of_le (IsBigO.add h.2.2 (IsBigO.sum (s := Finset.univ) fun α _ => hα α)) (fun _ => totalVariation_nonneg _ _)
    (Eventually.of_forall fun i => ?_)
  exact (totalVariation_residues_le_add (fun α => h.1 α i) _ (fun α => by exact_mod_cast h1 α i) _).trans
    (add_le_add le_rfl ((totalVariation_pi_emod_le_sum _ _ fun α => h1 α i).trans_eq (by rw [Finset.sum_apply])))
theorem JointlyUniformResidues.comp {Z : σ → IntVariableSeq} {t} (h : R.JointlyUniformResidues Z t) (l : ∀ α i, Loc (Z α i)) (e : τ ↪ σ) : R.JointlyUniformResidues (Z ∘ e) (t ∘ e) := by
  intro Q h1 hE hQ
  let Q' : σ → ℕ → ℕ := Function.extend e Q 1
  have hin : ∀ β, Q' (e β) = Q β := fun β => e.injective.extend_apply _ _ β
  have hcase : ∀ α, (∃ β, α = e β) ∨ Q' α = 1 := fun α => by
    by_cases hα : ∃ β, e β = α
    · exact Or.inl (hα.imp fun _ => Eq.symm)
    · exact Or.inr (Function.extend_apply' _ _ _ hα)
  have h1' : ∀ α i, 1 ≤ Q' α i := fun α i => by
    rcases hcase α with ⟨β, rfl⟩ | hα
    · rw [hin]
      exact h1 β i
    · simp [hα]
  have h' := h Q' h1' (fun α => ?_) fun α => ?_
  · refine isBigO_of_nonneg_of_le h' (fun _ => totalVariation_nonneg _ _) (Eventually.of_forall fun i => ?_)
    have := fun α => resLaw_prob (u := Q' α i) (by exact_mod_cast h1' α i)
    have hle := totalVariation_comp_le ((JetTheory.Loc.pi fun α => l α i).comp fun x α => x α % (Q' α i : ℤ)) (fun x β => x (e β))
      (Measure.pi fun α => resLaw (Q' α i))
    rw [pi_map_comp] at hle
    simpa only [Function.comp_def, hin] using hle
  · rcases hcase α with ⟨β, rfl⟩ | hα
    · rw [hin]
      exact hE β
    · rw [hα]
      exact exp_const 1
  · rcases hcase α with ⟨β, rfl⟩ | hα
    · rw [hin]
      exact hQ β
    · exact Or.inl hα
theorem exists_congr_copy {X Y X₂ Y₂ : IntVariableSeq} {x y} (h : R.Config ![X, Y] ![x, y]) (h₂ : R.Config ![X₂, Y₂] ![x, y])
    (Q : ℕ → ℕ) (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (x i)) (hX : R.Congr Q X X₂) :
    ∃ X₃, R.Config ![X₃, Y] ![x, y] ∧ R.Config ![X₃, Y₂] ![x, y] ∧ R.Congr Q X X₃ ∧ R.Congr Q X₃ X₂ := by
  have lX : ∀ i, Loc (X i) := h.1 0
  have lY : ∀ i, Loc (Y i) := h.1 1
  have lX₂ : ∀ i, Loc (X₂ i) := h₂.1 0
  have lY₂ : ∀ i, Loc (Y₂ i) := h₂.1 1
  have hx : R.IsSize x := h.2.1 0
  have l : ∀ α i, Loc (![X, Y, X₂, Y₂] α i) := fun α => by fin_cases α <;> assumption
  obtain ⟨W, hW, hi⟩ := fresh l hx
  have lW := (hasSize_iff.1 hW).1
  have key : ∀ {A B : IntVariableSeq}, R.Config ![A, B] ![x, y] →
      (∀ i, ProbabilityTheory.IndepFun (W i) (fun ω => (A i ω, fun _ : Unit => B i ω)) UniformNameMeasure) →
      R.Config ![fun i ω => Q i * (W i ω / Q i) + A i ω % Q i, B] ![x, y] := fun {A B} hAB hind => by
    have hj : Joint R A x fun _ : Unit => B := joint_of (hAB.hasSize 0) (hAB.nInd 0 (fun _ => 1) (by simp))
    have hn := negligible_div_exp (hQ.mono fun _ h => h.2)
    have h₃ := hasSize_quot_rem (Z₁ := fun i ω => W i ω / Q i) (Z₀ := fun i ω => A i ω % Q i) (V := fun _ : Unit => B)
      (fun i => (lW i).comp (· / (Q i : ℤ))) (fun i => (hAB.1 0 i).comp (· % (Q i : ℤ))) (fun _ => hAB.1 1) hx Q hQ
      (isBigO_of_nonneg_of_le (((hasSize_iff.1 hW).2.2.add hn).add (IsBigO.add hj hn)) (fun _ => totalVariation_nonneg _ _)
        (hQ.mono fun i hQ => totalVariation_joint_quot_rem_le (lW i) (hAB.1 0 i) ((hAB.1 1 i).comp fun b _ => b) (x i) hQ.1 (hind i)))
    exact config_pair h₃.1 (hAB.hasSize 1) h₃.2
  have c₁ := key h fun i => (hi i).comp (φ := id) (ψ := fun v : Fin 4 → ℤ => (v 0, fun _ : Unit => v 1))
    measurable_id Measurable.of_discrete
  have c₂ := key h₂ fun i => (hi i).comp (φ := id) (ψ := fun v : Fin 4 → ℤ => (v 2, fun _ : Unit => v 3))
    measurable_id Measurable.of_discrete
  have hmod : ∀ i ω, X i ω ≡ Q i * (W i ω / Q i) + X i ω % Q i [ZMOD Q i] := fun i ω => by simp [Int.ModEq]
  have l₃ : ∀ α i, Loc (![fun i ω => Q i * (W i ω / Q i) + X i ω % Q i, Y₂] α i) := fun α => by
    fin_cases α
    exacts [c₁.1 0, lY₂]
  refine ⟨_, c₁, c₂.of_sameLaw l₃ (sameLaw_of_forall_aeq c₂.1 l₃ fun α => ?_), ?_, ?_⟩
  · fin_cases α
    · refine isBigO_of_nonneg_of_le hX (fun _ => measureReal_nonneg)
        (Eventually.of_forall fun i => measureReal_mono fun ω hω hc => hω ?_)
      exact congrArg (Q i * (W i ω / Q i) + ·) hc.symm
    · exact AlmostEqual.refl _
  · simp only [Congr, hmod, not_true, Set.ofPred_false, measureReal_empty]
    exact isBigO_zero _ _
  · exact isBigO_of_nonneg_of_le hX (fun _ => measureReal_nonneg)
      (Eventually.of_forall fun i => measureReal_mono fun ω hω hc => hω ((hmod i ω).symm.trans hc))

section Hats
variable [DecidableEq σ] [DecidableEq τ]
theorem exists_hat {Z : σ → IntVariableSeq} (l : ∀ α i, Loc (Z α i)) (h : R.IndepRes Z) : ∃ E, R.Hat Z E := by
  choose E hE hE' using fun p : ℕ × Nat.Primes =>
    exists_hat_index (q := (p.2 : ℕ) ^ R.n) (Z := fun α => Z α p.1) fun α => l α p.1
  exact ⟨E, Eventually.of_forall hE,
    isBigO_of_nonneg_of_le (indepRes_iff.1 h) (fun _ => residue_prob_nonneg _) (Eventually.of_forall hE')⟩
theorem Hat.indepRes {Z : σ → IntVariableSeq} {E} (h : R.Hat Z E) (l : ∀ α i, Loc (Z α i)) : R.IndepRes Z :=
  indepRes_iff.2 (isBigO_of_nonneg_of_le h.2 (fun _ => totalVariation_nonneg _ _) (h.1.mono fun p hp => totalVariation_residues_le_prob_ne (fun α => l α p.1) hp))
theorem Hat.comp {Z : σ → IntVariableSeq} {E} (h : R.Hat Z E) (e : τ ↪ σ) : R.Hat (Z ∘ e) fun p => E p ∘ e :=
  hat_map h (fun _ => AddMonoidHom.pi fun β => Pi.evalAddMonoidHom _ (e β))
    (Eventually.of_forall fun _ => e.injective.surjective_comp_right) fun _ _ => rfl
theorem Hat.smul {Z : σ → IntVariableSeq} {E} (h : R.Hat Z E) (l : ∀ α i, Loc (Z α i)) (g : GroupSeq) :
    R.Hat (fun α => g • Z α) fun p α => variableMap₂ (g p.1) (E p α) := by
  refine ⟨h.1.mono fun p hp => hp.variableMap₃ (g p.1), isBigO_of_nonneg_of_le h.2 (fun _ => residue_prob_nonneg _) (h.1.mono fun p hp => ?_)⟩
  exact (JetTheory.prob_renameVar (g p.1) ((hp.1.pair (JetTheory.Loc.pi fun α => l α p.1)).comp
    fun c => ∃ α, c.1 α ≠ (c.2 α : ZMod _))).le
theorem Hat.aeq {Z Z' : σ → IntVariableSeq} {E} (h : R.Hat Z E) (e : ∀ α, R.AlmostEqual (Z α) (Z' α)) : R.Hat Z' E := by
  refine ⟨h.1, isBigO_of_nonneg_of_le (h.2.add (IsBigO.sum (s := Finset.univ) fun α _ => IsBigO.comp_tendsto (e α) R.tendsto_fst_mostPrimes))
    (fun _ => residue_prob_nonneg _) (Eventually.of_forall fun p => ?_)⟩
  have hsub : {ω | ∃ α, E p α ω ≠ (Z' α p.1 ω : ZMod _)} ⊆
      {ω | ∃ α, E p α ω ≠ (Z α p.1 ω : ZMod _)} ∪ ⋃ α, {ω | Z α p.1 ω ≠ Z' α p.1 ω} := by
    rintro ω ⟨α, hα⟩
    by_cases hZ : Z α p.1 ω = Z' α p.1 ω
    · exact Or.inl ⟨α, by rwa [hZ]⟩
    · exact Or.inr (Set.mem_iUnion.2 ⟨α, hZ⟩)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl ?_))
  exact (measureReal_iUnion_fintype_le _).trans_eq (by rw [Finset.sum_apply]; rfl)
theorem Hat.shear {Z : σ → IntVariableSeq} {E} (h : R.Hat Z E) {α γ : σ} (hne : α ≠ γ) {β χ : IntegerSeq} (hβ : R.Exp β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) : R.Hat (Function.update Z α (β • Z α + χ • Z γ)) fun p =>
      Function.update (E p) α fun ω => (β p.1 : ZMod _) * E p α ω + (χ p.1 : ZMod _) * E p γ ω := by
  have := hat_map h (Z' := Function.update Z α (β • Z α + χ • Z γ))
    (fun p => shearHom α γ (β p.1 : ZMod _) (χ p.1 : ZMod _))
    ((mostPrimes_isUnit hβ h0).mono fun p hp => shearHom_surjective hne hp _) fun p ω => by
      funext δ
      by_cases hδ : δ = α <;> simp [shearHom, hδ]
  convert this using 1
  funext p δ ω
  by_cases hδ : δ = α
  · subst hδ
    simp [shearHom]
  · simp [shearHom, hδ]
end Hats

theorem Config.indepRes' {Z : σ → IntVariableSeq} {z : σ → ℕ → ℝ} (h : R.Config Z z) : R.IndepRes Z := by
  have hn := (h.2.2.add (negligible_const_div (Fintype.card σ * 2))).comp_tendsto R.tendsto_fst_mostPrimes
  refine indepRes_iff.2 (isBigO_of_nonneg_of_le hn (fun _ => totalVariation_nonneg _ _) ?_)
  filter_upwards [mostPrimes_mul_pow_le_exp, R.tendsto_fst_mostPrimes.eventually (eventually_all.2 fun α => (h.2.1 α).1),
    R.tendsto_fst_mostPrimes.eventually eventually_J_pos] with p hp hz hJ
  have h1 : 1 ≤ (p.2 : ℕ) ^ R.n := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  refine (totalVariation_residues_le_add (fun α => h.1 α p.1) _ (fun _ => by exact_mod_cast h1) _).trans
    (add_le_add le_rfl ((totalVariation_pi_emod_le_sum _ _ fun _ => h1).trans ?_))
  rw [mul_div_assoc, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun α _ => (totalVariation_boxLaw_emod_le _ h1).trans ?_
  rw [div_le_div_iff₀ (Real.exp_pos _) hJ]
  linarith [Real.exp_le_exp.2 (hz α)]
theorem IndepRes.comp {Z : σ → IntVariableSeq} (h : R.IndepRes Z) (l : ∀ α i, Loc (Z α i)) (e : τ ↪ σ) :
    R.IndepRes (Z ∘ e) := by
  classical
  obtain ⟨E, hE⟩ := exists_hat l h
  exact (hE.comp e).indepRes fun β => l (e β)
theorem IndepRes.of_sameLaw {Z Z' : σ → IntVariableSeq} (h : R.IndepRes Z) (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i))
    (hl : R.SameLaw Z Z') : R.IndepRes Z' := by
  refine indepRes_iff.2 (isBigO_of_nonneg_of_le ((IsBigO.comp_tendsto hl.symm R.tendsto_fst_mostPrimes).add (indepRes_iff.1 h))
    (fun _ => totalVariation_nonneg _ _) (Eventually.of_forall fun p => ?_))
  have h1 : 1 ≤ (p.2 : ℕ) ^ R.n := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have := totalVariation_residues_le_add (fun α => l' α p.1) (fun _ => (((p.2 : ℕ) ^ R.n : ℕ) : ℤ)) (fun _ => by exact_mod_cast h1)
    (UniformNameMeasure.map fun ω α => Z α p.1 ω)
  rwa [map_comp (JetTheory.Loc.pi fun α => l α p.1)] at this
theorem IndepRes.shear [DecidableEq σ] {Z : σ → IntVariableSeq} (h : R.IndepRes Z) (l : ∀ α i, Loc (Z α i)) {α γ : σ}
    (hne : α ≠ γ) {β χ : IntegerSeq} (hβ : R.Exp β) (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) :
    R.IndepRes (Function.update Z α (β • Z α + χ • Z γ)) := by
  obtain ⟨E, hE⟩ := exists_hat l h
  refine (hE.shear hne hβ h0).indepRes fun δ i => ?_
  by_cases hδ : δ = α
  · rw [hδ, Function.update_self]
    exact ((l α i).pair (l γ i)).comp fun c => β i * c.1 + χ i * c.2
  · rw [Function.update_of_ne hδ]
    exact l δ i
end Regime

end AbcFoundations.Heights
