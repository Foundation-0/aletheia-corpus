module

public import AbcConjecture.Foundations.Heights.Variables.Shear

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights.FreshCopies
open Regime ShearDivision

variable {R : Regime} {σ : Type} [Fintype σ] [DecidableEq σ]

def graft (Q : ℕ → ℕ) (T X : IntVariableSeq) : IntVariableSeq := fun i ω => Q i * (T i ω / Q i) + X i ω % Q i

theorem loc_graft (Q : ℕ → ℕ) {T X : IntVariableSeq} (lT : ∀ i, Loc (T i)) (lX : ∀ i, Loc (X i)) (i : ℕ) :
    Loc (graft Q T X i) :=
  ((lT i).pair (lX i)).comp fun c => (Q i : ℤ) * (c.1 / Q i) + c.2 % Q i

theorem modEq_graft (Q : ℕ → ℕ) (T X : IntVariableSeq) (i ω) : X i ω ≡ graft Q T X i ω [ZMOD Q i] := by
  simp [graft, Int.ModEq]

theorem congr_graft {Q : ℕ → ℕ} {X X₂ : IntVariableSeq} (h : R.Congr Q X₂ X) (T : IntVariableSeq) : R.Congr Q X₂ (graft Q T X) :=
  IsNegligible₂.mono h (fun _ => measureReal_nonneg) fun i =>
    measureReal_mono fun ω hω hc => hω (hc.trans (modEq_graft Q T X i ω))

theorem aeq_graft_of_congr {Q : ℕ → ℕ} {X X₂ : IntVariableSeq} (h : R.Congr Q X₂ X) (T : IntVariableSeq) :
    R.AlmostEqual (graft Q T X₂) (graft Q T X) :=
  IsNegligible₂.mono h (fun _ => measureReal_nonneg) fun i =>
    measureReal_mono fun ω hω hc => hω (congrArg (Q i * (T i ω / Q i) + ·) hc)

theorem congr_refl (Q : ℕ → ℕ) (X : IntVariableSeq) : R.Congr Q X X := by
  simpa [Congr] using negligible_zero₂

theorem congr_symm {Q : ℕ → ℕ} {X X₂ : IntVariableSeq} (h : R.Congr Q X X₂) : R.Congr Q X₂ X :=
  IsNegligible₂.mono h (fun _ => measureReal_nonneg) fun _ => measureReal_mono fun _ hω hc => hω hc.symm

theorem congr_trans {Q : ℕ → ℕ} {X Y Z : IntVariableSeq} (h : R.Congr Q X Y) (h' : R.Congr Q Y Z) : R.Congr Q X Z := by
  refine (IsNegligible₂.add h h').mono (fun _ => measureReal_nonneg) fun i => ?_
  refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
  exact hω (hc.1.trans hc.2)

theorem indepFun_of_comp {ι γ : Type} [Fintype ι] [MeasurableSpace γ] {f : NameSampleSpace → ℤ} {g : NameSampleSpace → ι → ℤ} {g' : NameSampleSpace → γ}
    (h : IndepFun f g UniformNameMeasure) (F : (ι → ℤ) → γ) (e : ∀ ω, g' ω = F (g ω)) : IndepFun f g' UniformNameMeasure := by
  rw [show g' = F ∘ g from funext e]
  exact h.comp measurable_id Measurable.of_discrete

theorem graft_size {τ : Type} [Fintype τ] {X T : IntVariableSeq} {x} {V : τ → IntVariableSeq} (hX : R.HasSize X x) (hT : R.HasSize T x)
    (l : ∀ β i, Loc (V β i)) (hXV : R.NearlyIndependent X V) (hi : ∀ i, IndepFun (T i) (fun ω => (X i ω, fun β => V β i ω)) UniformNameMeasure)
    {Q : ℕ → ℕ} (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (x i)) :
    R.HasSize (graft Q T X) x ∧ R.NearlyIndependent (graft Q T X) V := by
  have lT : ∀ i, Loc (T i) := hT.1 ()
  have lX : ∀ i, Loc (X i) := hX.1 ()
  have hj : Joint R X x V := joint_of hX hXV
  have hn := negligible_div_exp (hQ.mono fun _ h => h.2)
  exact hasSize_quot_rem (Z₁ := fun i ω => T i ω / Q i) (Z₀ := fun i ω => X i ω % Q i) (V := V)
    (fun i => (lT i).comp (· / (Q i : ℤ))) (fun i => (lX i).comp (· % (Q i : ℤ))) l (hX.2.1 ()) Q hQ
    (IsNegligible₂.mono' ((hT.negligible_law_boxLaw.add hn).add (IsNegligible₂.add hj hn)) (Eventually.of_forall fun _ => totalVariation_nonneg _ _)
      (hQ.mono fun i hQ => totalVariation_joint_quot_rem_le (lT i) (lX i) (JetTheory.Loc.pi fun β => l β i) (x i) hQ.1 (hi i)))

theorem config_update {A : σ → IntVariableSeq} {z} (h : R.Config A z) (α : σ) {X : IntVariableSeq} (hX : R.HasSize X (z α))
    (hi : R.NearlyIndependent X fun β : {β // β ≠ α} => A β) : R.Config (Function.update A α X) z := by
  have h₂ := ((h.comp (Function.Embedding.subtype (· ≠ α))).option hX hi).comp
    (Equiv.optionSubtypeNe α).symm.toEmbedding
  convert h₂ using 1 <;> funext β <;> by_cases hβ : β = α <;> simp [hβ]

theorem config_graft {A : σ → IntVariableSeq} {z} (h : R.Config A z) (α : σ) {T : IntVariableSeq} (hT : R.HasSize T (z α))
    (hi : ∀ i, IndepFun (T i) (fun ω β => A β i ω) UniformNameMeasure) {Q : ℕ → ℕ}
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (z α i)) :
    R.Config (Function.update A α (graft Q T (A α))) z := by
  have h₃ := graft_size (V := fun β : {β // β ≠ α} => A β) (h.hasSize α) hT (fun β => h.1 β)
    (h.nInd α Subtype.val fun β => β.2)
    (fun i => indepFun_of_comp (hi i) (fun v => (v α, fun β : {β // β ≠ α} => v β)) fun _ => rfl) hQ
  exact config_update h α h₃.1 h₃.2

theorem config_update_of_aeq {A : σ → IntVariableSeq} {z} {α : σ} {X X' : IntVariableSeq} (h : R.Config (Function.update A α X) z)
    (l : ∀ i, Loc (X' i)) (e : R.AlmostEqual X X') : R.Config (Function.update A α X') z := by
  have l' : ∀ β i, Loc (Function.update A α X' β i) := fun β => by
    by_cases hβ : β = α
    · rwa [hβ, Function.update_self]
    · simpa only [Function.update_of_ne hβ] using h.1 β
  refine h.of_sameLaw l' (sameLaw_of_forall_aeq h.1 l' fun β => ?_)
  by_cases hβ : β = α
  · rwa [hβ, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hβ, Function.update_of_ne hβ]
    exact AlmostEqual.refl _

omit [Fintype σ] in
theorem piecewise_update_of_notMem {s : Finset σ} {α : σ} (hα : α ∉ s) (C A : σ → IntVariableSeq) (X : IntVariableSeq) :
    s.piecewise (Function.update C α X) A = s.piecewise C A :=
  s.piecewise_congr (fun _ hβ => Function.update_of_ne (ne_of_mem_of_not_mem hβ hα) _ _) fun _ _ => rfl

theorem hybrid_insert {A C : σ → IntVariableSeq} {z} {t : Finset σ} {α : σ}
    (h : ∀ s ⊆ t, R.Config (s.piecewise C A) z) {T : IntVariableSeq} (hT : R.HasSize T (z α))
    (hi : ∀ i, IndepFun (T i) (fun ω β => Sum.elim C A β i ω) UniformNameMeasure) {Q : ℕ → ℕ}
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (z α i)) {X : IntVariableSeq} (lX : ∀ i, Loc (X i))
    (hX : R.Congr Q (A α) X) :
    ∀ s ⊆ insert α t, R.Config (s.piecewise (Function.update C α (graft Q T X)) A) z := by
  intro s hs
  have hs' : s.erase α ⊆ t := Finset.subset_insert_iff.1 hs
  by_cases hαs : α ∈ s
  · have out : α ∉ s.erase α := s.notMem_erase α
    have ind : ∀ i, IndepFun (T i) (fun ω β => (s.erase α).piecewise C A β i ω) UniformNameMeasure := fun i => by
      refine indepFun_of_comp (hi i) (fun v => (s.erase α).piecewise (v ∘ .inl) (v ∘ .inr)) fun ω => funext fun β => ?_
      by_cases hβ : β ∈ s.erase α
      · simp only [Finset.piecewise_eq_of_mem _ _ _ hβ, Function.comp_apply, Sum.elim_inl]
      · simp only [Finset.piecewise_eq_of_notMem _ _ _ hβ, Function.comp_apply, Sum.elim_inr]
    have one := config_graft (h _ hs') α hT ind hQ
    rw [Finset.piecewise_eq_of_notMem _ _ _ out] at one
    rw [← Finset.insert_erase hαs, Finset.piecewise_insert, Function.update_self, piecewise_update_of_notMem out]
    exact config_update_of_aeq one (loc_graft Q (hT.1 ()) lX) (aeq_graft_of_congr hX T)
  · rw [piecewise_update_of_notMem hαs]
    exact h s (Finset.erase_eq_of_notMem hαs ▸ hs')

theorem exists_hybrid_on {Z Z₂ : σ → IntVariableSeq} {z} (h : R.Config Z z) (h₂ : R.Config Z₂ z) (Q : σ → ℕ → ℕ)
    (hQ : ∀ α, ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q α i ∧ R.J i * Q α i ≤ Real.exp (z α i))
    (hc : ∀ α, R.Congr (Q α) (Z α) (Z₂ α)) (t : Finset σ) :
    ∃ C : σ → IntVariableSeq, (∀ α i, Loc (C α i)) ∧ (∀ α, R.Congr (Q α) (Z α) (C α)) ∧
      (∀ s ⊆ t, R.Config (s.piecewise C Z) z) ∧ ∀ s ⊆ t, R.Config (s.piecewise C Z₂) z := by
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨Z, h.1, fun α => congr_refl _ _, fun s hs => ?_, fun s hs => ?_⟩ <;>
      rwa [Finset.subset_empty.1 hs, Finset.piecewise_empty]
  | insert α t hα ih =>
    obtain ⟨C, lC, cC, hZ, hZ₂⟩ := ih
    have l : ∀ β i, Loc (Sum.elim C (Sum.elim Z Z₂) β i) := by
      rintro (β | β | β)
      exacts [lC β, h.1 β, h₂.1 β]
    obtain ⟨T, hT, hi⟩ := fresh l (h.2.1 α)
    have ind : ∀ (e : σ → σ ⊕ σ) (i : ℕ), IndepFun (T i) (fun ω β => Sum.elim C (Sum.elim Z Z₂ ∘ e) β i ω) UniformNameMeasure :=
      fun e i => indepFun_of_comp (hi i) (fun v β => v (β.map id e)) fun ω => funext fun β => by cases β <;> rfl
    refine ⟨Function.update C α (graft (Q α) T (Z α)), fun β => ?_, fun β => ?_,
      hybrid_insert hZ hT (ind .inl) (hQ α) (h.1 α) (congr_refl _ _),
      hybrid_insert hZ₂ hT (ind .inr) (hQ α) (h.1 α) (congr_symm (hc α))⟩ <;> by_cases hβ : β = α
    · rw [hβ, Function.update_self]
      exact loc_graft _ (hT.1 ()) (h.1 α)
    · rw [Function.update_of_ne hβ]
      exact lC β
    · rw [hβ, Function.update_self]
      exact congr_graft (congr_refl _ _) T
    · rw [Function.update_of_ne hβ]
      exact cC β

end AbcFoundations.Heights.FreshCopies
