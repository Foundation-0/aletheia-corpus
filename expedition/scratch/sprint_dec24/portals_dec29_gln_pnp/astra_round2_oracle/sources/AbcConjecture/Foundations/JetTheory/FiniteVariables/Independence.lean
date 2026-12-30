module

public import AbcConjecture.Foundations.JetTheory.FiniteVariables.Probability

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
variable {Γ Δ Θ : Type}

theorem uniform_coordinateRestriction (I : Finset Name) : Unif (CoordinateRestriction₂ I) := by
  refine ⟨FiniteVariables.local_coordinateRestriction I, fun c => ?_⟩
  rw [← FiniteVariables.map_coordinateRestriction_singleton I c, map_measureReal_apply (FiniteVariables.measurable_coordinateRestriction I) MeasurableSet.of_discrete]
  rfl

theorem Unif.variableMap₃ [Fintype Γ] {E : NameSampleSpace → Γ} (h : Unif E) (g : Ren) : Unif (variableMap₂ g E) :=
  ⟨h.1.variableMap₅ g, fun c => (prob_renameVar g (h.1.comp (· = c))).trans (h.2 c)⟩

theorem Unif.comp [Fintype Γ] [Fintype Δ] {E : NameSampleSpace → Γ} (h : Unif E) {f : Γ → Δ} (hf : Balanced f) :
    Unif (f ∘ E) := by
  classical
  refine ⟨h.1.comp f, fun c => (FiniteVariables.prob_comp_of_uniform h (f · = c)).trans ?_⟩
  have hΓ : (Fintype.card Γ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨E 0⟩).ne'
  have hΔ : (Fintype.card Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨c⟩).ne'
  rw [FiniteEntropy₂.pr, div_eq_div_iff hΓ hΔ, one_mul, ← hf c, Nat.cast_mul, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem balanced_equiv [Fintype Γ] [Fintype Δ] (e : Γ ≃ Δ) : Balanced e := fun c => by
  have : Unique {a // e a = c} :=
    ⟨⟨⟨e.symm c, e.apply_symm_apply c⟩⟩, fun a => Subtype.ext (e.eq_symm_apply.2 a.2)⟩
  rw [Nat.card_unique, one_mul, Fintype.card_congr e]

theorem balanced_hom [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ] (f : Γ →+ Δ)
    (hf : Function.Surjective f) : Balanced f := fun c => by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.card_univ (α := Γ),
    Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ) fun _ _ => Finset.mem_univ _,
    Finset.sum_congr rfl fun c' _ => AddMonoidHom.card_fiber_eq_of_mem_range f (hf c') (hf c),
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

namespace FiniteVariables
theorem unif_equiv [Fintype Γ] [Fintype Δ] {E : NameSampleSpace → Γ} (h : Unif E) (e : Γ ≃ Δ) : Unif fun ω => e (E ω) :=
  h.comp (balanced_equiv e)

theorem prob_and_of_indep {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} (h : Indep Z Z') (P : Γ → Prop) (Q : Δ → Prop) :
    pr (fun ω => P (Z ω) ∧ Q (Z' ω)) = pr (fun ω => P (Z ω)) * pr fun ω => Q (Z' ω) := by
  classical
  obtain ⟨s, hs⟩ := exists_values h.1
  obtain ⟨t, ht⟩ := exists_values h.2.1
  rw [prob_comp_eq_sum_filter (h.1.pair h.2.1) (fun x => P x.1 ∧ Q x.2) (s := s ×ˢ t) fun ω => Finset.mem_product.2 ⟨hs ω, ht ω⟩,
    prob_comp_eq_sum_filter h.1 P hs, prob_comp_eq_sum_filter h.2.1 Q ht, Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.filter_product]
  refine Finset.sum_congr (by congr) fun x _ => ?_
  rw [← h.2.2]
  exact prob_congr₂ fun ω => Prod.ext_iff

theorem funOf_refl (Z : NameSampleSpace → Γ) : FunOf Z Z := fun _ _ e => e
theorem funOf_fst (Z : NameSampleSpace → Γ) (Z' : NameSampleSpace → Δ) : FunOf Z (pair Z Z') := fun _ _ e => congrArg Prod.fst e
theorem funOf_snd (Z : NameSampleSpace → Γ) (Z' : NameSampleSpace → Δ) : FunOf Z' (pair Z Z') := fun _ _ e => congrArg Prod.snd e

theorem unif_fst [Fintype Γ] [Fintype Δ] {E : NameSampleSpace → Γ} {E' : NameSampleSpace → Δ} (h : Unif (pair E E')) : Unif E := by
  refine ⟨h.1.funOf (funOf_fst E E'), fun c => ?_⟩
  have hΔ : (Fintype.card Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨E' 0⟩).ne'
  rw [← sum_prob_eq_and (h.1.funOf (funOf_snd E E')) (A := fun ω => E ω = c) (h.1.comp (·.1 = c)) (s := Finset.univ)
    fun _ _ => Finset.mem_univ _,
    Finset.sum_congr rfl fun z _ => (prob_congr₂ fun ω => and_comm.trans Prod.ext_iff.symm).trans (h.2 (c, z)),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul, mul_one_div,
    div_mul_cancel_right₀ hΔ, one_div]

theorem unif_snd [Fintype Γ] [Fintype Δ] {E : NameSampleSpace → Γ} {E' : NameSampleSpace → Δ} (h : Unif (pair E E')) : Unif E' :=
  unif_fst (unif_equiv h (Equiv.prodComm Γ Δ))
end FiniteVariables

theorem unif_pair_iff [Fintype Γ] [Fintype Δ] {E : NameSampleSpace → Γ} {E' : NameSampleSpace → Δ} :
    Unif (pair E E') ↔ Unif E ∧ Unif E' ∧ Indep E E' := by
  have card : (1 : ℝ) / Fintype.card (Γ × Δ) = 1 / Fintype.card Γ * (1 / Fintype.card Δ) := by
    rw [Fintype.card_prod, Nat.cast_mul, one_div_mul_one_div]
  constructor
  · intro h
    have h₁ := FiniteVariables.unif_fst h
    have h₂ := FiniteVariables.unif_snd h
    refine ⟨h₁, h₂, h₁.1, h₂.1, fun c z => ?_⟩
    rw [h₁.2, h₂.2, ← card, ← h.2 (c, z)]
    exact FiniteVariables.prob_congr₂ fun ω => (Prod.mk_inj).symm
  · rintro ⟨h₁, h₂, h⟩
    refine ⟨h₁.1.pair h₂.1, fun c => ?_⟩
    rw [card, ← h₁.2 c.1, ← h₂.2 c.2, ← h.2.2]
    exact FiniteVariables.prob_congr₂ fun ω => Prod.ext_iff

theorem unif_pi_iff {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {E : ∀ α, NameSampleSpace → Γ α} : Unif (fun ω α => E α ω) ↔ (∀ α, Unif (E α)) ∧ IndepF E := by
  have card : (1 : ℝ) / Fintype.card (∀ α, Γ α) = ∏ α, (1 : ℝ) / Fintype.card (Γ α) := by simp
  constructor
  · intro h
    have h₁ : ∀ α, Unif (E α) := fun α => FiniteVariables.unif_fst (FiniteVariables.unif_equiv h (Equiv.piSplitAt α Γ))
    refine ⟨h₁, fun α => (h₁ α).1, fun c => ?_⟩
    rw [Finset.prod_congr rfl fun α _ => (h₁ α).2 (c α), ← card, ← h.2 c]
    exact FiniteVariables.prob_congr₂ fun ω => funext_iff.symm
  · rintro ⟨h₁, h⟩
    refine ⟨Loc.pi h.1, fun c => ?_⟩
    rw [card, ← Finset.prod_congr rfl fun α _ => (h₁ α).2 (c α), ← h.2]
    exact FiniteVariables.prob_congr₂ fun ω => funext_iff

theorem Indep.symm {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} (h : Indep Z Z') : Indep Z' Z :=
  ⟨h.2.1, h.1, fun z c => by rw [mul_comm, ← h.2.2]; exact FiniteVariables.prob_congr₂ fun ω => and_comm⟩

theorem Indep.variableMap₄ {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} (h : Indep Z Z') (g : Ren) : Indep (variableMap₂ g Z) (variableMap₂ g Z') := by
  refine ⟨h.1.variableMap₅ g, h.2.1.variableMap₅ g, fun c z => ?_⟩
  have e := prob_renameVar g ((h.1.pair h.2.1).comp fun x => x.1 = c ∧ x.2 = z)
  have e₁ := prob_renameVar g (h.1.comp (· = c))
  have e₂ := prob_renameVar g (h.2.1.comp (· = z))
  exact e.trans ((h.2.2 c z).trans (congrArg₂ (· * ·) e₁ e₂).symm)

theorem Indep.mono {Γ' Δ' : Type} {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} {Y : NameSampleSpace → Γ'} {Y' : NameSampleSpace → Δ'} (h : Indep Z Z')
    (hY : FunOf Y Z) (hY' : FunOf Y' Z') : Indep Y Y' := by
  refine ⟨h.1.funOf hY, h.2.1.funOf hY', fun c z => ?_⟩
  obtain ⟨P, hP⟩ := FiniteVariables.exists_event (Z := Z) (A := fun ω => Y ω = c) fun ω ω' e => congrArg (· = c) (hY ω ω' e)
  obtain ⟨Q, hQ⟩ := FiniteVariables.exists_event (Z := Z') (A := fun ω => Y' ω = z) fun ω ω' e => congrArg (· = z) (hY' ω ω' e)
  rw [hP, hQ, ← FiniteVariables.prob_and_of_indep h]
  exact FiniteVariables.prob_congr₂ fun ω => by rw [congrFun hP ω, congrFun hQ ω]

theorem indep_of_disjoint {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} {I I' : Finset Name} (h : DependsOn Z (I : Set Name))
    (h' : DependsOn Z' (I' : Set Name)) (hd : Disjoint I I') : Indep Z Z' :=
  ⟨⟨I, h⟩, ⟨I', h'⟩, fun c z => FiniteVariables.prob_and_eq_mul_of_disjoint (FiniteVariables.dependsOn_funOf h (FiniteVariables.funOf_comp Z (· = c)))
    (FiniteVariables.dependsOn_funOf h' (FiniteVariables.funOf_comp Z' (· = z))) hd⟩

theorem Indep.assoc {Z₁ : NameSampleSpace → Γ} {Z₂ : NameSampleSpace → Δ} {Z₃ : NameSampleSpace → Θ} (h : Indep Z₁ (pair Z₂ Z₃)) (h' : Indep Z₂ Z₃) :
    Indep (pair Z₁ Z₂) Z₃ ∧ Indep Z₂ (pair Z₁ Z₃) := by
  have all : ∀ a b c, pr (fun ω => Z₁ ω = a ∧ pair Z₂ Z₃ ω = (b, c)) =
      pr (fun ω => Z₁ ω = a) * (pr (fun ω => Z₂ ω = b) * pr fun ω => Z₃ ω = c) := fun a b c => by
    rw [h.2.2, ← h'.2.2]
    exact congrArg _ (FiniteVariables.prob_congr₂ fun ω => Prod.ext_iff)
  have h₂ := h.mono (FiniteVariables.funOf_refl Z₁) (FiniteVariables.funOf_fst Z₂ Z₃)
  have h₃ := h.mono (FiniteVariables.funOf_refl Z₁) (FiniteVariables.funOf_snd Z₂ Z₃)
  refine ⟨⟨h.1.pair h'.1, h'.2.1, fun ⟨a, b⟩ c => ?_⟩, h'.1, h.1.pair h'.2.1, fun b ⟨a, c⟩ => ?_⟩
  · simp only [Prod.mk.injEq] at all ⊢
    rw [h₂.2.2, mul_assoc, ← all]
    exact FiniteVariables.prob_congr₂ fun ω => and_assoc
  · simp only [Prod.mk.injEq] at all ⊢
    rw [h₃.2.2, mul_left_comm, ← all]
    exact FiniteVariables.prob_congr₂ fun ω => and_left_comm

theorem Indep.shear [Fintype Γ] {E : NameSampleSpace → Γ} {Z : NameSampleSpace → Δ} (hE : Unif E) (h : Indep E Z) (e : Δ → Γ ≃ Γ) :
    Unif (fun ω => e (Z ω) (E ω)) ∧ Indep (fun ω => e (Z ω) (E ω)) Z := by
  have loc : Loc fun ω => e (Z ω) (E ω) := (h.1.pair h.2.1).comp fun x => e x.2 x.1
  have joint : ∀ c z, pr (fun ω => e (Z ω) (E ω) = c ∧ Z ω = z) = 1 / Fintype.card Γ * pr fun ω => Z ω = z := by
    intro c z
    rw [← hE.2 ((e z).symm c), ← h.2.2]
    exact FiniteVariables.prob_congr₂ fun ω => and_congr_left fun hz => by rw [hz, Equiv.eq_symm_apply]
  have unif : Unif fun ω => e (Z ω) (E ω) := by
    refine ⟨loc, fun c => ?_⟩
    obtain ⟨s, hs⟩ := FiniteVariables.exists_values h.2.1
    rw [← FiniteVariables.sum_prob_eq_and h.2.1 (A := fun ω => e (Z ω) (E ω) = c) (loc.comp (· = c)) fun ω _ => hs ω,
      Finset.sum_congr rfl fun z _ => (FiniteVariables.prob_congr₂ fun ω => and_comm).trans (joint c z),
      ← Finset.mul_sum, FiniteVariables.sum_prob_eq_one h.2.1 hs, mul_one]
  exact ⟨unif, loc, h.2.1, fun c z => by rw [joint, unif.2]⟩

namespace FiniteVariables
theorem indepF_of_disjoint {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, NameSampleSpace → Γ α} {I : σ → Finset Name}
    (h : ∀ α, DependsOn (Z α) (I α : Set Name)) (hd : Pairwise fun α β => Disjoint (I α) (I β)) : IndepF Z := by
  classical
  refine ⟨fun α => ⟨I α, h α⟩, fun c => ?_⟩
  have key : ∀ s : Finset σ, pr (fun ω => ∀ α ∈ s, Z α ω = c α) = ∏ α ∈ s, pr fun ω => Z α ω = c α := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using prob_eq_one_of_forall fun _ => trivial
    | insert α s hα ih =>
      have dep : DependsOn (fun ω => ∀ β ∈ s, Z β ω = c β) ((s.biUnion I : Finset Name) : Set Name) :=
        fun ω ω' e => propext (forall₂_congr fun β hβ => by
          rw [h β fun n hn => e n (Finset.mem_biUnion.2 ⟨β, hβ, hn⟩)])
      rw [Finset.prod_insert hα, ← ih, ← prob_and_eq_mul_of_disjoint (dependsOn_funOf (h α) (funOf_comp _ (· = c α))) dep
        ((Finset.disjoint_biUnion_right ..).2 fun β hβ => hd fun e => hα (e ▸ hβ))]
      exact prob_congr₂ fun ω => Finset.forall_mem_insert ..
  simpa using key Finset.univ

theorem sameLaw_varMove {Z : NameSampleSpace → Γ} (h : Loc Z) (g : Ren) : SameLaw (variableMap₂ g Z) Z := fun c => prob_renameVar g (h.comp (· = c))

theorem sameLaw_of_unif [Fintype Γ] {E E' : NameSampleSpace → Γ} (h : Unif E) (h' : Unif E') : SameLaw E E' :=
  fun c => (h.2 c).trans (h'.2 c).symm

theorem sameLaw_pair {Z Y : NameSampleSpace → Γ} {Z' Y' : NameSampleSpace → Δ} (h : Indep Z Z') (h' : Indep Y Y') (l : SameLaw Z Y)
    (l' : SameLaw Z' Y') : SameLaw (pair Z Z') (pair Y Y') := fun ⟨c, z⟩ => by
  simp only [Prod.mk.injEq]
  rw [h.2.2, h'.2.2, l, l']
end FiniteVariables

end AbcFoundations.JetTheory
