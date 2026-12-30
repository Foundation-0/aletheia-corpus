module

public import AbcConjecture.Foundations.JetTheory.FiniteVariables.Independence
import AbcConjecture.Foundations.Preliminaries.ProbabilityLemmas.Support

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
variable {Γ Δ Θ : Type}

theorem conj {Z Z' : NameSampleSpace → Γ} {I : Finset Name} (h : DependsOn Z (I : Set Name)) (h' : DependsOn Z' (I : Set Name))
    (hl : SameLaw Z Z') : ∃ g : Ren, Renaming g.1 I ∧ variableMap₂ g Z = Z' := by
  obtain ⟨g, hg, e⟩ := exists_conj I Z Z' (dependsOn_iff_on.1 h) (dependsOn_iff_on.1 h') fun a => by
    have l := hl a
    rw [prob_eq_probOn (FiniteVariables.dependsOn_funOf h (FiniteVariables.funOf_comp Z (· = a))),
      prob_eq_probOn (FiniteVariables.dependsOn_funOf h' (FiniteVariables.funOf_comp Z' (· = a))), nameCountingProb, nameCountingProb, FiniteEntropy₂.pr, FiniteEntropy₂.pr,
      div_left_inj' (Nat.cast_ne_zero.2 Fintype.card_ne_zero), Nat.cast_inj] at l
    unfold fibCard
    convert l
  exact ⟨⟨g, I, hg⟩, hg, funext fun ω => by simpa using (e (g.symm ω)).symm⟩

theorem conj' {Z Z' : NameSampleSpace → Γ} (h : Loc Z) (h' : Loc Z') (hl : SameLaw Z Z') : ∃ g : Ren, variableMap₂ g Z = Z' :=
  let ⟨_, hI, hI'⟩ := FiniteVariables.exists_common₂ h h'
  (conj hI hI' hl).imp fun _ => And.right

namespace FiniteVariables
theorem conj_pair {Z Y : NameSampleSpace → Γ} {Z' Y' : NameSampleSpace → Δ} (h : Loc (pair Z Z')) (h' : Loc (pair Y Y'))
    (hl : SameLaw (pair Z Z') (pair Y Y')) : ∃ g : Ren, variableMap₂ g Z = Y ∧ variableMap₂ g Z' = Y' :=
  (conj' h h' hl).imp fun _ e =>
    ⟨funext fun ω => congrArg Prod.fst (congrFun e ω), funext fun ω => congrArg Prod.snd (congrFun e ω)⟩

open Classical in
theorem exists_perm_near {X : Type} [Fintype X] (f f' : X → Γ) : ∃ (e : Equiv.Perm X) (A : Set Γ),
    FiniteEntropy₂.pr (fun x => f x ≠ f' (e x)) = FiniteEntropy₂.pr (fun x => f x ∈ A) - FiniteEntropy₂.pr fun x => f' x ∈ A := by
  let D : Equiv.Perm X → Finset X := fun e => Finset.univ.filter fun x => f x ≠ f' (e x)
  have mem : ∀ e x, x ∈ D e ↔ f x ≠ f' (e x) := fun e x => by simp [D]
  obtain ⟨e, he⟩ := Finite.exists_min fun e => (D e).card
  have key : ∀ x ∈ D e, ∀ y ∈ D e, f' (e x) ≠ f y := fun x hx y hy eq => by
    refine (he (e * Equiv.swap x y)).not_gt (Finset.card_lt_card ⟨fun z hz => ?_, fun sub => ?_⟩)
    · by_cases hzx : z = x
      · exact hzx ▸ hx
      by_cases hzy : z = y
      · exact hzy ▸ hy
      rwa [mem, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hzx hzy, ← mem] at hz
    · have := sub hy
      rw [mem, Equiv.Perm.mul_apply, Equiv.swap_apply_right] at this
      exact this eq.symm
  refine ⟨e, f '' D e, ?_⟩
  have split : (Finset.univ.filter fun x => f x ∈ f '' D e) =
      D e ∪ Finset.univ.filter fun x => f' (e x) ∈ f '' D e := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter_univ]
    by_cases hx : x ∈ D e
    · exact iff_of_true ⟨x, hx, rfl⟩ (Or.inl hx)
    · rw [or_iff_right hx, not_not.1 ((mem e x).not.1 hx)]
  have disj : Disjoint (D e) (Finset.univ.filter fun x => f' (e x) ∈ f '' D e) :=
    Finset.disjoint_left.2 fun x hx hx' =>
      let ⟨y, hy, eq⟩ := (Finset.mem_filter.1 hx').2
      key x hx y hy eq.symm
  rw [← finiteProb_comp_equiv e fun x => f' x ∈ f '' D e, eq_sub_iff_add_eq]
  unfold FiniteEntropy₂.pr
  rw [← add_div, ← Nat.cast_add]
  congr 2
  convert (Finset.card_union_of_disjoint disj).symm.trans (congrArg Finset.card split.symm)
end FiniteVariables

theorem conj_near {Z Z' : NameSampleSpace → Γ} {I : Finset Name} (h : DependsOn Z (I : Set Name))
    (h' : DependsOn Z' (I : Set Name)) {ε : ℝ}
    (hl : ∀ A : Set Γ, pr (fun ω => Z ω ∈ A) - pr (fun ω => Z' ω ∈ A) ≤ ε) :
    ∃ g : Ren, Renaming g.1 I ∧ pr (fun ω => variableMap₂ g Z ω ≠ Z' ω) ≤ ε := by
  obtain ⟨e, A, he⟩ := FiniteVariables.exists_perm_near (fun x => Z (extend I x)) fun x => Z' (extend I x)
  obtain ⟨g, hg, act⟩ := exists_renaming I e
  let g' : Ren := ⟨g, I, hg⟩
  have dep : DependsOn (fun ω => Z ω ≠ Z' (g ω)) (I : Set Name) := fun ω ω' eq =>
    congrArg₂ (· ≠ ·) (h eq) (h' (Supp.fine_iff.1 (hg.2 _ _ (Supp.fine_iff.2 eq))))
  have move : (fun ω => variableMap₂ g' Z ω ≠ Z' ω) = variableMap₂ g' fun ω => Z ω ≠ Z' (g ω) := funext fun ω => by simp [g']
  refine ⟨g', hg, le_trans (le_of_eq ?_) (hl A)⟩
  rw [move, prob_renameVar g' ⟨I, dep⟩, prob_eq_probOn dep, prob_eq_probOn (FiniteVariables.dependsOn_funOf h (FiniteVariables.funOf_comp Z (· ∈ A))),
    prob_eq_probOn (FiniteVariables.dependsOn_funOf h' (FiniteVariables.funOf_comp Z' (· ∈ A))), nameCountingProb, nameCountingProb, nameCountingProb, ← he]
  refine congrArg FiniteEntropy₂.pr (funext fun x => ?_)
  have : CoordinateRestriction₂ I (g (extend I x)) = e x := (funext (act _)).trans (congrArg e (FiniteVariables.restrictNames_extend I x))
  rw [← FiniteVariables.apply_extend_coordinateRestriction h' (g _), this]

theorem exists_shear [Fintype Γ] {E : NameSampleSpace → Γ} {Z : NameSampleSpace → Δ} (hE : Unif E) (h : Indep E Z) (e : Δ → Γ ≃ Γ) :
    ∃ g : Ren, variableMap₂ g E = (fun ω => e (Z ω) (E ω)) ∧ variableMap₂ g Z = Z :=
  let ⟨hu, hi⟩ := h.shear hE e
  FiniteVariables.conj_pair (h.1.pair h.2.1) (hi.1.pair hi.2.1) (FiniteVariables.sameLaw_pair h hi (FiniteVariables.sameLaw_of_unif hE hu) fun _ => rfl)

theorem Renaming.varMove_eq_of_disjoint {g : Ren} {I J : Finset Name} (h : Renaming g.1 I) (hd : Disjoint I J) {Z : NameSampleSpace → Γ}
    (hZ : DependsOn Z (J : Set Name)) : variableMap₂ g Z = Z :=
  funext fun ω => hZ fun n hn => Supp.off_iff.1 (h.inv.1 ω) n (Finset.disjoint_right.1 hd hn)

namespace FiniteVariables
theorem sampleSpacePerm_symm_apply (τ : ℕ → Equiv.Perm ℕ) (ω : NameSampleSpace) (n : Name) : (sampleSpacePerm τ).symm ω n = ω (nameMap τ n) := rfl

theorem sampleSpacePerm_symm {τ : ℕ → Equiv.Perm ℕ} (inv : ∀ n, nameMap τ (nameMap τ n) = n) : (sampleSpacePerm τ).symm = sampleSpacePerm τ := by
  have : ∀ k m, (τ k).symm m = τ k m := fun k m =>
    (τ k).symm_apply_eq.2 (congrArg Prod.snd (inv (k, m))).symm
  exact Equiv.ext fun ω => funext fun n =>
    congrArg (fun m : ℕ => (show Fin (n.1 + 2) from ω (n.1, m))) (this n.1 n.2).symm

theorem renaming_sampleSpacePerm {τ : ℕ → Equiv.Perm ℕ} (inv : ∀ n, nameMap τ (nameMap τ n) = n) {S : Finset Name}
    (fix : ∀ n ∉ S, nameMap τ n = n) : Renaming (sampleSpacePerm τ) S := by
  rw [← sampleSpacePerm_symm inv]
  refine ⟨fun ω => Supp.off_iff.2 fun n hn => ?_, fun ω ω' e => Supp.fine_iff.2 fun n hn => ?_⟩
  · exact congrArg (fun m : ℕ => (show Fin (n.1 + 2) from ω (n.1, m))) (congrArg Prod.snd (fix n hn))
  · refine Supp.fine_iff.1 e (nameMap τ n) (by_contra fun hn' => hn' ?_)
    rwa [← fix _ hn', inv]
end FiniteVariables

theorem ExchangesNames.renaming {g : Ren} {I I' : Finset Name} (h : ExchangesNames g I I') : Renaming g.1 (I ∪ I') ∧ g * g = 1 := by
  obtain ⟨τ, hg, inv, -, fix⟩ := h
  refine ⟨hg ▸ FiniteVariables.renaming_sampleSpacePerm inv fun n hn => ?_, Subtype.ext (Equiv.ext fun ω => ?_)⟩
  · rw [Finset.mem_union, not_or] at hn
    exact fix n hn.1 hn.2
  · change g.1 (g.1 ω) = ω
    rw [hg]
    nth_rw 1 [← FiniteVariables.sampleSpacePerm_symm inv]
    exact (sampleSpacePerm τ).symm_apply_apply ω

theorem exists_exchange_disjoint (I J : Finset Name) : ∃ (g : Ren) (I' : Finset Name), Disjoint I' (I ∪ J) ∧ ExchangesNames g I I' := by
  obtain ⟨σ, size, sq, disj, fix⟩ := exists_swap I J
  have inv : ∀ n, σ (σ n) = n := fun n => congrArg (fun p : Equiv.Perm Name => p n) sq
  have pair : ∀ n : Name, ((n.1, (σ n).2) : Name) = σ n := fun n => Prod.ext (size n).symm rfl
  let τ : ℕ → Equiv.Perm ℕ := fun k => Function.Involutive.toPerm (fun m => (σ (k, m)).2) fun m =>
    (congrArg (fun n => (σ n).2) (pair (k, m))).trans (congrArg Prod.snd (inv (k, m)))
  have hτ : nameMap τ = σ := funext pair
  have inv' : ∀ n, nameMap τ (nameMap τ n) = n := hτ ▸ inv
  refine ⟨⟨sampleSpacePerm τ, _, FiniteVariables.renaming_sampleSpacePerm inv' (hτ ▸ fix)⟩, I.image σ, Finset.union_comm J I ▸ disj,
    τ, rfl, inv', by rw [hτ], fun n hn hn' => ?_⟩
  rw [hτ]
  exact fix n fun h => (Finset.mem_union.1 h).elim hn hn'

theorem ExchangesNames.dependsOn {g : Ren} {I I' J : Finset Name} (h : ExchangesNames g I I') (hJ : Disjoint J (I ∪ I')) {Z : NameSampleSpace → Γ}
    (hZ : DependsOn Z ((J ∪ I : Finset Name) : Set Name)) :
    DependsOn (variableMap₂ g Z) ((J ∪ I' : Finset Name) : Set Name) := by
  obtain ⟨τ, hg, -, image, fix⟩ := h
  intro ω ω' e
  refine hZ fun n hn => ?_
  rw [hg, FiniteVariables.sampleSpacePerm_symm_apply, FiniteVariables.sampleSpacePerm_symm_apply]
  refine e (nameMap τ n) (Finset.mem_union.2 ((Finset.mem_union.1 hn).imp (fun hn => ?_) fun hn => ?_))
  · have := Finset.disjoint_left.1 hJ hn
    rw [Finset.mem_union, not_or] at this
    rwa [fix n this.1 this.2]
  · exact image ▸ Finset.mem_image_of_mem _ hn

namespace FiniteVariables
theorem exists_varMove_dependsOn_disjoint {Z : NameSampleSpace → Γ} (h : Loc Z) (J : Finset Name) :
    ∃ (g : Ren) (I' : Finset Name), Disjoint J I' ∧ DependsOn (variableMap₂ g Z) (I' : Set Name) := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨g, I', hd, hg⟩ := exists_exchange_disjoint I J
  refine ⟨g, I', (hd.mono_right Finset.subset_union_right).symm, ?_⟩
  simpa using hg.dependsOn (J := ∅) (Finset.disjoint_empty_left _) (Z := Z) (by simpa using hI)
end FiniteVariables

theorem IndepF.exists_conj_dependsOn_disjoint_family {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, NameSampleSpace → Γ α} (h : IndepF Z) :
    ∃ (g : Ren) (I : σ → Finset Name), Pairwise (fun α β => Disjoint (I α) (I β)) ∧
      ∀ α, DependsOn (variableMap₂ g (Z α)) (I α : Set Name) := by
  obtain ⟨I, hI⟩ := Loc.pi h.1
  let c : σ → ℕ := fun α => Fintype.equivFin σ α
  have inj : Function.Injective c := Fin.val_injective.comp (Fintype.equivFin σ).injective
  choose k fine _ _ using fun α => exists_renaming_copy (c α) I
  have disj : Pairwise fun α β => Disjoint (I.image (Name.emb (c α))) (I.image (Name.emb (c β))) := fun α β ne =>
    Finset.disjoint_left.2 fun n hn hn' => by
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
      obtain ⟨m', -, e⟩ := Finset.mem_image.1 hn'
      exact ne (inj (Name.emb_inj e).1).symm
  have dep : ∀ α, DependsOn (variableMap₂ (k α) (Z α)) (I.image (Name.emb (c α)) : Finset Name) := fun α => by
    rw [dependsOn_iff_on, Var.IsVariableOn, ← fine α, ker_varMove, Var.move_le_move]
    exact dependsOn_iff_on.1 fun _ _ e => congrFun (hI e) α
  have ind := FiniteVariables.indepF_of_disjoint dep disj
  obtain ⟨g, hg⟩ := conj' (Loc.pi h.1) (Loc.pi ind.1) fun a => by
    simp only [funext_iff]
    rw [h.2, ind.2]
    exact Finset.prod_congr rfl fun α _ => (FiniteVariables.sameLaw_varMove (h.1 α) (k α) (a α)).symm
  refine ⟨g, _, disj, fun α => ?_⟩
  have : variableMap₂ g (Z α) = variableMap₂ (k α) (Z α) := funext fun ω => congrFun (congrFun hg ω) α
  exact this ▸ dep α

end AbcFoundations.JetTheory
