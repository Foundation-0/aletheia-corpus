module

public import AbcConjecture.Foundations.JetTheory.FiniteVariables.Conjugacy
import AbcConjecture.Foundations.Preliminaries.ProbabilityLemmas.Support

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
variable {Γ Δ Θ : Type}

namespace FiniteVariables
theorem block_names_is_iff_ker_eq {J : Finset Name} {E : NameSampleSpace → Γ} : (Blk.names J).GeneratesBlock E ↔ Setoid.ker E = fine J := Iff.rfl

theorem dependsOn_of_is {J : Finset Name} {E : NameSampleSpace → Γ} (h : (Blk.names J).GeneratesBlock E) : DependsOn E (J : Set Name) :=
  dependsOn_iff_on.2 (block_names_is_iff_ker_eq.1 h).ge

theorem unif_of_is [Fintype Γ] {J : Finset Name} {E : NameSampleSpace → Γ} (h : (Blk.names J).GeneratesBlock E)
    (card : Fintype.card (OmI J) = Fintype.card Γ) : Unif E := by
  have inj : Function.Injective fun x => E (extend J x) := fun x y e => by
    have : fine J (extend J x) (extend J y) := (block_names_is_iff_ker_eq.1 h).le e
    exact (restrictNames_extend J x).symm.trans (Eq.trans this (restrictNames_extend J y))
  have := unif_equiv (uniform_coordinateRestriction J) (Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2 ⟨inj, card⟩))
  simpa only [Equiv.ofBijective_apply, apply_extend_coordinateRestriction (dependsOn_of_is h)] using this

theorem card_sampleSpace_singleton_name {q : ℕ} (hq : 2 ≤ q) (l : ℕ) : Fintype.card (OmI {nm q l}) = q := by
  rw [Fintype.card_pi, Finset.prod_coe_sort {nm q l} fun n => Fintype.card (Fin (Alphabet.size n)),
    Finset.prod_singleton, Fintype.card_fin]
  exact Nat.sub_add_cancel hq

theorem exists_disjoint_card_sampleSpace_eq (I : Finset Name) {q : ℕ} (hq : 0 < q) :
    ∃ J : Finset Name, Disjoint I J ∧ Fintype.card (OmI J) = q := by
  rcases (Nat.succ_le_of_lt hq).eq_or_lt with rfl | hq
  · exact ⟨∅, Finset.disjoint_empty_right I, by simp⟩
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (I.image Prod.snd)
  exact ⟨{nm q l}, Finset.disjoint_singleton_right.2 fun h => hl (Finset.mem_image_of_mem Prod.snd h),
    card_sampleSpace_singleton_name hq l⟩
end FiniteVariables

theorem exists_fresh (Γ : Type) [Fintype Γ] [Nonempty Γ] (I : Finset Name) :
    ∃ (E : NameSampleSpace → Γ) (J : Finset Name), Disjoint I J ∧ Unif E ∧ (Blk.names J).GeneratesBlock E := by
  obtain ⟨J, hd, card⟩ := FiniteVariables.exists_disjoint_card_sampleSpace_eq I (Fintype.card_pos (α := Γ))
  let e := Fintype.equivOfCardEq card
  exact ⟨fun ω => e (CoordinateRestriction₂ J ω), J, hd, FiniteVariables.unif_equiv (uniform_coordinateRestriction J) e, Setoid.ext fun _ _ => e.injective.eq_iff⟩

theorem exists_indep (Γ : Type) [Fintype Γ] [Nonempty Γ] {Z : NameSampleSpace → Δ} (h : Loc Z) :
    ∃ E : NameSampleSpace → Γ, Unif E ∧ Indep E Z :=
  let ⟨I, hI⟩ := h
  let ⟨E, _, hd, hE, hJ⟩ := exists_fresh Γ I
  ⟨E, hE, indep_of_disjoint (FiniteVariables.dependsOn_of_is hJ) hI hd.symm⟩

namespace FiniteVariables
theorem finiteProb_subtype_mul {X : Type} [Fintype X] (p q : X → Prop) [Fintype {x // p x}] [Nonempty {x // p x}] :
    FiniteEntropy₂.pr (fun x : {x // p x} => q x) * FiniteEntropy₂.pr p = FiniteEntropy₂.pr fun x => q x ∧ p x := by
  classical
  have pos : (Fintype.card {x // p x} : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  unfold FiniteEntropy₂.pr
  rw [← Fintype.card_subtype p, div_mul_div_cancel₀ pos]
  congr 2
  exact Finset.card_bij (fun x _ => x.1) (fun x hx => by simpa [x.2] using hx) (fun _ _ _ _ => Subtype.ext)
    fun x hx => by simpa [and_comm] using hx

theorem exists_coupling {Z' : NameSampleSpace → Δ} {E : NameSampleSpace → Θ} (h' : Loc Z') (hE : Loc E) (I : Finset Name) :
    ∃ (φ : Set.range E → NameSampleSpace → Δ) (J : Finset Name), Disjoint I J ∧ (∀ e, DependsOn (φ e) (J : Set Name)) ∧
      ∀ e z, pr (fun ω => φ e ω = z) * pr (fun ω => E ω = e) = pr fun ω => Z' ω = z ∧ E ω = e := by
  classical
  obtain ⟨K, hK', hK⟩ := exists_common₂ h' hE
  have := hE.finite_range.fintype
  let fib : Set.range E → Type := fun e => {x : OmI K // E (extend K x) = e}
  have : ∀ e, Nonempty (fib e) := fun ⟨_, ω, e⟩ => ⟨⟨CoordinateRestriction₂ K ω, (apply_extend_coordinateRestriction hK ω).trans e⟩⟩
  obtain ⟨T, J, hd, hT, hJ⟩ := exists_fresh (∀ e, fib e) I
  refine ⟨fun e ω => Z' (extend K (T ω e).1), J, hd,
    fun e => dependsOn_funOf (dependsOn_of_is hJ) (funOf_comp T fun t => Z' (extend K (t e).1)), fun e z => ?_⟩
  rw [prob_comp_of_uniform ((unif_pi_iff (E := fun e ω => T ω e)).1 hT |>.1 e) fun x => Z' (extend K x.1) = z,
    prob_eq_probOn (dependsOn_funOf hK (funOf_comp E (· = e.1))),
    prob_eq_probOn (I := K) fun ω ω' eq => congrArg₂ (fun a b => a = z ∧ b = e.1) (hK' eq) (hK eq)]
  exact finiteProb_subtype_mul (fun x => E (extend K x) = e) fun x => Z' (extend K x) = z
end FiniteVariables

theorem CondIndep.exists_conj {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} {E : NameSampleSpace → Θ} (h : CondIndep Z Z' E) (hE : FunOf E Z)
    {I : Finset Name} (hI : DependsOn Z (I : Set Name)) : ∃ (g : Ren) (I₁ : Finset Name), Disjoint I I₁ ∧
      variableMap₂ g Z = Z ∧ FunOf (variableMap₂ g Z') (pair E (CoordinateRestriction₂ I₁)) := by
  obtain ⟨hZ, hZ', hEl, cond⟩ := h
  obtain ⟨φ, J, hd, dep, law⟩ := FiniteVariables.exists_coupling hZ' hEl I
  let Y : NameSampleSpace → Δ := fun ω => φ ⟨E ω, ω, rfl⟩ ω
  have hY : FunOf Y (pair E (CoordinateRestriction₂ J)) := fun ω ω' e => by
    have e₁ : (⟨E ω, ω, rfl⟩ : Set.range E) = ⟨E ω', ω', rfl⟩ := Subtype.ext (congrArg Prod.fst e)
    simp only [Y, e₁]
    exact dep _ (Supp.fine_iff.1 (congrArg Prod.snd e))
  have same : SameLaw (pair Z Z') (pair Z Y) := fun ⟨c, z⟩ => by
    simp only [Prod.mk.injEq]
    by_cases hc : ∃ ω₀, Z ω₀ = c
    swap
    · rw [FiniteVariables.prob_eq_zero_of_forall_not fun ω hω => hc ⟨ω, hω.1⟩, FiniteVariables.prob_eq_zero_of_forall_not fun ω hω => hc ⟨ω, hω.1⟩]
    obtain ⟨ω₀, rfl⟩ := hc
    have e₁ : pr (fun ω => Z ω = Z ω₀ ∧ Z' ω = z) = pr fun ω => Z ω = Z ω₀ ∧ Z' ω = z ∧ E ω = E ω₀ :=
      FiniteVariables.prob_congr₂ fun ω => and_congr_right fun e => (and_iff_left (hE _ _ e)).symm
    have e₂ : pr (fun ω => Z ω = Z ω₀ ∧ E ω = E ω₀) = pr fun ω => Z ω = Z ω₀ :=
      FiniteVariables.prob_congr₂ fun ω => and_iff_left_of_imp (hE _ _)
    have e₃ : pr (fun ω => Z ω = Z ω₀ ∧ Y ω = z) = pr fun ω => Z ω = Z ω₀ ∧ φ ⟨E ω₀, ω₀, rfl⟩ ω = z :=
      FiniteVariables.prob_congr₂ fun ω => and_congr_right fun e => by
        have : (⟨E ω, ω, rfl⟩ : Set.range E) = ⟨E ω₀, ω₀, rfl⟩ := Subtype.ext (hE _ _ e)
        simp only [Y, this]
    refine mul_right_cancel₀ (FiniteVariables.eventProb_pos (A := fun ω => E ω = E ω₀) (hEl.comp (· = E ω₀)) rfl).ne' ?_
    rw [e₁, cond, e₂, e₃, (indep_of_disjoint hI (dep _) hd).2.2, mul_assoc, law]
  obtain ⟨g, hg, hg'⟩ := FiniteVariables.conj_pair (hZ.pair hZ') (hZ.pair ((hEl.pair (FiniteVariables.local_coordinateRestriction J)).funOf hY)) same
  exact ⟨g, J, hd, hg, hg' ▸ hY⟩

namespace FiniteVariables
theorem is_move {B : Blk} {Z : NameSampleSpace → Γ} (h : B.GeneratesBlock Z) (g : Ren) : (B.move g).GeneratesBlock (variableMap₂ g Z) :=
  congrArg (Var.move g.1) h
theorem varOn_move {B : Blk} {Z : NameSampleSpace → Γ} (h : B.VarOn Z) (g : Ren) : (B.move g).VarOn (variableMap₂ g Z) :=
  Supp.move_mono g.1 h
theorem varOff_move {B : Blk} {Z : NameSampleSpace → Γ} (h : B.VarOff Z) (g : Ren) : (B.move g).VarOff (variableMap₂ g Z) :=
  ⟨h.1.variableMap₅ g, Supp.move_mono g.1 h.2⟩
theorem move_inv (B : Blk) : B.move B.g⁻¹ = Blk.names B.I := by
  rw [Blk.move, inv_mul_cancel, Blk.names]

theorem block_names_varOff_of_disjoint {I J : Finset Name} (hd : Disjoint I J) {Z : NameSampleSpace → Γ} (h : DependsOn Z (J : Set Name)) :
    (Blk.names I).VarOff Z :=
  ⟨⟨J, h⟩, fun _ _ e => h fun n hn => Supp.off_iff.1 e n (Finset.disjoint_right.1 hd hn)⟩

theorem off_eq_inf {I J : Finset Name} (hd : Disjoint I J) : off I = fine J ⊓ off (I ∪ J) := by
  refine le_antisymm (le_inf ?_ (Supp.off_mono Finset.subset_union_left)) ?_
  · exact fun _ _ e => Supp.fine_iff.2 fun n hn => Supp.off_iff.1 e n (Finset.disjoint_right.1 hd hn)
  · rw [← Finset.union_sdiff_cancel_left hd]
    simpa using Supp.fine_sdiff_inf_off_le (I := I) (I' := I ∪ J)

theorem exists_renaming_swap_blocks [Fintype Γ] {I J : Finset Name} (hd : Disjoint I J) {X Y : NameSampleSpace → Γ}
    (hX : (Blk.names I).GeneratesBlock X) (hY : (Blk.names J).GeneratesBlock Y) (uX : Unif X) (uY : Unif Y) :
    ∃ g : Ren, variableMap₂ g Y = X ∧ (off J).move g.1 = off I := by
  have dX := dependsOn_of_is hX
  have dY := dependsOn_of_is hY
  have ind := indep_of_disjoint dX dY hd
  obtain ⟨g, ren, hg⟩ := conj (Finset.union_comm J I ▸ dependsOn_pair dY dX) (dependsOn_pair dX dY)
    (sameLaw_pair ind.symm ind (sameLaw_of_unif uY uX) (sameLaw_of_unif uX uY))
  have hXY : variableMap₂ g X = Y := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  refine ⟨g, funext fun ω => congrArg Prod.fst (congrFun hg ω), ?_⟩
  rw [off_eq_inf hd.symm, Var.move_inf, Finset.union_comm J I, ren.move_fine.2, ← block_names_is_iff_ker_eq.1 hX, ← ker_varMove, hXY,
    block_names_is_iff_ker_eq.1 hY, ← off_eq_inf hd]

theorem exists_chart_conj [Fintype Γ] {B B' : Blk} {X Y : NameSampleSpace → Γ} (hX : B.GeneratesBlock X) (hY : B'.GeneratesBlock Y) (uX : Unif X)
    (uY : Unif Y) : ∃ g : Ren, variableMap₂ g Y = X ∧ (B'.move g).cov = B.cov := by
  have : Nonempty Γ := ⟨X 0⟩
  obtain ⟨E, J, hd, uE, hE⟩ := exists_fresh Γ (B.I ∪ B'.I)
  rw [Finset.disjoint_union_left] at hd
  obtain ⟨g, hg, cg⟩ := exists_renaming_swap_blocks hd.1 (move_inv B ▸ is_move hX B.g⁻¹) hE (uX.variableMap₃ _) uE
  obtain ⟨k, hk, ck⟩ := exists_renaming_swap_blocks hd.2.symm hE (move_inv B' ▸ is_move hY B'.g⁻¹) uE (uY.variableMap₃ _)
  refine ⟨B.g * (g * (k * B'.g⁻¹)), ?_, ?_⟩
  · rw [varMove_mul, varMove_mul, varMove_mul, hk, hg, varMove_varMove_inv]
  · change Var.move B.g.1 (Var.move g.1 (Var.move k.1 (B'.move B'.g⁻¹).cov)) = _
    rw [move_inv]
    exact congrArg (Var.move B.g.1) ((congrArg (Var.move g.1) ck).trans cg)

theorem fine_union (I J : Finset Name) : fine (I ∪ J) = fine I ⊓ fine J :=
  Setoid.ext fun _ _ => by
    simp only [Setoid.inf_iff_and, Supp.fine_iff, Finset.forall_mem_union]
end FiniteVariables

theorem Indep.exists_blk {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} (h : Indep Z Z') : ∃ B : Blk, B.VarOn Z ∧ B.VarOff Z' := by
  obtain ⟨I, hI⟩ := h.1
  obtain ⟨k, J, hd, hJ⟩ := FiniteVariables.exists_varMove_dependsOn_disjoint h.2.1 I
  have ind := indep_of_disjoint hI hJ hd
  obtain ⟨g, hg, hg'⟩ := FiniteVariables.conj_pair (ind.1.pair ind.2.1) (h.1.pair h.2.1)
    (FiniteVariables.sameLaw_pair ind h (fun _ => rfl) (FiniteVariables.sameLaw_varMove h.2.1 k))
  have on : (Blk.names I).VarOn Z := dependsOn_iff_on.1 hI
  exact ⟨(Blk.names I).move g, hg ▸ FiniteVariables.varOn_move on g, hg' ▸ FiniteVariables.varOff_move (FiniteVariables.block_names_varOff_of_disjoint hd hJ) g⟩

theorem Unif.exists_blk [Fintype Γ] {E : NameSampleSpace → Γ} {Z : NameSampleSpace → Δ} (hE : Unif E) (h : Indep E Z) :
    ∃ B : Blk, B.GeneratesBlock E ∧ B.VarOff Z := by
  have : Nonempty Γ := ⟨E 0⟩
  obtain ⟨I, hI⟩ := h.2.1
  obtain ⟨E₀, J, hd, u₀, hJ⟩ := exists_fresh Γ I
  have ind := indep_of_disjoint (FiniteVariables.dependsOn_of_is hJ) hI hd.symm
  obtain ⟨g, hg, hg'⟩ := FiniteVariables.conj_pair (ind.1.pair ind.2.1) (h.1.pair h.2.1)
    (FiniteVariables.sameLaw_pair ind h (FiniteVariables.sameLaw_of_unif u₀ hE) fun _ => rfl)
  exact ⟨(Blk.names J).move g, hg ▸ FiniteVariables.is_move hJ g, hg' ▸ FiniteVariables.varOff_move (FiniteVariables.block_names_varOff_of_disjoint hd.symm hI) g⟩

theorem Blk.exists_split [Fintype Γ] [Fintype Δ] {B : Blk} {E : NameSampleSpace → Γ} {E' : NameSampleSpace → Δ} (h : B.GeneratesBlock (pair E E'))
    (hu : Unif (pair E E')) : ∃ B₁ B₂, B.Split B₁ B₂ ∧ B₁.GeneratesBlock E ∧ B₂.GeneratesBlock E' := by
  have : Nonempty Γ := ⟨E 0⟩
  have : Nonempty Δ := ⟨E' 0⟩
  obtain ⟨Y, J, -, uY, hY⟩ := exists_fresh Γ ∅
  obtain ⟨Y', J', hd, uY', hY'⟩ := exists_fresh Δ J
  have hYY' : (Blk.names (J ∪ J')).GeneratesBlock (pair Y Y') := by
    rw [FiniteVariables.block_names_is_iff_ker_eq, FiniteVariables.fine_union, ← FiniteVariables.block_names_is_iff_ker_eq.1 hY, ← FiniteVariables.block_names_is_iff_ker_eq.1 hY']
    exact Setoid.ext fun _ _ => Prod.ext_iff
  obtain ⟨g, hg, cov⟩ := FiniteVariables.exists_chart_conj h hYY' hu
    (unif_pair_iff.2 ⟨uY, uY', indep_of_disjoint (FiniteVariables.dependsOn_of_is hY) (FiniteVariables.dependsOn_of_is hY') hd⟩)
  have e : variableMap₂ g Y = E := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  have e' : variableMap₂ g Y' = E' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  exact ⟨⟨g, J⟩, ⟨g, J'⟩, ⟨g, J, J', hd, rfl, rfl, rfl, rfl, h.symm.trans (hg ▸ FiniteVariables.is_move hYY' g), cov.symm⟩,
    e ▸ FiniteVariables.is_move hY g, e' ▸ FiniteVariables.is_move hY' g⟩

theorem Blk.GeneratesBlock.loc {B : Blk} {Z : NameSampleSpace → Γ} (h : B.GeneratesBlock Z) : Loc Z :=
  ((FiniteVariables.local_coordinateRestriction B.I).variableMap₅ B.g).funOf fun _ _ e => Eq.ge h e

theorem is_coord {q : ℕ} (hq : 2 ≤ q) (l : ℕ) : (Blk.names {nm q l}).GeneratesBlock (coord q l) := by
  have lt : ∀ ω : NameSampleSpace, (ω (nm q l) : ℕ) < q := fun ω => (ω (nm q l)).2.trans_eq (Nat.sub_add_cancel hq)
  refine FiniteVariables.block_names_is_iff_ker_eq.2 (Setoid.ext fun ω ω' => ?_)
  rw [Supp.fine_iff, Setoid.ker_def, coord, coord, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt ω),
    Nat.mod_eq_of_lt (lt ω'), Fin.val_inj]
  simp

theorem unif_coord {q : ℕ} [NeZero q] (hq : 2 ≤ q) {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    Unif fun ω α => coord q (i α) ω :=
  unif_pi_iff.2 ⟨fun _ => FiniteVariables.unif_of_is (is_coord hq _) ((FiniteVariables.card_sampleSpace_singleton_name hq _).trans (ZMod.card q).symm),
    FiniteVariables.indepF_of_disjoint (fun α => FiniteVariables.dependsOn_of_is (is_coord hq (i α))) fun _ _ ne =>
      Finset.disjoint_singleton.2 fun e => ne (i.injective (congrArg Prod.snd e))⟩

theorem Blk.exists_coords {q : ℕ} [NeZero q] (hq : 2 ≤ q) {σ : Type} [Fintype σ] [DecidableEq σ] {B : Blk}
    {E : σ → NameSampleSpace → ZMod q} (hB : B.GeneratesBlock fun ω α => E α ω) (hE : Unif fun ω α => E α ω) (i : σ ↪ ℕ) :
    ∃ g : Ren, (∀ α, variableMap₂ g (coord q (i α)) = E α) ∧
      (Blk.mk g (Finset.univ.image fun α => nm q (i α))).cov = B.cov := by
  have names : (Blk.names (Finset.univ.image fun α => nm q (i α))).GeneratesBlock fun ω α => coord q (i α) ω := by
    refine FiniteVariables.block_names_is_iff_ker_eq.2 (Setoid.ext fun ω ω' => ?_)
    rw [Supp.fine_iff, Finset.forall_mem_image, Setoid.ker_def, funext_iff]
    refine forall_congr' fun α => ?_
    have := Setoid.ext_iff.1 (FiniteVariables.block_names_is_iff_ker_eq.1 (is_coord hq (i α))) ω ω'
    rw [Supp.fine_iff] at this
    simpa using this
  obtain ⟨g, hg, cov⟩ := FiniteVariables.exists_chart_conj hB names hE (unif_coord hq i)
  exact ⟨g, fun α => funext fun ω => congrFun (congrFun hg ω) α, cov⟩

end AbcFoundations.JetTheory
