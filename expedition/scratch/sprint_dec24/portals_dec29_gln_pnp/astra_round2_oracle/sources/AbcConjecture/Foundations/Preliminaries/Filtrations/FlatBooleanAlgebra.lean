module

public import AbcConjecture.Foundations.Preliminaries.Filtrations.FlatLaws
public import AbcConjecture.Foundations.Preliminaries.Filtrations.GradingInvariants

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.Fil
open HCone
namespace Flat
variable {L : Type*} [RkLat L] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Φ : Flat L ν}
  {f g : Ω → ℝ} {x y z : Fil L} {A B : Set Ω} {S T : L}

theorem RepresentsEvent.unique (hS : Φ.RepresentsEvent A S) (hT : Φ.RepresentsEvent A T) : S = T := le_antisymm (hS.mono hT subset_rfl) (hT.mono hS subset_rfl)

theorem RepresentsEvent.congr (hS : Φ.RepresentsEvent A S) (h : A = B) : Φ.RepresentsEvent B S := h ▸ hS

theorem opp (hx : Φ.Rep f x) (hy : Φ.Rep (fun ω => -f ω) y) : Opp x y := by
  have := Φ.add hx hy
  simp only [add_neg_cancel] at this
  exact unique this Φ.zero

theorem keeps (hx : Φ.Rep f x) (hy : Φ.Rep (fun ω => -f ω) y) (hz : Φ.Rep g z) : Keeps x y z := by
  rw [(opp hx hy).keeps_iff, Φ.ip_eq hz hx, Φ.ip_eq hz hy]
  simp only [mul_neg, integral_neg, add_neg_cancel]

theorem rep_neg (hx : Φ.Rep f x) (hy : Φ.Rep g y) (h : Opp x y) : Φ.Rep (fun ω => -f ω) y := by
  obtain ⟨u, hu⟩ := Φ.ex (Φ.meas hx).neg (Φ.memLp hx).neg
  rwa [(opp hx hu).eq_of_keeps h (keeps hx hu hy)]

variable [IsFiniteMeasure ν]
theorem ev_empty (Φ : Flat L ν) : Φ.RepresentsEvent ∅ ⊥ := by
  obtain ⟨S, hS⟩ := Φ.exists_ev .empty
  rwa [← RkLat.eq_bot_of_val (a := S) (by rw [hS.val_eq, measureReal_empty])]

theorem ev_univ (Φ : Flat L ν) : Φ.RepresentsEvent univ ⊤ := by
  obtain ⟨S, hS⟩ := Φ.exists_ev .univ
  rwa [← RkLat.eq_top_of_val (a := S) (by rw [hS.val_eq, Φ.real_univ])]

theorem RepresentsEvent.finsetSup {J : Type*} (s : Finset J) {E : J → Set Ω} {U : J → L} (h : ∀ j ∈ s, Φ.RepresentsEvent (E j) (U j)) :
    Φ.RepresentsEvent (⋃ j ∈ s, E j) (s.sup U) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.ev_empty
  | insert j s _ ih =>
    rw [Finset.set_biUnion_insert, Finset.sup_insert]
    exact (h j (Finset.mem_insert_self j s)).sup (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem RepresentsEvent.isCompl (hS : Φ.RepresentsEvent A S) (hT : Φ.RepresentsEvent Aᶜ T) : IsCompl S T :=
  ⟨disjoint_iff.2 (((hS.inf hT).congr (inter_compl_self A)).unique Φ.ev_empty),
    codisjoint_iff.2 (((hS.sup hT).congr (union_compl_self A)).unique Φ.ev_univ)⟩

theorem RepresentsEvent.split {U : L} (hS : Φ.RepresentsEvent A S) (hT : Φ.RepresentsEvent Aᶜ T) (hU : Φ.RepresentsEvent B U) : U = (U ⊓ S) ⊔ (U ⊓ T) :=
  hU.unique (((hU.inf hS).sup (hU.inf hT)).congr (inter_union_compl B A))

theorem rep_of_ev (hf : Measurable f) (h2 : MemLp f 2 ν) (h : ∀ a, Φ.RepresentsEvent (f ⁻¹' Ici a) (x.step a)) : Φ.Rep f x := by
  obtain ⟨u, hu⟩ := Φ.ex hf h2
  rwa [show x = u from Fil.ext (funext fun a => (h a).unique (ev_step hu a))]

theorem addConst (hx : Φ.Rep f x) (c : ℝ) : Φ.Rep (fun ω => f ω + c) (x.addConst c) :=
  rep_of_ev ((Φ.meas hx).add_const c) ((Φ.memLp hx).add (memLp_const c)) fun a =>
    (ev_step hx (a - c)).congr (by ext ω; simp)
end Flat

theorem Comm.exists_flat_neg {L : Type*} [RkLat L] {J : Type} [Fintype J] {x x' : J → Fil L} (h : Comm x x') :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω) (_ : IsFiniteMeasure ν) (Φ : Flat L ν) (f : J → Ω → ℝ),
      ∀ j, Φ.Rep (f j) (x j) ∧ Φ.Rep (fun ω => -f j ω) (x' j) := by
  have H : Comm (Sum.elim x x') (Sum.elim x' x) := by
    refine ⟨fun j => ?_, fun i j => ?_⟩
    · cases j with
      | inl j => exact h.opp j
      | inr j => exact (h.opp j).symm
    · rcases i with i | i <;> rcases j with j | j
      exacts [h.keeps i j, (h.keeps i j).symm, (h.keeps i j).imp Keeps.symm Keeps.symm,
        (h.keeps i j).symm.imp Keeps.symm Keeps.symm]
  obtain ⟨ν, fin, Φ, rep⟩ := H.exists_flat
  exact ⟨_, _, ν, fin, Φ, fun j ω => ω (.inl j), fun j =>
    ⟨rep (.inl j), Flat.rep_neg (rep (.inl j)) (rep (.inr j)) (h.opp j)⟩⟩

end AbcFoundations.Fil
