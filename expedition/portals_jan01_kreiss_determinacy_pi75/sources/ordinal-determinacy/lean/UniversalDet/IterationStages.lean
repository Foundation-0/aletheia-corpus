import UniversalDet.IterationLetters
import UniversalDet.StageSpace

/-! Evaluation of an actual stage over its full order. Supremum
extraction uses the rank bound on the table of earlier data. -/
namespace UniversalDet.Iteration.Frame
open ZFSet Forcing Search.Code
noncomputable section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {M H G F : Z}
    {C : Coding M T} {a : Alphabet C} {S : Stages.Series} {i j : Ord} {g : Set P}

open Limit.Packing
variable {t : P} {σ κ : Ord}

omit [Preorder P] in
theorem Levels.of_cuts
    (cut : ∀ h ∈ C.cuts, Stages.Cut M S h)
    (level : ∀ i < T.endPt, ∀ F, Generic M (S i).P (S i).R F →
      Rows.Level (extension M F) (S i).γ)
    (inc : ∀ i j, i ≤ j → j < T.endPt → (S i).γ ≤ (S j).γ) : Levels C S :=
  ⟨level,inc,fun _ hh _ hi => ((cut _ hh).2 _ hi).1,fun _ hh _ hi => ((cut _ hh).2 _ hi).2⟩

namespace Staged
variable (d : Staged a S H) (e : Levels C S)

include d

theorem exists_filter (t : P) : ∃ G, GenericOver a M G := by
  obtain ⟨g,hg,_⟩ := d.pres.through t
  obtain ⟨G,h,_⟩ := d.all hg
  exact ⟨G,h⟩

theorem sup (pos : 0 < T.endPt) :
    ∃ σ, IsLUB ((fun i => (S i).γ) '' Set.Iio T.endPt) σ ∧ σ.toZFSet ∈ M :=
  previous_sup d.ctx.model pos (Stages.univ_mem d.ctx.model d.table)
    (fun _ h => (d.table.bounds d.ctx.model h).2.1)

theorem first (dc : Forcing.DC M) (h0 : T.endPt = 0)
    (n : Next M Ordinal.omega0 κ) (gen : GenericOver a M G) :
    Rows.Level (extension M G) κ := by
  have b := d.base
  obtain ⟨p,hp⟩ := gen.nonempty
  obtain ⟨t,_⟩ := C.range _ (gen.cond p hp)
  have eq := empty_stage d.pres a h0 t
  change Generic M C.poset a.relation G at gen
  rw [eq] at gen b
  exact one_level b gen dc n

variable (top : ∀ i < T.endPt, T.read t i = ∅)
include top e

theorem homogeneous : RelativeHomogeneous M C.poset a.relation {C.code t} := by
  obtain ⟨G,u⟩ := d.exists_filter t
  exact homogeneous_at_end d.pres d.ctx.model (d.realized e) (d.tokens e)
    (d.early e u) top d.tail

theorem successor (hk : i+1 = T.endPt)
    (choice : Seed.Chosen M (S i).P (S i).R (C.code t) (S i).γ.toZFSet (S i).δ.toZFSet)
    (gen : GenericOver a M G) :
    (S i).γ < (S i).δ ∧ Rows.Level (extension M G) (S i).δ := by
  have hi := (Order.lt_succ i).trans_eq hk
  refine successor_level d.pres d.ctx.model (d.realized e) (d.tokens e)
    (d.early e gen) top d.tail d.ctx.count gen (d.real gen) hk (d.ctx.ctx _ hi).high ?_ ?_
  · rwa [d.earlier _ hi,d.order _ hi]
  · rw [d.earlier _ hi]
    exact d.allowed _ hi _ gen

theorem decision (pos : 0 < T.endPt)
    (ub : IsLUB ((fun i => (S i).γ) '' Set.Iio T.endPt) σ) (hs : σ.toZFSet ∈ M) :
    ∃! K, K ∈ M ∧ Rows.Decision M C.poset a.relation (C.code t) σ.toZFSet K := by
  obtain ⟨G,u⟩ := d.exists_filter t
  exact limit_choice d.pres d.ctx.model (d.realized e) (d.tokens e)
    (d.early e u) top d.tail u (d.real u) pos ub hs

theorem limit (pos : 0 < T.endPt)
    (ub : IsLUB ((fun i => (S i).γ) '' Set.Iio T.endPt) σ) (hs : σ.toZFSet ∈ M)
    (hk : κ.toZFSet ∈ M)
    (choice : Rows.Decision M C.poset a.relation (C.code t) σ.toZFSet κ.toZFSet)
    (gen : GenericOver a M G) : σ ≤ κ ∧ Rows.Level (extension M G) κ :=
  limit_level_at d.pres d.ctx.model (d.realized e) (d.tokens e) (d.early e gen)
    top d.tail gen (d.real gen) pos ub hs hk choice

theorem choose (s : Seed.Supply M)
    (level : ∀ G, GenericOver a M G → Rows.Level (extension M G) κ) :
    ∃! B, B ∈ M ∧ Seed.Chosen M C.poset a.relation (C.code t) κ.toZFSet B := by
  obtain ⟨G,u⟩ := d.exists_filter t
  exact choose_next d.pres d.ctx.model (d.realized e) (d.tokens e)
    (d.early e u) top d.tail s d.ctx.count u (level G u)

theorem choice_result (hk : κ.toZFSet ∈ M) (pos : 0 < κ) (hb : F ∈ M)
    (choice : Seed.Chosen M C.poset a.relation (C.code t) κ.toZFSet F) :
    F.rank.toZFSet = F ∧ κ < F.rank := by
  obtain ⟨G,u⟩ := d.exists_filter t
  have v := choice.result d.ctx.count d.base (groundTop d.pres a top)
    (d.homogeneous e top) u hk pos hb
  exact ⟨v.1,v.2.1⟩

end Staged

end
end UniversalDet.Iteration.Frame
