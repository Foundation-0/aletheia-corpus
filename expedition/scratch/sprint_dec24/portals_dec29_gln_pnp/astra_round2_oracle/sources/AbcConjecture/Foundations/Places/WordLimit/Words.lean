module

public import AbcConjecture.Foundations.Places.AlphabetModels

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

namespace FW
variable {R : Type} [CommRing R] {A : Type} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem exists_finsetInf {J : Type} (s : Finset J) (w : J → FW R A ι) :
    ∃ w' : FW R A ι, ∀ (M : PP.{u} R) (U : A → M.Sub Unit), w'.eval U = s.inf fun j => (w j).eval U := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨(FW.bot ι).comap 0, fun M U => by simp [eval]⟩
  | cons j s _ ih =>
    obtain ⟨v, e⟩ := ih
    exact ⟨(w j).inf v, fun M U => by simp only [eval, e, Finset.inf_cons]⟩

theorem exists_pi (w : FW R A ι) (κ : Type) [Fintype κ] : ∃ w' : FW R A (ι × κ),
    ∀ (M : PP.{u} R) (U : A → M.Sub Unit), w'.eval U = PP.Sub.pi fun _ : κ => w.eval U := by
  obtain ⟨v, e⟩ := exists_finsetInf.{u} Finset.univ fun j : κ => w.comap (sel R fun i => (i, j))
  exact ⟨v, fun M U => by rw [e, PP.Sub.pi_eq]; rfl⟩

theorem exists_tens (w : FW R A ι) (w' : FW R A κ) : ∃ v : FW R A (ι × κ),
    ∀ (M : PP.{u} R) (U : A → M.Sub Unit), v.eval U = (w.eval U).tens (w'.eval U) := by
  obtain ⟨p, e⟩ := w.exists_pi.{u} κ
  obtain ⟨p', e'⟩ := w'.exists_pi.{u} ι
  classical
  exact ⟨p.inf (p'.comap fun (a : κ × ι) (b : ι × κ) => if a = b.swap then 1 else 0), fun M U => by
    rw [PP.Sub.tens, ← e, ← e']
    rfl⟩
end FW

variable {N : Type} [Alphabet N] {K : Type} [Field K] {Q : LeveledPartitionParty N → Prop}

theorem exists_formalWord_of_word {M : FiniteLengthSystem.{u} K} {F : LeveledPartitionParty N → M.F} {A : Finset N} {ι : Type} [Fintype ι] {S : M.Sub ι}
    (hS : PP.Word (stepsOn Q F A) ι S) : ∃ w : FW K ({x // Q x} × ℝ) ι, w.eval (leveledPartitionPartyStepAtom Q F) = S ∧
      ∀ (M' : FiniteLengthSystem.{u} K) (F' : LeveledPartitionParty N → M'.F) (𝒰 : Set (M'.Sub Unit)),
        (∀ x a, Q x → x.IsOn A → (F' x).step a ∈ 𝒰) → PP.Word 𝒰 ι (w.eval (leveledPartitionPartyStepAtom Q F')) := by
  induction hS with
  | gen hU =>
    obtain ⟨x, a, hx, on, rfl⟩ := hU
    exact ⟨.gen (⟨x, hx⟩, a), rfl, fun _ _ _ h => .gen (h x a hx on)⟩
  | bot ι => exact ⟨.bot ι, rfl, fun _ _ _ _ => .bot ι⟩
  | inf _ _ h h' =>
    obtain ⟨⟨w, rfl, e⟩, w', rfl, e'⟩ := And.intro h h'
    exact ⟨w.inf w', rfl, fun _ _ _ h => (e _ _ _ h).inf (e' _ _ _ h)⟩
  | sup _ _ h h' =>
    obtain ⟨⟨w, rfl, e⟩, w', rfl, e'⟩ := And.intro h h'
    exact ⟨w.sup w', rfl, fun _ _ _ h => (e _ _ _ h).sup (e' _ _ _ h)⟩
  | map t _ h =>
    obtain ⟨w, rfl, e⟩ := h
    exact ⟨w.map t, rfl, fun _ _ _ h => (e _ _ _ h).map t⟩
  | comap t _ h =>
    obtain ⟨w, rfl, e⟩ := h
    exact ⟨w.comap t, rfl, fun _ _ _ h => (e _ _ _ h).comap t⟩

end AbcFoundations
