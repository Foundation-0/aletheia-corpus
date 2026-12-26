import Conjectures.ErdosHajnalLifts.GameAux
import Mathlib.Order.Lattice.Nat

/-!
# Sub-positions of failed attempts
-/

namespace EHLifts

open Pos

/-- The least element of `X` joined to `w` by a blue edge (`0` if there is none). -/
noncomputable def chi (X : Finset ℕ) (q : Pos) (w : ℕ) : ℕ := sInf {y | y ∈ X ∧ q.blue w y}

theorem chi_spec {X : Finset ℕ} {q : Pos} {w : ℕ} (h : ∃ y ∈ X, q.blue w y) :
    chi X q w ∈ X ∧ q.blue w (chi X q w) := by
  have : ({y | y ∈ X ∧ q.blue w y} : Set ℕ).Nonempty := by
    obtain ⟨y, hy, hb⟩ := h
    exact ⟨y, hy, hb⟩
  exact Nat.sInf_mem this

/-- The sub-position on `F`, colored by `chi`. -/
noncomputable def subpos (q : Pos) (F X : Finset ℕ) : Pos := (q.restrict F).recolor (chi X q)

theorem Pos.recolor_move (r : Pos) (f f' : ℕ → ℕ) (S : Finset ℕ) (x : ℕ) (a : ℕ → Bool) (c : ℕ)
    (hf : ∀ u ∈ r.V, f' u = f u) :
    (r.move S x a c).recolor f' = (r.recolor f).move S x a (f' x) := by
  refine Pos.ext rfl (fun u v => Iff.rfl) (fun u v => Iff.rfl) (fun u => ?_)
  simp only [recolor, move, addv, erase, Finset.mem_insert]
  by_cases hu : u = x
  · simp [hu]
  · by_cases hv : u ∈ r.V
    · simp [hu, hv, hf u hv]
    · simp [hu, hv]

theorem subpos_empty (q : Pos) (X : Finset ℕ) : subpos q ∅ X = Pos.empty := by
  unfold subpos
  rw [Pos.restrict_empty]
  refine Pos.ext rfl (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun u => ?_)
  simp [recolor, Pos.empty]

/-- Sub-position: the relations of `r` are those of `q` on the vertices of `r`. -/
def IsSub (r q : Pos) : Prop :=
  r.V ⊆ q.V ∧ ∀ u ∈ r.V, ∀ v ∈ r.V, (r.red u v ↔ q.red u v) ∧ (r.blue u v ↔ q.blue u v)

theorem RedInd_sub {W : Type} {H : SimpleGraph W} {r q : Pos} (h : IsSub r q) :
    RedInd H r → RedInd H q := by
  rintro ⟨φ, hφ, hV, hE⟩
  refine ⟨φ, hφ, fun a => h.1 (hV a), fun a b hab => ?_⟩
  have h1 := hE a b hab
  have h2 := h.2 _ (hV a) _ (hV b)
  exact ⟨fun hh => h2.1.mp (h1.1 hh), fun hh => ⟨fun hr => (h1.2 hh).1 (h2.1.mpr hr),
    fun hb => (h1.2 hh).2 (h2.2.mpr hb)⟩⟩

theorem isSub_restrictColor_subpos (q : Pos) (F X : Finset ℕ) (c : ℕ) :
    IsSub ((subpos q F X).restrictColor c) q := by
  refine ⟨?_, ?_⟩
  · intro u hu
    simp only [subpos, restrictColor, restrict, recolor, Finset.mem_inter] at hu
    exact hu.1.1
  · intro u hu v hv
    simp only [subpos, restrictColor, restrict, recolor, Finset.mem_inter] at hu hv ⊢
    constructor
    · constructor
      · exact fun h => h.1.1
      · exact fun h => ⟨⟨h, hu.1.2, hv.1.2⟩, hu.2, hv.2⟩
    · constructor
      · exact fun h => h.1.1
      · exact fun h => ⟨⟨h, hu.1.2, hv.1.2⟩, hu.2, hv.2⟩

end EHLifts
