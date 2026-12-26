import Conjectures.ErdosHajnalLifts.GameLemmas

/-!
# Outcomes and winning positions
-/

namespace EHLifts

open Pos

/-- A red induced copy of `H`. -/
def RedInd {W : Type} (H : SimpleGraph W) (p : Pos) : Prop :=
  ∃ φ : W → ℕ, Function.Injective φ ∧ (∀ a, φ a ∈ p.V) ∧ ∀ a b, a ≠ b →
    (H.Adj a b → p.red (φ a) (φ b)) ∧ (¬ H.Adj a b → ¬ p.red (φ a) (φ b) ∧ ¬ p.blue (φ a) (φ b))

/-- A blue clique of order `k`. -/
def BlueClique (k : ℕ) (p : Pos) : Prop :=
  ∃ C : Finset ℕ, C ⊆ p.V ∧ C.card = k ∧ ∀ u ∈ C, ∀ v ∈ C, u ≠ v → p.blue u v

/-- The target: a red induced `H` or a blue clique of order `k`. -/
def goalHk {W : Type} (H : SimpleGraph W) (k : ℕ) (p : Pos) : Prop :=
  RedInd H p ∨ BlueClique k p

/-- A goal stable under passing from a restriction to the whole position. -/
def Mono (g : Pos → Prop) : Prop := ∀ p U, g (p.restrict U) → g p

/-- A monochromatic outcome. -/
def monoGoal (g : Pos → Prop) (p : Pos) : Prop := ∃ c, g (p.restrictColor c)

/-- `Wins K g p`: from `p` we can force the goal `g` against an adversary who colors each new
vertex with a color of `K`. -/
inductive Wins (K : Finset ℕ) (g : Pos → Prop) : Pos → Prop
  | done {p : Pos} : g p → Wins K g p
  | step {p : Pos} (S : Finset ℕ) : S ⊆ p.V →
      (∀ x : ℕ, x ∉ p.V → ∀ (a : ℕ → Bool) (c : ℕ), c ∈ K → Wins K g (p.move S x a c)) →
      Wins K g p

namespace Pos

theorem restrict_move_not_mem (q : Pos) (U St S : Finset ℕ) (x : ℕ) (a : ℕ → Bool) (c : ℕ)
    (hx : x ∉ U) (hS : St ∩ U = S) :
    (q.move St x a c).restrict U = (q.restrict U).erase S := by
  have hSU : ∀ v, v ∈ U → (v ∈ St ↔ v ∈ S) := by
    intro v hv
    rw [← hS]; simp [hv]
  have hxu : ∀ u, u ∈ U → u ≠ x := fun u hu h => hx (h ▸ hu)
  refine Pos.ext ?_ ?_ ?_ ?_
  · ext u
    simp only [restrict, move, addv, erase, Finset.mem_insert, Finset.mem_inter]
    constructor
    · rintro ⟨hu | hu, hu'⟩
      · exact absurd (hu ▸ hu') hx
      · exact ⟨hu, hu'⟩
    · rintro ⟨hu, hu'⟩; exact ⟨Or.inr hu, hu'⟩
  · intro u v
    simp only [restrict, move, addv, erase]
    constructor
    · rintro ⟨h | ⟨h1, _⟩ | ⟨h1, _⟩, hu, hv⟩
      · exact ⟨h, hu, hv⟩
      · exact absurd h1 (hxu u hu)
      · exact absurd h1 (hxu v hv)
    · rintro ⟨h, hu, hv⟩; exact ⟨Or.inl h, hu, hv⟩
  · intro u v
    simp only [restrict, move, addv, erase]
    constructor
    · rintro ⟨h | ⟨h1, _⟩ | ⟨h1, _⟩, hu, hv⟩
      · refine ⟨⟨h.1, hu, hv⟩, ?_⟩
        rintro ⟨h1, h2⟩
        exact h.2 ⟨(hSU u hu).mpr h1, (hSU v hv).mpr h2⟩
      · exact absurd h1 (hxu u hu)
      · exact absurd h1 (hxu v hv)
    · rintro ⟨⟨h, hu, hv⟩, hn⟩
      exact ⟨Or.inl ⟨h, fun ⟨h1, h2⟩ => hn ⟨(hSU u hu).mp h1, (hSU v hv).mp h2⟩⟩, hu, hv⟩
  · intro u
    simp only [restrict, move, addv, erase, Finset.mem_insert, Finset.mem_inter]
    by_cases hu : u ∈ U
    · have := hxu u hu
      simp [hu, this]
    · simp [hu]

theorem mem_colorSet {p : Pos} {c u : ℕ} : u ∈ p.colorSet c ↔ u ∈ p.V ∧ p.vc u = c := by
  simp [colorSet]

theorem colorSet_move (q : Pos) (St : Finset ℕ) (x : ℕ) (a : ℕ → Bool) (c c0 : ℕ)
    (hx : x ∉ q.V) :
    (q.move St x a c).colorSet c0 = if c = c0 then insert x (q.colorSet c0) else q.colorSet c0 := by
  ext u
  simp only [mem_colorSet, move, addv, erase, Finset.mem_insert]
  by_cases hu : u = x
  · subst hu
    by_cases hc : c = c0 <;> simp [hc, hx, mem_colorSet]
  · by_cases hc : c = c0 <;> simp [hc, hu, mem_colorSet]

theorem restrict_restrict (p : Pos) (U U' : Finset ℕ) :
    (p.restrict U).restrict U' = p.restrict (U ∩ U') := by
  refine Pos.ext ?_ ?_ ?_ ?_
  · ext u; simp [restrict]
  · intro u v; simp [restrict]; tauto
  · intro u v; simp [restrict]; tauto
  · intro u
    by_cases h1 : u ∈ p.V <;> by_cases h2 : u ∈ U <;> by_cases h3 : u ∈ U' <;> simp [restrict, h1, h2, h3]

end Pos

theorem mono_goalHk {W : Type} (H : SimpleGraph W) (k : ℕ) : Mono (goalHk H k) := by
  intro p U h
  rcases h with ⟨φ, hφ, hV, hE⟩ | ⟨C, hC, hcard, hcl⟩
  · refine Or.inl ⟨φ, hφ, fun a => (Finset.mem_inter.mp (hV a)).1, fun a b hab => ?_⟩
    have h1 := hE a b hab
    have hu := (Finset.mem_inter.mp (hV a)).2
    have hv := (Finset.mem_inter.mp (hV b)).2
    refine ⟨fun h => (h1.1 h).1, fun h => ?_⟩
    have := h1.2 h
    exact ⟨fun hr => this.1 ⟨hr, hu, hv⟩, fun hb => this.2 ⟨hb, hu, hv⟩⟩
  · refine Or.inr ⟨C, fun u hu => (Finset.mem_inter.mp (hC hu)).1, hcard, fun u hu v hv huv => ?_⟩
    exact (hcl u hu v hv huv).1

end EHLifts
