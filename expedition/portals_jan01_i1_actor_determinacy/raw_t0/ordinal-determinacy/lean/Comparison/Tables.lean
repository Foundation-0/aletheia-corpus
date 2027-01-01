import Comparison.Language

/-! Finite truth-table operations on the common domain of all finite
assignments. Each operation is named once, at every arity. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion OrdinalDefinition
namespace Language
variable {R S P n' k' j x y p q r l G K : Z} {α : Type} {n k : ℕ}

abbrev Tables (D X : Z) := powers D (Positions D X)

def Added (D w X A p x : Z) := ∃ n ∈ w, IsFunc n X p ∧
  ∃ q ∈ A, ∃ z ∈ D, z = pair n x ∧ Adjoins z p q

theorem added_iff (m : ModelsZF D) (hx : X ∈ D) (h : IsFunc (natZ n) X p) (a : x ∈ X) :
    Added D omegaZ X A p x ↔ Tuples.appendAt (natZ n) p x ∈ A := by
  constructor
  · rintro ⟨i,_,fn,q,t,_,_,rfl,e⟩
    obtain rfl := Iteration.equal_length fn h
    rw [adjoins_iff.mp e] at t
    exact t
  exact fun k => ⟨_,natZ_in_omega n,h,_,k,_,m.ordered (natZ_mem m _) (m.trans _ hx a),
    rfl,adjoins_iff.mpr rfl⟩

structure Kit (D X L H : Z) : Prop where
  zf : ModelsZF D
  dom : X ∈ D
  labels : L ⊆ H
  omega : omegaZ ⊆ H
  inputs : ∀ l : List (Letter (H ∩ X)), posZ l ∈ H
  slots : ∀ l : List (Letter (H ∩ omegaZ)), posZ l ∈ H
  eq : ∀ i ∈ omegaZ, ∀ j ∈ omegaZ, (Positions D X).sep
    (fun p => OrdinalDefinition.Match X i j p Eq) ∈ H
  mem : ∀ i ∈ omegaZ, ∀ j ∈ omegaZ, (Positions D X).sep
    (fun p => OrdinalDefinition.Match X i j p (· ∈ ·)) ∈ H
  rel : ∀ R ∈ L, ∀ b ∈ Positions D omegaZ, b ∈ H →
    (Positions D X).sep (Arguments omegaZ X R b) ∈ H
  neg : ∀ A ∈ Tables D X, A ∈ H → (Positions D X).sep (fun p => p ∉ A) ∈ H
  conj : ∀ A ∈ Tables D X, A ∈ H → ∀ B ∈ Tables D X, B ∈ H →
    (Positions D X).sep (fun p => p ∈ A ∧ p ∈ B) ∈ H
  ex : ∀ A ∈ Tables D X, A ∈ H →
    (Positions D X).sep (fun p => ∃ x ∈ X, Added D omegaZ X A p x) ∈ H
  solve : ∀ A ∈ Tables D X, A ∈ H → ∀ p ∈ Positions D X, p ∈ H →
    (∃ x ∈ X, Added D omegaZ X A p x) → ∃ x ∈ H ∩ X, Added D omegaZ X A p x

theorem setup (m : ModelsZF D) (dc : DC D) (hx : X ∈ D) (hl : L ∈ CountableIn D (Tables D X)) :
    Prepare D (fun _ H => Kit D X L H) := by
  have hp := positions_in m hx
  have ht : Tables D X ∈ D := m.power _ hp
  have ho := m.omega_mem
  have cl := Prepare.both m dc (Prepare.seed ht hl) (Prepare.naturals m)
  have ls := Prepare.both m dc (Prepare.lists m dc hx) (Prepare.lists m dc ho)
  have eq : Formula3 (k := 1) (fun _ v i j p => OrdinalDefinition.Match (v 0) i j p Eq) := by
    intro β g i j p; unfold OrdinalDefinition.Match; firstOrder
  have mem : Formula3 (k := 1) (fun _ v i j p => OrdinalDefinition.Match (v 0) i j p (· ∈ ·)) := by
    intro β g i j p; unfold OrdinalDefinition.Match; firstOrder
  have rel : Formula3 (k := 2) (fun _ v => Arguments (v 0) (v 1)) := by
    intro β g i j p; unfold Arguments; firstOrder
  have neg : Definable (α := Fin 0) (fun _ _ A p => p ∉ A) := by intro β g i j; firstOrder
  have conj : Formula3 (k := 0) (fun _ _ A B p => p ∈ A ∧ p ∈ B) := by intro β g i j p; firstOrder
  have ex : Definable (α := Fin 2) (fun W v A p => ∃ x ∈ v 1, Added W (v 0) (v 1) A p x) := by
    intro β g i j; unfold Added Adjoins; firstOrder
  have solve : Formula3 (k := 2) (fun W v => Added W (v 0) (v 1)) := by
    intro β g i j p; unfold Added Adjoins; firstOrder
  have u : InModel D (Fin.elim0 : Fin 0 → Z) := fun i => Fin.elim0 i
  have v : InModel D (fun _ : Fin 1 => X) := fun _ => hx
  have w : InModel D ![omegaZ,X] := by intro i; fin_cases i; exact ho; exact hx
  have a := Prepare.both m dc (Prepare.two_inputs m dc ho ho hp (@eq) v)
    (Prepare.two_inputs m dc ho ho hp (@mem) v)
  have b := Prepare.two_inputs m dc (countable_parts hl).1 (positions_in m ho) hp (@rel) w
  have c := Prepare.both m dc (Prepare.sets m ht hp (@neg) u)
    (Prepare.two_inputs m dc ht ht hp (@conj) u)
  have d := Prepare.both m dc (Prepare.sets m ht hp (@ex) w)
    (Prepare.solve m dc ht hp hx (@solve) w)
  apply (Prepare.both m dc (Prepare.both m dc cl ls)
    (Prepare.both m dc (Prepare.both m dc a b) (Prepare.both m dc c d))).refine_of
  rintro _ _ _ H _ _ ⟨⟨⟨l,o⟩,i,j⟩,⟨⟨e,f⟩,r⟩,⟨n,k⟩,p,s⟩
  exact ⟨m,hx,l,o,i,j,fun _ a _ b => e _ a (o a) _ b (o b),
    fun _ a _ b => f _ a (o a) _ b (o b),fun _ a => r _ a (l a),n,k,p,s⟩
end Language

end
end UniversalDet.TA
