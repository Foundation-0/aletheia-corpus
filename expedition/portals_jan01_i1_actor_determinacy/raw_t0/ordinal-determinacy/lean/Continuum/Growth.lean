import Continuum.GroundCodes
namespace CanonicalContinuum.Intermediate
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

/-- Inflationary recursion with a table of possible outputs at each subset.
The table need not be monotone. -/
def Before (I D F x : Z) := ∃ i ∈ I, ∃ a ∈ D, pair i a ∈ F ∧ x ∈ a
def priorSet (X I D F : Z) := X.sep (Before I D F)
def advance (X R B : Z) := X.sep fun x => x ∈ B ∨ pair B x ∈ R
def Rule (X I D R F Y : Z) :=
  ∃ B ∈ D, (∀ x ∈ X, x ∈ B ↔ Before I D F x) ∧ ∀ x ∈ X, x ∈ Y ↔ x ∈ B ∨ pair B x ∈ R

def steps (M X I D R : Z) := filterPairs (prod (histories M I D) D) (Rule X I D R)

theorem prior_mem (m : ModelsZF M) (h : X ∈ M) (u : I ∈ M) (d : D ∈ M) (f' : F ∈ M) :
    priorSet X I D F ∈ space M X := by
  have e : Expressible (fun _ (w : Option (Fin 3) → Z) =>
    Before (w (some 0)) (w (some 1)) (w (some 2)) (w none)) := by
    unfold Before; firstOrder
  exact in_space.mpr ⟨sep_subset,e.sep m h ![I,D,F] (by intro n; fin_cases n; exact u; exact d; exact f')⟩

theorem advance_mem (m : ModelsZF M) (h : X ∈ M) (u : R ∈ M) (b' : B ∈ M) :
    advance X R B ∈ space M X := by
  have e : Expressible (fun _ (w : Option (Fin 2) → Z) =>
    w none ∈ w (some 0) ∨ pair (w (some 0)) (w none) ∈ w (some 1)) := by firstOrder
  exact in_space.mpr ⟨sep_subset,e.sep m h ![B,R] (by intro n; fin_cases n; exact b'; exact u)⟩

theorem steps_mem (m : ModelsZF M) (h : X ∈ M) (u : I ∈ M) (d : D ∈ M) (v : R ∈ M) :
    steps M X I D R ∈ M := by
  have e : Expressible (fun _ (w : Option (Option (Option (Fin 4))) → Z) =>
      Rule (w (some (some (some 0)))) (w (some (some (some 1))))
        (w (some (some (some 2)))) (w (some (some (some 3)))) (w (some none)) (w none)) := by
    unfold Rule Before; firstOrder
  have w : InModel M ![X,I,D,R] := by intro n; fin_cases n; exact h; exact u; exact d; exact v
  have t' := m.product (histories_mem m u d) d
  obtain ⟨φ,l⟩ := e
  apply m.filter t' _ _ w φ
  intro x hx y hy z hz
  exact l _ m.trans (fun _ => False) _ (((w.cons (m.trans _ t' hz)).cons hx).cons hy)

local notation "D₀" => space M X
local notation "P₀" => priorSet X I D₀ F
local notation "L₀" => steps M X I D₀ R

theorem restrict_ext {Q : Z → Prop} (h : Y ⊆ X) (l : ∀ x ∈ X, x ∈ Y ↔ Q x) :
    Y = X.sep Q := by
  ext x
  rw [mem_sep]
  exact ⟨fun v => ⟨h v,(l _ (h v)).mp v⟩,fun v => (l _ v.1).mpr v.2⟩

theorem output (e : pair F Y ∈ L₀) : Y = advance X R P₀ := by
  obtain ⟨s,B,d,k,l⟩ := pair_filterPairs.mp e
  rw [restrict_ext (in_space.mp d).1 k] at l
  exact restrict_ext (in_space.mp (pair_mem_prod.mp s).2).1 l

theorem trajectory (m : ModelsZF M) (h : X ∈ M) (u : I ∈ M) (o : I.IsOrdinal) (v : R ∈ M) :
    ∃ F ∈ M, IsFunc I D₀ F ∧ ∀ i ∈ I, ∀ Y, pair i Y ∈ F →
      Y = advance X R (priorSet X I D₀ (takeBelow i F)) := by
  have d := m.power _ h
  have st := steps_mem m h u d v
  have unique : UniqueValues L₀ := fun _ _ _ y z => (output y).trans (output z).symm
  have total : Seed.Total M I D₀ L₀ := by
    intro i a f b g
    have w := prior_mem m h u d b
    have l := advance_mem m h v (in_space.mp w).2
    exact ⟨_,l,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨in_histories (o.isTransitive _ a) b g,l⟩,
      _,w,fun _ e => mem_sep.trans (and_iff_right e),fun _ e => mem_sep.trans (and_iff_right e)⟩⟩
  obtain ⟨F,f',r'⟩ := Seed.deterministic m o u d st unique total
  exact ⟨F,f',r'.1,fun _ a _ b => output (r'.read o.isTransitive a b)⟩
end
end CanonicalContinuum.Intermediate
