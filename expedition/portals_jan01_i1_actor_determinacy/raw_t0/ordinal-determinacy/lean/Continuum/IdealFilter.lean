import Continuum.IdealCorrect

namespace CanonicalContinuum.Star.Iterate
noncomputable section
open UniversalDet ZFSet UniversalDet.Forcing UniversalDet.Iteration
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Referee CanonicalContinuum.Matrix
local notation "Ord" => UniversalDet.Ord
variable {M N K V B W U T H X Y P Q R G F I J D A x y z p i j : Z}
variable {ρ α β γ δ κ : Ord} {ι : Type}
local notation "Ω₀" => Ordinal.omega0
local notation "Λ" => α.toZFSet
local notation "Κ" => ρ.toZFSet
open UniversalDet.Search.Code
open CanonicalContinuum.Star
variable {E A₀ Z₀ L O L₁ D₁ B₁ k e q f g a b c t u v w h r : Z}
variable {S : Z}

def GoodFilter (M L A P G : Z) :=
  G ⊆ P ∧ ∀ p ∈ P, p ∈ G ↔ Reaches M L A p

theorem countable (m : ModelsZF M) (_k : Κ ∈ M) (a : Ω₀ ≤ ρ) :
    HC M ⊆ hereditary M Κ := by
  intro p v
  obtain ⟨T,h,t,x,l⟩ := (member m).mp v
  exact (member m).mpr ⟨T,h,t,x,l.adjust (Limit.Packing.sub a) (fun _ i => i)⟩

theorem standard_rule :
    ∃ φ : Form (Fin 3), ∀ M, ModelsZF M → ∀ α : Ord, α.toZFSet ∈ M → Ω₀ ≤ α →
    ∀ A ∈ space M α.toZFSet, ∀ p ∈ HC M,
    Reaches M α.toZFSet A p ↔ Holds (hereditary M α.toZFSet) φ ![p,A,α.toZFSet] := by
  obtain ⟨φ,d⟩ := local_code (2 : Fin 3) 1 0
  refine ⟨φ,?_⟩
  intro M m α k l A a p v
  have r : InModel (hereditary M α.toZFSet) ![p,A,α.toZFSet] := by
    intro i
    fin_cases i
    · exact countable m k l v
    · exact subset_mem m k l (in_space.mp a).2 (in_space.mp a).1
    exact subset_mem m k l k (fun _ i => i)
  exact (reaches_iff m k l).trans (d _ (hereditary_trans m) (fun _ => False) _ r).symm

theorem standard (m : ModelsZF V) (z : Witness V α P R G) (s : P ⊆ HC V)
    (a : A ∈ space V Λ) (h : GoodFilter V Λ A P G) : Standard V α P G := by
  obtain ⟨φ,d⟩ := standard_rule
  exact ⟨A,a,φ,fun p y => (h.2 p y).trans (d V m α z.first.mem
    (z.first.above m m.omega_mem).le A a p (s y))⟩

theorem transfer (w : ListsFrom K V ρ) (v : ListsFrom K B ρ)
    (d : Long.CommonData K V) (b : Long.CommonData K B) (e : α ≤ ρ)
    (z : Witness V α P R G) (s : P ⊆ HC V)
    (a : A ∈ space V Λ) (h : GoodFilter V Λ A P G) :
    G ∈ K ∧ Witness B α P R G ∧ A ∈ space B Λ ∧ GoodFilter B Λ A P G := by
  have g := standard_ground w d e z (standard w.outer.1 z s a h)
  have n := transport w v d b e z (v.sub g)
  have l := (z.first.above w.outer.1 w.outer.1.omega_mem).le
  have u := (n.first.above v.outer.1 v.outer.1.omega_mem).le
  refine ⟨g,n,by rwa [subsets v e,← subsets w e],h.1,?_⟩
  intro p c
  rw [h.2 p c,reaches_iff w.outer.1 z.first.mem l,reaches_iff v.outer.1 n.first.mem u,
    common w v e]

end
end CanonicalContinuum.Star.Iterate
