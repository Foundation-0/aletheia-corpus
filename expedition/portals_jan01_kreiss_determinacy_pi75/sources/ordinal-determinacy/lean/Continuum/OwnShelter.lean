import Continuum.OwnResponse
namespace CanonicalContinuum.OwnMoves
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.OrdinalDefinition UniversalDet.Search.Code.Small
open CanonicalContinuum.Definition CanonicalContinuum.Matrix CanonicalContinuum.Long
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Ω₀" => Ordinal.omega0
open CanonicalContinuum.Obstruction UniversalDet.ClubGame
variable {seat : Seat} {n l h : ℕ} {x₁ x₂ : Play (Letter K)} {σ₁ σ₂ : Strategy (Letter K)}
variable {s₁ : Strategy (Letter κ.toZFSet)} {p₁ p₂ : Play (Letter κ.toZFSet)}
local notation "w₀" => omegaZ
local notation "o₀" => natZ 0
local notation "H₀" => Positions M K
local notation "U₀" => sequences M K
variable {b₀ : List (Letter K)} {d₀ : List (Letter κ.toZFSet)}
variable {i₀ : Seat} {w : Z}

def Shelters (M K Y : Z) (seat : Seat) (C : Z) :=
  ∀ z ∈ C, ∀ b : List (Letter K), (∀ a ∈ b, a.val ∈ C ∩ z) → Safe M K Y seat b z

theorem Safe.raise (o : z.IsOrdinal) (p : Safe M K Y seat b₀ y) (u : y ∈ z) :
    Safe M K Y seat b₀ z := by
  refine ⟨fun _ i => o.mem_trans (p.1 _ i) u,?_⟩
  intro i h σ a v r j l g
  exact o.mem_trans (p.2 i h σ a v r j l g) u

theorem Family.shelters (d : Family M Λ Y) (w : SmallAt M Λ omegaZ) (seat : Seat) :
    ∃ D, Omega.Club M κ D ∧ Shelters M Λ Y seat D := by
  have m := d.model
  have k := d.alphabet
  have l := (Limit.noLast_iff _).mp d.limit
  obtain ⟨C,c,s⟩ := thin_club m.1 k l
  obtain ⟨D,b,g⟩ := club_of_steps m k w (d.steps_in c.mem seat)
    (fun x i => d.total c.mem c.sub (Omega.unbounded_iff.mpr c.unbounded) w i (s x i) seat)
    (fun _ _ _ _ v => (pair_filterPairs.mp v).2.1)
  have sub : D ⊆ C := by
    intro z p
    apply ((Omega.closed_iff c.mem).mpr c).2.2 z (b.sub p) (g _ p).1
    intro x v
    obtain ⟨_,_,_,q,t,r⟩ := (g _ p).2 _ v
    obtain ⟨_,_,⟨a,i,j,h⟩,_⟩ := pair_filterPairs.mp r
    exact ⟨_,(d.ordinal.mem (b.sub p)).mem_trans i q,
      (d.ordinal.mem (c.sub h)).mem_trans t j,h⟩
  refine ⟨_,b,?_⟩
  intro z p u h
  have o := d.ordinal.mem (b.sub p)
  obtain ⟨x,j,v⟩ := finite_top o (g _ p).1 (f := fun i : Fin u.length => (u.get i).val)
    (fun i => (mem_inter.mp (h _ (List.get_mem ..))).2)
  obtain ⟨a₀,a,_,i,t,r⟩ := (g _ p).2 _ j
  obtain ⟨_,_,_,q⟩ := pair_filterPairs.mp r
  have e : ∀ y ∈ u, y.val ∈ C ∩ a₀ := by
    intro y f
    obtain ⟨j,l,rfl⟩ := List.mem_iff_getElem.mp f
    exact mem_inter.mpr ⟨sub (mem_inter.mp (h _ (List.getElem_mem l))).1,
      (o.mem a).mem_trans (v ⟨j,l⟩) t⟩
  obtain ⟨_,f,p'⟩ := q _ (position m.1 k u) (fits_iff.mpr e)
  exact Safe.raise o (d.gate_iff.mp (pair_filterPairs.mp p').2) (o.mem_trans f i)

theorem Shelters.bounds (h : Shelters M K Y seat C) (v : Increasing x₁)
    (r : ∀ i, (x₁ i).val ∈ C) : Bounds M K Y seat x₁ := by
  intro n
  apply h _ (r n)
  intro y i
  obtain ⟨j,a,e⟩ := List.mem_iff_getElem.mp i
  simp [prefixAt] at a e
  subst y
  exact mem_inter.mpr ⟨r j,v j n a⟩

end
end CanonicalContinuum.OwnMoves
