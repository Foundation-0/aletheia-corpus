import Continuum.OwnEndless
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

def Avoids (M C : Z) := ∀ X ∈ HOD M, X ⊆ C → Set.Finite (X : Set Z)

theorem avoids (m : ModelsZFC M) (u : UniversalOD M) (k : Λ ∈ M)
    (l : Order.IsSuccLimit κ) (r : ¬ Omega.CofOmega M κ) :
    ∃ C, Omega.Club M κ C ∧ Avoids M C := by
  obtain ⟨_,a,e,t⟩ := TailGame.universal m.1 u
  obtain ⟨C,c,h⟩ := omits m k l r u (old_od m.1 k) (Parameters.hod_zf m.1)
    (fun _ p => (mem_sep.mp p).2.1) a e t
  refine ⟨C,c,?_⟩
  intro X b i
  by_contra g
  have j := Parameters.ordinal_hod m.1 k (isOrdinal_toZFSet _)
  obtain ⟨x,v,w,z⟩ := extract_sequence (Parameters.hod_zfc m.1) j (isOrdinal_toZFSet _) b
    (fun _ p => c.sub (i p)) g
  exact h x (HOD.od v).1 ((old_iff m.1).mpr ⟨v,w⟩) w (fun _ => i (z _))

theorem club_infinite (l : Order.IsSuccLimit κ) (c : Omega.Club M κ C) :
    Set.Infinite (C : Set Z) := by
  intro h
  let _ := h.fintype
  let f := Fintype.equivFin (C : Set Z)
  obtain ⟨z,a,p⟩ := finite_top (isOrdinal_toZFSet _) ((Limit.noLast_iff _).mpr l)
    (f := fun i => (f.symm i).val) (fun i => c.sub (f.symm i).property)
  obtain ⟨y,b,g,i⟩ := Omega.unbounded_iff.mpr c.unbounded z a
  have t := p (f ⟨y,i⟩)
  rw [f.symm_apply_apply] at t
  exact mem_irrefl _ (((isOrdinal_toZFSet κ).mem a).isTransitive _ t g)

def common (K Y : Z) := K.sep fun z => ∀ C ∈ Y, Omega.Closed K C → z ∈ C

theorem common_in (m : ModelsZF M) (k : Λ ∈ M) (a : OD M Y) :
    common Λ Y ∈ HOD M := by
  have t : Def M IsOrdinal Λ := parameter k (isOrdinal_toZFSet _)
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      v none ∈ v (some 0) ∧ ∀ C ∈ v (some 1), Omega.Closed (v (some 0)) C → v none ∈ C) := by
    unfold Omega.Closed Omega.Unbounded Limit.NoLast; firstOrder
  have b := Parameters.ordinal_hod m k (isOrdinal_toZFSet _)
  apply Parameters.join_hod m _ (fun _ p => (Parameters.hod_zf m).trans _ b (mem_sep.mp p).1)
  apply od_iff.mpr
  exact Def.subsets m t (fun _ j => (mem_sep.mp j).1) e ![Λ,Y]
    (by intro i; fin_cases i; exact t; exact od_iff.mp a) (by intro x i; rw [mem_sep]; rfl)

end
end CanonicalContinuum.OwnMoves
