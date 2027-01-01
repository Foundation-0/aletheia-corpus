import Continuum.OwnOmit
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

theorem endless (o : K.IsOrdinal) (t : X ⊆ K) (h : Set.Infinite (X : Set Z)) :
    ∃ z, (z ∈ K ∨ z = K) ∧ (X ∩ z).Nonempty ∧ ∀ x ∈ X ∩ z, ∃ y ∈ X ∩ z, x ∈ y := by
  have a : X ∩ K = X :=
    ZFSet.ext fun _ => mem_inter.trans ⟨And.left,fun j => ⟨j,t j⟩⟩
  obtain ⟨z,⟨k,i⟩,l⟩ := mem_wf.has_min
    {z | (z ∈ K ∨ z = K) ∧ Set.Infinite ((X ∩ z : Z) : Set Z)}
    ⟨K,.inr rfl,by rwa [a]⟩
  obtain ⟨x,p⟩ := Set.Infinite.nonempty i
  refine ⟨z,k,⟨x,p⟩,?_⟩
  intro y j
  by_contra g
  have b := t (mem_inter.mp j).1
  have q : Set.Finite ((X ∩ y : Z) : Set Z) := by
    by_contra v
    exact l _ ⟨.inl b,v⟩ (mem_inter.mp j).2
  apply i
  apply (q.insert y).subset
  intro w e
  have f := (mem_inter.mp e).1
  rcases (o.mem (t f)).mem_trichotomous (o.mem b) with d|d|d
  · exact .inr (mem_inter.mpr ⟨f,d⟩)
  · exact .inl d
  exact (g ⟨w,e,d⟩).elim

theorem grows (o : K.IsOrdinal) (h : ∀ n, (x₁ n).val ∈ (x₁ (n+1)).val) :
    Increasing x₁ := by
  intro i j g
  induction j with
  | zero => omega
  | succ j ih =>
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ g) with l|l
    · exact (o.mem (x₁ (j+1)).property).mem_trans (ih l) (h j)
    exact l.symm ▸ h j

theorem extract_sequence (m : ModelsZFC M) (k : K ∈ M) (o : K.IsOrdinal)
    (a : X ∈ M) (t : X ⊆ K) (h : Set.Infinite (X : Set Z)) :
    ∃ x : Play (Letter K), playZ x ∈ M ∧ Increasing x ∧ ∀ i, (x i).val ∈ X := by
  obtain ⟨z,r,⟨x,p⟩,e⟩ := endless o t h
  have b : z ∈ M := r.elim (fun j => m.1.trans _ k j) (fun j => j.symm ▸ k)
  have i := m.1.intersection a b
  let R := filterPairs (prod (X ∩ z) (X ∩ z)) fun u v => u ∈ v
  have d : Expressible (fun _ (v : Three (Fin 1) → Z) => v (some none) ∈ v none) := by
    firstOrder
  have g : R ∈ M := Long.filter_in m.1 (m.1.product i i) d (i := fun _ => K)
    (fun _ => k) (fun _ _ _ => Iff.rfl)
  have u (y) (j : y ∈ X ∩ z) : ∃ w ∈ X ∩ z, pair y w ∈ R := by
    obtain ⟨_,v,l⟩ := e _ j
    exact ⟨_,v,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨j,v⟩,l⟩⟩
  obtain ⟨y,j,_,v⟩ := dc_zfc m _ i _ g u ⟨x,p⟩
  let f : Play (Letter K) := fun n => ⟨_,t (mem_inter.mp (y n).property).1⟩
  exact ⟨f,j,grows o (fun n => (pair_filterPairs.mp (v n)).2),
    fun n => (mem_inter.mp (y n).property).1⟩

end
end CanonicalContinuum.OwnMoves
