import Continuum.OwnAnswers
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

theorem finite_top (o : K.IsOrdinal) (a : Limit.NoLast K)
    {f : ι → Z} [Finite ι] (h : ∀ i, f i ∈ K) : ∃ z ∈ K, ∀ i, f i ∈ z := by
  classical
  let _ := Fintype.ofFinite ι
  have t (s : Finset ι) : ∃ z ∈ K, ∀ i ∈ s, f i ∈ z := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨_,v,_⟩ := a.1
      exact ⟨_,v,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨x,k,l⟩ := ih
      rcases (o.mem (h i)).mem_trichotomous (o.mem k) with u|u|u
      · exact ⟨_,k,fun j r => (Finset.mem_insert.mp r).elim (fun e => e.symm ▸ u) (l j)⟩
      · obtain ⟨_,b,p⟩ := a.2 _ k
        refine ⟨_,b,?_⟩
        intro j r
        rcases Finset.mem_insert.mp r with rfl|r
        · rwa [u]
        exact (o.mem b).mem_trans (l _ r) p
      obtain ⟨_,b,p⟩ := a.2 _ (h i)
      refine ⟨_,b,?_⟩
      intro j r
      rcases Finset.mem_insert.mp r with rfl|r
      · exact p
      exact (o.mem b).mem_trans ((o.mem (h i)).mem_trans (l _ r) u) p
  obtain ⟨_,k,l⟩ := t Finset.univ
  exact ⟨_,k,fun i => l _ (Finset.mem_univ i)⟩

def sample (a : Letter K) (b : List (Letter K)) (i : Option (Fin b.length)) : Letter K :=
  i.elim a b.get

theorem samples (a : Letter K) (e : ∀ i < n, turn i ≠ seat → x₁ i ∈ b₀) :
    ∃ f : Fin n → Option (Fin b₀.length), ∀ i < n, turn i ≠ seat →
      pair (natZ i) (x₁ i).val ∈ posZ (List.ofFn fun j => sample a b₀ (f j)) := by
  have u (i : Fin n) : ∃ r, turn i.val ≠ seat → sample a b₀ r = x₁ i.val := by
    by_cases k : turn i.val ≠ seat
    · obtain ⟨j,l,v⟩ := List.mem_iff_getElem.mp (e _ i.isLt k)
      exact ⟨some ⟨j,l⟩,fun _ => v⟩
    exact ⟨none,fun h => (k h).elim⟩
  choose f h using u
  refine ⟨f,?_⟩
  intro i l r
  apply (posZ_iff _ _ _).mpr
  refine ⟨by simpa using l,?_⟩
  rw [List.getElem_ofFn]
  exact congrArg Subtype.val (h ⟨_,l⟩ r).symm

def Secures (M K Y : Z) (seat : Seat) (b : List (Letter K)) (n : ℕ) (z : Z) :=
  ∀ σ : Strategy (Letter K), strategyZ σ ∈ Y →
    ∀ x : Play (Letter K), playZ x ∈ M → Follows seat σ x → turn n = seat →
      (∀ i < n, turn i ≠ seat → x i ∈ b) → (x n).val ∈ z

theorem Family.secure (d : Family M K Y) (seat : Seat) (n : ℕ) (b : List (Letter K)) :
    ∃ z ∈ K, Secures M K Y seat b n z := by
  obtain ⟨x,h,_⟩ := d.limit.1
  let a : Letter K := ⟨_,h⟩
  have e (f : Fin n → Option (Fin b.length)) :=
    d.one_bound seat n (List.ofFn fun j => sample a b (f j))
  choose t l k using e
  obtain ⟨_,i,j⟩ := finite_top d.ordinal d.limit l
  refine ⟨_,i,?_⟩
  intro σ v p q r w u
  obtain ⟨f,s⟩ := samples a u
  exact (d.ordinal.mem i).mem_trans (k f σ v p q r w s) (j f)

end
end CanonicalContinuum.OwnMoves
