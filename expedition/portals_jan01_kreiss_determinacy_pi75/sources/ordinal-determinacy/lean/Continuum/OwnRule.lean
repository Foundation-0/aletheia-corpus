import Continuum.OwnSecond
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
variable {D₁ : Z → Z → Prop}

theorem SmallAt.transfer (m : ModelsZF M) (small : SmallAt M K T) (k : K ∈ M)
    (t : T ∈ M) (a : Y ∈ M) (f : F ∈ M) (u : UniqueValues F)
    (h : ∀ y ∈ Y, ∃ i ∈ T, pair i y ∈ F) : SmallAt M K Y := by
  intro G g w
  let L := filterPairs (prod T K) fun i z => ∃ y ∈ Y, pair i y ∈ F ∧ pair y z ∈ G
  let c := fun i : Fin 3 => some (some (some i))
  have e : Expressible (fun _ (v : Three (Fin 3) → Z) =>
      ∃ y ∈ v (c 0), pair (v (some none)) y ∈ v (c 1) ∧ pair y (v none) ∈ v (c 2)) := by
    firstOrder
  have l : L ∈ M := Long.filter_in m (m.product t k) e (i := ![Y,F,G])
    (by intro i; fin_cases i; exact a; exact f; exact g) (fun _ _ _ => Iff.rfl)
  have j : UniqueValues L := by
    intro x y z p q
    obtain ⟨_,_,_,i,b⟩ := pair_filterPairs.mp p
    obtain ⟨_,_,_,r,s⟩ := pair_filterPairs.mp q
    obtain rfl := u i r
    exact w b s
  obtain ⟨z,i,v⟩ := small _ l j
  refine ⟨_,i,?_⟩
  intro y p x b o
  obtain ⟨_,d,r⟩ := h y p
  exact v _ d _ b (pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨d,b⟩,_,p,r,o⟩)

def Rule (M : Z) (D : Z → Z → Prop) :=
  Pred M IsOrdinal (fun v : Env (Option Unit) => D (v none) (v (some ())))

theorem single_rule (m : ModelsZF M) (h : Def M (Params {t}) x) :
    ∃ D, Rule M D ∧ ∀ y ∈ M, D t y ↔ y = x := by
  classical
  obtain ⟨_,n,φ,v,l,p,q⟩ := def_iff.mp h
  let f : Option (Fin n) → Option Unit ⊕ Fin n :=
    fun i => i.elim (.inl (some ())) fun j => if v j = t then .inl none else .inr j
  let u : Env (Fin n) := fun j => if v j = t then ∅ else v j
  have r (j) : Def M IsOrdinal (u j) := by
    unfold u
    split
    · exact Def.empty m
    rename_i e
    exact parameter (l _) ((p j).resolve_right (mt mem_singleton.mp e))
  let S : Z → Z → Prop := fun a b =>
    Holds M φ (Sum.elim (bindVar a (fun _ : Unit => b)) u ∘ f)
  refine ⟨S,?_,?_⟩
  · apply (((Pred.pure φ).relabel f).fixMany r).change
    intro w _
    have e : bindVar (w none) (fun _ : Unit => w (some ())) = w := by
      funext i; rcases i with _|⟨⟩ <;> rfl
    unfold S
    rw [e]
  intro y i
  have e : Sum.elim (bindVar t (fun _ : Unit => y)) u ∘ f = bindVar y v := by
    funext j
    rcases j with _|j
    · rfl
    by_cases a : v j = t <;> simp [f,u,a,bindVar]
  unfold S
  rw [e]
  exact q y i

end
end CanonicalContinuum.OwnMoves
