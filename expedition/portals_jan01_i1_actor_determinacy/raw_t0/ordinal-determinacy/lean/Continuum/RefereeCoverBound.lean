import Continuum.RefereeBoundedStep
namespace CanonicalContinuum.RefereePlay
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open CanonicalContinuum.Obstruction CanonicalContinuum.OwnMoves UniversalDet.ClubGame
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u v : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type}
variable {n l h : ℕ} {x₁ x₂ : Play (Letter K)} {f g : ℕ → Z}
variable {w : Weak.Program M K}
local notation "Λ" => κ.toZFSet
local notation "Δ" => δ.toZFSet
local notation "w₀" => omegaZ
local notation "o₀" => natZ 0
local notation "H₀" => Positions M K
local notation "V₀" => Positions M B
local notation "b₀" => w.state
local notation "r₀" => w.rule
local notation "game" => OwnMoves.payoff
open UniversalDet.Search.Code.Collapse
local notation "Γ" => γ.toZFSet
local notation "𝟚" => natZ 2
local notation "St" => strings M K

theorem extend_map (m : ModelsZF W) (k : K ∈ W) (a : A ∈ W) (h : A ⊆ K)
    (i : F ∈ W) (f : IsFunc A K F) : ∃ G ∈ W, IsFunc K K G ∧ F ⊆ G := by
  let G := filterPairs (prod K K) fun x y => pair x y ∈ F ∨ (x ∉ A ∧ x = y)
  have e : Expressible (fun _ (w : Three (Fin 2) → Z) =>
    pair (w (some none)) (w none) ∈ w (some (some (some 0))) ∨
    (w (some none) ∉ w (some (some (some 1))) ∧ w (some none) = w none)) := by firstOrder
  have j : G ∈ W := Long.filter_in m (m.product k k) e (i := ![F,A])
    (by intro n; fin_cases n; exact i; exact a) (fun _ _ _ => Iff.rfl)
  have s : F ⊆ G := by
    intro p b
    obtain ⟨_,u,_,v,rfl⟩ := mem_prod.mp (f.1 b)
    exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨h u,v⟩,.inl b⟩
  refine ⟨_,j,⟨sep_subset,?_⟩,s⟩
  intro x t
  by_cases q : x ∈ A
  · obtain ⟨_,p,w⟩ := (f.2 _ q)
    exact ⟨_,s p,fun _ l => w _ ((pair_filterPairs.mp l).2.resolve_right (fun r => r.1 q))⟩
  refine ⟨x,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨t,t⟩,.inr ⟨q,rfl⟩⟩,?_⟩
  intro y l
  exact (((pair_filterPairs.mp l).2.resolve_left
    (fun u => q (pair_mem_prod.mp (f.1 u)).1)).2).symm

theorem cover_regular (d : ModelsZFC D) (b : Omega.Big D κ) (m : ModelsZF W)
    (p : D ⊆ W) (v : CoversMaps D W κ) : RegularBound W κ := by
  intro α l F i f
  have k := b.card.1
  have a := low d.1 k l
  obtain ⟨_,j,g,s⟩ := extend_map m (p k) (p a) (sub l.le) i f
  obtain ⟨H,h,u,t⟩ := v _ j g
  let R := filterPairs (prod α.toZFSet Λ) fun x z => ∀ y ∈ Λ, pair x y ∈ H → y ∈ z
  have e : Expressible (fun _ (v : Three (Fin 2) → Z) =>
      ∀ y ∈ v (some (some (some 0))),
        pair (v (some none)) y ∈ v (some (some (some 1))) → y ∈ v none) := by firstOrder
  have r : R ∈ D := Long.filter_in d.1 (d.1.product a k) e (i := ![Λ,H])
    (by intro n; fin_cases n; exact k; exact h) (fun _ _ _ => Iff.rfl)
  have hit (x) (j : x ∈ α.toZFSet) : ∃ z ∈ Λ, pair x z ∈ R := by
    obtain ⟨_,q,y⟩ := narrow_slots d.1 b t (sub l.le j)
    exact ⟨_,q,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨j,q⟩,y⟩⟩
  obtain ⟨_,w,c,n⟩ := Omega.select d a k r hit
  obtain ⟨β,j,o⟩ := b.reg _ l _ w c
  refine ⟨_,j,?_⟩
  intro x z y q
  obtain ⟨_,t,_⟩ := c.2 x z
  have yb := (pair_filterPairs.mp (n t)).2 y (pair_mem_prod.mp (f.1 q)).2 (u (s q))
  exact (isOrdinal_toZFSet β).isTransitive _ (o x z _ t yb)

theorem cover_big (d : ModelsZFC D) (b : Omega.Big D κ) (m : ModelsZF W)
    (p : D ⊆ W) (v : CoversMaps D W κ) : Omega.Big W κ := by
  have r := cover_regular d b m p v
  refine ⟨⟨p b.card.1,?_⟩,b.uncountable,r⟩
  rintro α h ⟨_,a,f,u⟩
  obtain ⟨_,i,g⟩ := r _ h _ a f
  obtain ⟨_,j,t⟩ := u _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr ((b.limit d.1).succ_lt i))
  exact mem_irrefl _ (g _ j _ t (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_succ _)))

end
end CanonicalContinuum.RefereePlay
