import V3Invariant.Column
namespace V3Invariant
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Search.Code.Small UniversalDet.Foundations
open UniversalDet.Foundations.Berkeley UniversalDet.Successor UniversalDet.Search.Code.Collapse
open CanonicalContinuum
noncomputable section
variable {M V X Y D A P R G H K W B C t p a x : Z} {κ δ η α β : UniversalDet.Ord}

open Foundation Descriptive
variable {T U Ω Θ α₀ : Z}

open CanonicalContinuum.Labels CanonicalContinuum.Definition
variable {ι τ : Type} {L S F Z₀ : Z} {φ : Form ι} {n : ℕ} {j : Z → Z}
open Boundary
variable {γ : UniversalDet.Ord} {Y₀ : Z}
variable {q u y z b i l : Z}

open Measure
variable {E R₀ F₀ : Z}
local notation "Λ" => κ.toZFSet
open TA
open CanonicalContinuum.Coding
variable {Z' : Z}
local notation "Δ" => δ.toZFSet

open Limit.Packing CanonicalContinuum.ChainCondition
open CanonicalContinuum.Referee CanonicalContinuum.Low
variable {r g Q E₀ : Z}
local notation "P₀" => levy κ
local notation "R₁" => reverse P₀
local notation "Ω₀" => Ordinal.omega0
namespace FiniteSupport

def close (K T : Z) := K.sep fun α =>
  Limit.NoLast α ∧ ∀ x ∈ α, ∀ y ∈ K, pair x y ∈ T → y ∈ α

def rises (K T : Z) := filterPairs (prod K K) fun i j =>
  i ∈ j ∧ ∀ x ∈ i, ∀ y ∈ K, pair x y ∈ T → y ∈ j

theorem close_club (m : ModelsZFC M) (k : Omega.Big M κ)
    (t : T ∈ M) (u : UniqueValues T) : Omega.Club M κ (close Λ T) := by
  have i := k.card.1
  refine ⟨?_,sep_subset,?_,?_⟩
  · have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
        Limit.NoLast (v none) ∧ ∀ x ∈ v none, ∀ y ∈ v (some 0), pair x y ∈ v (some 1) →
          y ∈ v none) := by unfold Limit.NoLast; firstOrder
    exact e.sep m.1 i ![Λ,T] (by intro x; fin_cases x; exact i; exact t)
  · intro β h
    have r : rises Λ T ∈ M := by
      let g := fun i : Fin 2 => some (some (some i))
      have e : Expressible (fun _ (v : Forcing.Three (Fin 2) → Z) =>
        v (some none) ∈ v none ∧ ∀ x ∈ v (some none), ∀ y ∈ v (g 0),
          pair x y ∈ v (g 1) → y ∈ v none) := by firstOrder
      exact Long.filter_in m.1 (m.1.product i i) e (i:=![Λ,T])
        (by intro x; fin_cases x; exact i; exact t) (fun _ _ _=>Iff.rfl)
    have a : ∀ x ∈ Λ, ∃ y ∈ Λ, pair x y ∈ rises Λ T := by
      intro x x'
      obtain ⟨δ,l,rfl⟩ := Ordinal.mem_toZFSet_iff.mp x'
      have b := k.low m.1 l
      obtain ⟨γ,v,w⟩ := Low.image_bound m.1 k b ⟨_,l,Lists.idle m.1 b⟩ t u
      have e := Ordinal.toZFSet_mem_toZFSet_iff.mpr (max_lt ((k.limit m.1).succ_lt l) v)
      exact ⟨_,e,pair_filterPairs.mpr ⟨pair_mem_prod.mpr
        ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr l,e⟩,Ordinal.toZFSet_mem_toZFSet_iff.mpr
        ((Order.lt_succ _).trans_le (le_max_left _ _)),fun x a y b d=>
          Limit.Packing.sub (le_max_right _ _) (w _ a _ b d)⟩⟩
    obtain ⟨δ,l,o,b,e⟩ := Omega.walk m k r a (fun _ _ _ _ i=>(pair_filterPairs.mp i).2.1) h
    refine ⟨_,l,o,mem_sep.mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr l,
      (Limit.noLast_iff _).mpr b.1,?_⟩⟩
    intro x d y j f
    obtain ⟨z,_,p,g,v,q⟩ := e _ d
    exact (isOrdinal_toZFSet δ).mem_trans ((pair_filterPairs.mp q).2.2 _ v _ j f) g
  intro δ l o b
  refine mem_sep.mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr l,(Limit.noLast_iff _).mpr o,?_⟩
  intro x a y j f
  obtain ⟨α,e,rfl⟩ := Ordinal.mem_toZFSet_iff.mp a
  obtain ⟨γ,n,p,g⟩ := b _ e
  exact Limit.Packing.sub n.le ((mem_sep.mp g).2.2 _
    (Ordinal.toZFSet_mem_toZFSet_iff.mpr p) _ j f)

/-- Every club after the chain-condition forcing includes a ground club. -/
theorem pull (m : ModelsZFC M) (k : Omega.Big M κ) (c : Control M P R κ)
    (g : Generic M P R G) (h : Omega.Club (extension M G) κ C) :
    ∃ D, Omega.Club M κ D ∧ D ⊆ C := by
  have v := c.base.zfc g m.2
  have i := c.base.ground g k.card.1
  let E := filterPairs (prod Λ Λ) fun x y=>x ∈ y ∧ y ∈ C
  have e : E ∈ extension M G := by
    have d : Expressible (fun _ (v : Forcing.Three (Fin 1) → Z) =>
      v (some none) ∈ v none ∧ v none ∈ v (some (some (some 0)))) := by firstOrder
    exact Long.filter_in v.1 (v.1.product i i) d (i:=![C]) (by intro x; fin_cases x; exact h.mem) (fun _ _ _=>Iff.rfl)
  obtain ⟨T,t,u,y⟩ := select v i i e (by unfold E filterPairs; exact sep_subset) (by
    intro x x'
    obtain ⟨b,j,o,q⟩ := ((Omega.closed_iff h.mem).mpr h).2.1 x x'
    exact ⟨b,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨x',j⟩,o,q⟩⟩)
  obtain ⟨F,f,z,n⟩ := dominate m k c g t u
  refine ⟨_,close_club m k f (isFunc_unique z),?_⟩
  intro x p
  obtain ⟨s,a,b⟩ := mem_sep.mp p
  apply ((Omega.closed_iff h.mem).mpr h).2.2 _ s a
  intro r d
  have r' := (isOrdinal_toZFSet κ).mem_trans d s
  obtain ⟨j,q,_⟩ := u.2 _ r'
  obtain ⟨l,e,_⟩ := z.2 _ r'
  have o := b _ d _ (pair_mem_prod.mp (z.1 e)).2 e
  exact ⟨_,((isOrdinal_toZFSet κ).mem s).mem_trans (n _ r' _ _ q e) o,(pair_filterPairs.mp (y q)).2⟩

end FiniteSupport
end
end V3Invariant
