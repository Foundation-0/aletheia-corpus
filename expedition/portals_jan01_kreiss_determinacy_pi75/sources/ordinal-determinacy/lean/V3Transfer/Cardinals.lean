import V3Transfer.FirstSize
namespace V3Transfer
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Search.Code.Small UniversalDet.Limit.Packing
open UniversalDet.Measure UniversalDet.TA UniversalDet.Companion
open CanonicalContinuum CanonicalContinuum.Coding CanonicalContinuum.Matrix
open CanonicalContinuum.Collapse
open UniversalDet.Boundary
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {Ω : Cardinal.{0}}
local notation "Λ" => κ.toZFSet
local notation "Ω₀" => Ordinal.omega0
variable {Z₁ Z₂ Z₃ Z₄ : Z}
open UniversalDet.MitchellChoice.Descent

theorem cardinals_above (o : Base M P R) (g : Generic M P R G) (w : Ω₀ < κ)
    (l : Short M κ P) (i : κ ≤ δ) : CardinalIn M δ ↔ CardinalIn (extension M G) δ := by
  constructor
  · intro c
    refine ⟨o.ground g c.1,?_⟩
    rintro α a ⟨F,f,q,r⟩
    exact no_short c (short_back o g (longer l i) c.1 (w.trans_le i) c.1 ⟨_,a,F,f,q,r⟩)
  intro c
  refine ⟨Successor.old_ordinal o c.1,?_⟩
  rintro α a ⟨F,f,q⟩
  exact c.2 _ a ⟨_,o.ground g f,q⟩

theorem same_cardinal
    (a : Size M X α) (b : Size M X β) : α = β := by
  rcases lt_trichotomy α β with l | l | l
  · exact (b.least α l a.cover).elim
  · exact l
  exact (a.least β l b.cover).elim

theorem power_iff (d₀ : Secure M V κ) : Size M (powers M Λ) δ ↔ Size V (powers V Λ) δ := by
  refine ⟨d₀.power _,?_⟩
  intro t
  have c := d₀.corr
  obtain ⟨γ,p⟩ := size_exists c.src (c.src.1.power _ c.mem) ⟨_,empty_space c.src.1 _⟩
  have w := same_cardinal (d₀.power _ p) t
  exact w ▸ p

theorem rank_pair_bound (b : Order.IsSuccLimit γ) (x : X.rank < γ) (y : Y.rank < γ) :
    (pair X Y).rank < γ := by
  rw [pair,rank_pair,rank_pair,rank_singleton]
  exact max_lt (b.succ_lt (b.succ_lt x)) (b.succ_lt (max_lt (b.succ_lt x) (b.succ_lt y)))

theorem rank_product_bound (b : Order.IsSuccLimit γ) (x : X.rank < γ) (y : Y.rank < γ) :
    (prod X Y).rank < γ := by
  let α := max X.rank Y.rank
  have h : α < γ := max_lt x y
  refine lt_of_le_of_lt (rank_le_iff.mpr ?_) (b.succ_lt (b.succ_lt h))
  intro z w
  obtain ⟨i,j,k,l,rfl⟩ := mem_prod.mp w
  have a : i.rank < α := (rank_lt_of_mem j).trans_le (le_max_left _ _)
  have d : k.rank < α := (rank_lt_of_mem l).trans_le (le_max_right _ _)
  rw [pair,rank_pair,rank_pair,rank_singleton]
  exact max_lt (Order.succ_lt_succ (Order.succ_lt_succ a)) (Order.succ_lt_succ
    (max_lt (Order.succ_lt_succ a) (Order.succ_lt_succ d)))

theorem small_family (m : ModelsZF M) (b : Omega.Big M γ) (r : PowerBound M γ)
    (l : κ < γ) (x : NormalFamily M Λ X) (n : X.Nonempty) :
    Short M γ X ∧ X ∈ rankIn M γ := by
  have h := b.low m l
  have e := m.power _ h
  have t := (small_ordinal m b.card.1 l).power m b.card.1 r h
  have y : X ⊆ powers M (powers M Λ) := fun _ i =>
    mem_powers.mpr ⟨(x.2 _ i).internal,(x.2 _ i).onAlgebra⟩
  have z : X ⊆ (Λ).powerset.powerset := fun _ i =>
    mem_powerset.mpr (fun _ k => mem_powerset.mpr ((x.2 _ i).toIsMeasure.parts k).2)
  refine ⟨(t.power m b.card.1 r e).sub m (m.power _ e) x.1 n y,rankIn_iff.mpr ⟨x.1,?_⟩⟩
  apply lt_of_le_of_lt (rank_mono z)
  rw [rank_powerset,rank_powerset,Ordinal.rank_toZFSet]
  exact (b.limit m).succ_lt ((b.limit m).succ_lt l)

theorem enumerations (m : ModelsZF M) (b : Omega.Big M γ) (r : PowerBound M γ)
    (l : κ < γ) (x : NormalFamily M Λ X) (n : X.Nonempty) (d : Size M X δ) :
    X ∈ rankIn M γ ∧ δ < γ ∧ ∀ F ∈ M, IsFunc δ.toZFSet X F → F ∈ rankIn M γ := by
  obtain ⟨⟨α,p,H,y,q,t⟩,w⟩ := small_family m b r l x n
  have j := lt_of_le_of_lt (le_of_not_gt (fun k => d.least _ k ⟨_,y,isFunc_unique q,t⟩)) p
  refine ⟨w,j,?_⟩
  intro F h g
  exact rankIn_iff.mpr ⟨h,(rank_mono g.1).trans_lt
    (rank_product_bound (b.limit m) (by rwa [Ordinal.rank_toZFSet]) (rankIn_iff.mp w).2)⟩

end
end V3Transfer
