import Continuum.BinaryOrder
namespace CanonicalContinuum.Binary
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing
open CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ : UniversalDet.Ord} {ι : Type} {seat : Seat}
variable {x₁ x₂ : Play (Letter X)}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
local notation "V₁" => extension M G
open UniversalDet.OrdinalDefinition UniversalDet.Foundations.Levy
variable {C Q Z₁ Z₂ H₁ H₂ c d f h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}
open CanonicalContinuum.Referee
variable {v q l m₁ b₁ p₁ : Z}

open UniversalDet.Columns UniversalDet.Search.Code.Collapse CanonicalContinuum.Matrix
variable {g ε₀ a b c p : Z} {ε τ : UniversalDet.Ord}
local notation "E₀" => ε.toZFSet
local notation "𝟚" => natZ 2
local notation "P₀" => conditions M Γ E₀
local notation "R₀" => reverse P₀
variable (w : Ready M γ ε)


theorem larger (m : ModelsZF M) (k : Γ ∈ M) (lim : Order.IsSuccLimit γ) (x' : x ∈ M)
    (s : SmallDomain M γ (p : Set Z)) : SmallDomain M γ ((insert x p : Z) : Set Z) := by
  obtain ⟨α,d,F,f,u,c⟩ := s
  have a := m.trans _ k (Ordinal.toZFSet_mem_toZFSet_iff.mpr d)
  have e : UniqueValues (takeBelow α.toZFSet F) := fun {_ _ _} r t => u (take_pair.mp r).1 (take_pair.mp t).1
  have h : α.toZFSet ∉ Columns.args (takeBelow α.toZFSet F) := by
    rintro ⟨_,t⟩
    exact (lt_irrefl α) (Ordinal.toZFSet_mem_toZFSet_iff.mp (take_pair.mp t).2)
  refine ⟨α+1,lim.succ_lt d,_,m.adjoin (m.ordered a x') (take_mem m a f),adjoin_unique e h,?_⟩
  intro y b
  have v := Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_succ α)
  rcases mem_insert_iff.mp b with rfl|t
  · exact ⟨_,v,mem_insert _ _⟩
  obtain ⟨i,j,r⟩ := c _ t
  exact ⟨_,(isOrdinal_toZFSet (α+1)).mem_trans j v,mem_insert_of_mem _ (take_pair.mpr ⟨r,j⟩)⟩

include w

theorem add (h : p ∈ P₀) (a : i ∈ Γ) (b : j ∈ E₀) (c : z ∈ 𝟚) (u : pair i j ∉ Columns.args p) :
    insert (pair (pair i j) z) p ∈ P₀ := by
  obtain ⟨d,k,r,s⟩ := member.mp h
  have m := w.model
  have e := m.ordered (m.ordered (m.trans _ w.row a) (m.trans _ w.height b))
    (m.trans _ (natZ_mem m 2) c)
  refine member.mpr ⟨m.adjoin e d,?_,adjoin_unique r u,larger m w.row w.limit e s⟩
  intro y v
  rcases mem_insert_iff.mp v with rfl|l
  · exact pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨a,b⟩,c⟩
  exact k l

theorem unused (h : p ∈ P₀) : ∃ i ∈ Γ, ∀ j ∈ E₀, pair i j ∉ Columns.args p := by
  by_contra! nh
  have m := w.model
  obtain ⟨d,_,_,s⟩ := member.mp h
  obtain ⟨α,l,F,f,u,c⟩ := domain_small m w.row d s
  have a := m.trans _ w.row (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)
  apply w.cardinal.2 α l
  apply Columns.total m a w.row ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr
    (Ordinal.omega0_pos.trans w.infinite)⟩ (Approx.projection_internal m a w.row f) (projection_uv u)
  intro i k
  obtain ⟨b,e,j⟩ := nh i k
  obtain ⟨x,t,r⟩ := c _ j
  have y := m.trans _ w.height e
  exact ⟨x,t,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨t,k⟩,
    _,m.ordered (m.trans _ w.row k) y,r,b,y,rfl⟩⟩

theorem separate (h : p ∈ P₀) (l : x ∈ E₀) (r : y ∈ E₀) (n : x ≠ y) :
    ∃ q ∈ P₀, p ⊆ q ∧ ∃ i ∈ Γ, pair (pair i x) (natZ 0) ∈ q ∧ pair (pair i y) (natZ 1) ∈ q := by
  obtain ⟨i,a,t⟩ := unused w h
  have j := add w h a l (natZ_lt.mpr (show 0 < 2 by decide)) (t _ l)
  have e : pair i y ∉ Columns.args (insert (pair (pair i x) (natZ 0)) p) := by
    rintro ⟨z,b⟩
    rcases mem_insert_iff.mp b with eq|k
    · exact n (pair_inj.mp (pair_inj.mp eq).1).2.symm
    exact t _ r ⟨_,k⟩
  exact ⟨_,add w j a r (natZ_lt.mpr (show 1 < 2 by decide)) e,
    fun _ k => mem_insert_of_mem _ (mem_insert_of_mem _ k),i,a,
    mem_insert_of_mem _ (mem_insert _ _),mem_insert _ _⟩

end
end CanonicalContinuum.Binary
