import V3Invariant.CC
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

theorem level (m : ModelsZFC M) (k : Omega.Big M κ) : Rows.Level M κ :=
  ⟨k.uncountable,k.card,k.reg,fun _ l=>Coding.history m (k.low m.1 l)⟩

theorem control (m : ModelsZFC M) (cnt : (M : Set Z).Countable) (k : Omega.Big M κ) :
    Control M P₀ R₁ κ :=
  ⟨levy_order m.1 k.card.1,cnt,k.card.1,(k.limit m.1).pos,
    Coding.history m k.card.1,chain m k⟩

theorem collapsed (m : ModelsZFC M) (cnt : (M : Set Z).Countable) (k : Omega.Big M κ)
    (g : Generic M P₀ R₁ G) : Next (extension M G) Ω₀ κ := by
  have c := control m cnt k
  have d := c.base.zf g
  refine ⟨c.base.ground g k.card.1,
    fun t=>t.contra d (c.cardinal le_rfl (level m k) g) k.uncountable,?_⟩
  intro δ l
  refine column_lists m.1 k.card.1 (show 0 ≤ δ from bot_le) l ?_
  have e : band 0 κ = levy κ := by
    ext x
    rw [band,mem_sep]
    refine ⟨And.left,fun h=>⟨h,fun z _ u=>?_⟩⟩
    obtain ⟨_,_,a,k,_⟩ := mem_prod.mp u
    simp at k
  rw [e]
  exact g

theorem first (m : ModelsZF M) (n : Next M Ω₀ κ) : OmegaOne M Λ := by
  refine ⟨n.mem,isOrdinal_toZFSet _,?_,?_⟩
  · intro h
    rcases (TA.small_iff.mp h).2.2 with e|⟨F,f,t,u⟩
    · exact e ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr (n.above m m.omega_mem),rfl⟩
    exact n.large ⟨F,f,isFunc_unique t,u⟩
  intro x hx
  have b := m.trans _ n.mem hx
  refine TA.small_iff.mpr ⟨b,fun _ i=>(isOrdinal_toZFSet _).mem_trans i hx,?_⟩
  by_cases e : x.Nonempty
  · obtain ⟨δ,l,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    obtain ⟨F,f,t,u⟩ := n.small _ l
    exact Or.inr (UniversalDet.Columns.total m m.omega_mem b e f t u)
  exact Or.inl (fun ⟨_,y,_⟩=>e ⟨_,y⟩)

theorem select (m : ModelsZFC M) (k : Λ ∈ M) (a : A ∈ M)
    (r : R ∈ M) (s : R ⊆ prod Λ A)
    (e : ∀ x ∈ Λ, ∃ y, pair x y ∈ R) : ∃ F ∈ M, IsFunc Λ A F ∧ F ⊆ R := by
  have u : (κ+1).toZFSet ∈ M := by rw [Ordinal.toZFSet_add_one]; exact m.1.adjoin k k
  exact short_choice m.1 u (fun _ l=>Coding.history m (Limit.Packing.low m.1 u l))
    _ (Order.lt_succ κ) _ a _ r s e

theorem dominate (m : ModelsZFC M) (k : Omega.Big M κ) (c : Control M P R κ)
    (g : Generic M P R G) (t : T ∈ extension M G) (v : IsFunc Λ Λ T) :
    ∃ F ∈ M, IsFunc Λ Λ F ∧ ∀ x ∈ Λ, ∀ y z, pair x y ∈ T → pair x z ∈ F → y ∈ z := by
  have i := k.card.1
  obtain ⟨U,u,w,d⟩ := Limit.decisions c.base c.count g i i t (isFunc_unique v)
  obtain ⟨F,f,a,b⟩ := select m i i (bounds_mem m.1 i i c.base.order.conditions u)
      (by unfold ChainCondition.bounds filterPairs; exact sep_subset) (by
    intro x hx
    obtain ⟨y,j,o⟩ := c.one le_rfl (level m k) u w i hx
    exact ⟨y,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hx,j⟩,o⟩⟩)
  refine ⟨F,f,a,?_⟩
  intro x hx y z e q
  have h := (pair_mem_prod.mp (v.1 e)).2
  obtain ⟨p,l,r⟩ := d _ hx _ h e
  exact (pair_filterPairs.mp (b q)).2 _ h _ l r

end FiniteSupport
end
end V3Invariant
