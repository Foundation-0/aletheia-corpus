import Continuum.LocalSyntax
namespace CanonicalContinuum.Gap
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

variable {κ η θ : UniversalDet.Ord}
local notation "V₁" => extension M G
open UniversalDet.Limit.Packing
local notation "Λ" => κ.toZFSet
open UniversalDet.Foundations
variable {f₁ f₂ : Z → Z}

def Represents (I X F R : Z) :=
  (∀ z ∈ R, ∃ i ∈ I, ∃ j ∈ I, z = pair i j) ∧
  ∀ i ∈ I, ∀ j ∈ I, pair i j ∈ R ↔
    ∃ x ∈ X, ∃ y ∈ X, pair i x ∈ F ∧ pair j y ∈ F ∧ y ∈ x

def Member (V L D U x : Z) :=
  ∃ I ∈ V, ∃ X ∈ V, ∃ F ∈ V, ∃ R ∈ V,
    Listing.OrdinalTest I ∧ x ∈ X ∧ (∀ a ∈ X, ∀ b ∈ a, b ∈ X) ∧
    Approx.Surjects I X F ∧ Represents I X F R ∧ Tests V I L D U R

theorem represents_iff : Represents I X F R ↔ R = Hull.code V I X F := by
  have s' : Hull.code V I X F ⊆ prod I I := by unfold Hull.code Tower.relation; exact sep_subset
  constructor
  · rintro ⟨a',b'⟩
    ext z
    constructor
    · intro k'
      obtain ⟨i,u,j,w,rfl⟩ := a' _ k'
      exact Tower.relation_iff.mpr ⟨u,w,(b' _ u _ w).mp k'⟩
    intro k'
    obtain ⟨i,u,j,w,rfl⟩ := mem_prod.mp (s' k')
    exact (b' _ u _ w).mpr (Tower.relation_iff.mp k').2.2
  rintro rfl
  refine ⟨fun _ i' => mem_prod.mp (s' i'),?_⟩
  intro i u j w
  exact ⟨fun r' => (Tower.relation_iff.mp r').2.2,fun r' => Tower.relation_iff.mpr ⟨u,w,r'⟩⟩

theorem member_code {ι : Type} (l d u x : ι) : Expressible (fun V v =>
    Member V (v l) (v d) (v u) (v x)) := by
  unfold Member Listing.OrdinalTest Approx.Surjects Represents
  firstOrder

local notation "Z₁" => space M (prod δ.toZFSet δ.toZFSet)

theorem recognize (v : ModelsZFC V) (l : Omega.Big V κ) (r : Next V κ δ)
    (m : Context M V κ) (d : δ.toZFSet ∈ M)
    (ord : ∀ α : UniversalDet.Ord, α.toZFSet ∈ V → α.toZFSet ∈ M) (x : Z) :
    Member V Λ δ.toZFSet Z₁ x ↔ x ∈ M := by
  constructor
  · rintro ⟨I,a',X,_,F,_,R,h,o,i',t',f',b',c⟩
    have io := Listing.ordinal_iff.mp o
    have eq := io.toZFSet_rank_eq
    have k : I.rank.toZFSet ∈ M := ord _ (eq.symm ▸ a')
    have s' : R ⊆ prod I I := fun _ j => mem_prod.mpr (b'.1 _ j)
    have w : R ∈ M := (characterize v l r m d k h (by rwa [eq])).mpr (by
      rw [eq]; exact (tests_iff v.1.trans).mp c)
    rw [(represents_iff (V := V)).mp b'] at w
    obtain ⟨_,_,u⟩ := Lift.collapse m.base (eq ▸ k) w (Hull.trace_founded f'.1)
    exact m.base.1.trans _ u.target (Hull.decoded (fun _ p _ q => t' _ p _ q) f' u ▸ i')
  intro i'
  obtain ⟨X,a',b',t',_⟩ := Definition.hull m.base.1 i' m.base.1.trans i'
  have ne : X.Nonempty := ⟨x,b'⟩
  obtain ⟨α,h⟩ := Collapse.size_exists m.base a' ne
  obtain ⟨F,k',f',_⟩ := h.bijection m.base a' ne
  have c : Definable Hull.Trace := by intro β v i j; unfold Hull.Trace; firstOrder
  have j' : Hull.code M α.toZFSet X F ∈ M :=
    Tower.relation_mem m.base.1 c (v := ![X,F]) (by intro i; fin_cases i; exact a'; exact k') h.mem h.mem
  exact ⟨_,m.sub h.mem,X,m.sub a',F,m.sub k',_,m.sub j',Listing.ordinal_iff.mpr (isOrdinal_toZFSet _),
    b',fun _ p _ q => t' _ p q,f',(represents_iff (V := M)).mpr rfl,
    (tests_iff v.1.trans).mpr (check v l r m d h.mem j')⟩
end
end CanonicalContinuum.Gap
