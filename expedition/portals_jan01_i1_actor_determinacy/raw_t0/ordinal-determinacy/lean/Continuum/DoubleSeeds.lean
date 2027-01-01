import Continuum.ReflectSeeds
namespace CanonicalContinuum.Seeds
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration
open UniversalDet.Search.Code UniversalDet.Search.Code.Small UniversalDet.Successor
variable {M D V W B F T U P R Q A C I S X Y x f g h i j t : Z}
variable {η α β δ ρ : UniversalDet.Ord}
variable {ι : Type} {κ : Type*}
local notation "E" => η.toZFSet
open CanonicalContinuum.Algebras CanonicalContinuum.Referee
open UniversalDet.Limit.Packing UniversalDet.Foundations
variable {d : Bool} {K y L : Z}
local notation "Λ" => α.toZFSet
open CanonicalContinuum.Positions
open UniversalDet.Foundations.Tower
variable {s : OrdinaryTower M δ}
local notation "F₀" => Long.lists M Λ E
local notation "C₀" => trace M Λ
namespace Point
variable (p : Point M α δ s)
include p
variable {n : ℕ} {H : (Fin n → Z) → Z → Prop} {v : Fin n → Z}

omit p in
def Occurs (s : OrdinaryTower M δ) (H : (Fin n → Z) → Z → Prop) (v : Fin n → Z) (X : Z) :=
  ∃ k, H ((s.images k).map ∘ v) (imageSupport (s.images k).map X)

theorem realize (e : LocalCode H) (hv : InModel M v) (x : X ∈ M) (lt : X.rank < δ) :
    ∃ A ∈ M, A ⊆ CountableIn M X ∧ ∀ D ∈ M, D ⊆ X → (Meets M D A ↔ Occurs s H v D) := by
  obtain ⟨A,a,l,_,t⟩ := coded_region p.model.1 e hv (countable_in p.model.1 x)
  refine ⟨_,a,l,fun D d b => ?_⟩
  have k := (rank_mono b).trans_lt lt
  exact (stationary_seed p.model p.limit s d k a).trans
    (exists_congr fun i => t _ _ (sub_seed p.model.1 s x d b k i))

theorem reflect (r : Reflects M Λ) (x : X ∈ M) (b : Λ ⊆ X) (lt : X.rank < δ)
    (e : LocalCode H) (hv : InModel M v) (k : Occurs s H v X)
    {m : ℕ} {G : (Fin m → Z) → Z → Prop} {w : Fin m → Z}
    (g : LocalCode G) (hw : InModel M w) (l : Occurs s G w X) :
    ∃ D ∈ M, Λ ⊆ D ∧ D ⊆ X ∧ (∃ f ∈ M, Onto Λ D f) ∧ Occurs s H v D ∧ Occurs s G w D := by
  obtain ⟨A,a,h,φ⟩ := p.realize e hv x lt
  obtain ⟨B,c,t,ψ⟩ := p.realize g hw x lt
  obtain ⟨D,d,u,z,q,f,y⟩ := r X x b _ a h ((φ _ x (fun _ i => i)).mpr k)
    _ c t ((ψ _ x (fun _ i => i)).mpr l)
  exact ⟨D,d,u,z,q,(φ _ d z).mp f,(ψ _ d z).mp y⟩

end Point
end
end CanonicalContinuum.Seeds
