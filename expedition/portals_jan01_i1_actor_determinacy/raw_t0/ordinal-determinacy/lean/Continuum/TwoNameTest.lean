import Continuum.ForcedWRP
namespace CanonicalContinuum.Reflection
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
open CanonicalContinuum.Seeds
variable {s : OrdinaryTower M δ} {e G H p q r u v z a b c L₁ J : Z}
local notation "Θ" => β.toZFSet
local notation "V₁" => extension M G
open UniversalDet.Search.Code.Collapse
open CanonicalContinuum.Intermediate
local notation "C₀" => prod P Q
local notation "S₀" => pairOrder P R Q C₀
local notation "π₁" => Validation.first
local notation "π₂" => Coding.second
local notation "G₁" => project P R H π₁
local notation "G₂" => project Q (reverse Q) H π₂
local notation "Q₀" => Collapse.conditions M Λ Θ
local notation "C₁" => prod P Q₀
local notation "S₁" => pairOrder P R Q₀ C₁
local notation "H₁" => project Q₀ (reverse Q₀) H π₂
local notation "K₁" => CountableIn M Θ

theorem stable (w : World M α) (h : TwoNames M α) : Stable M α := by
  refine ⟨?_,fun _ _ _ _ b z d c g => reflect_extension ⟨w,b,z,c⟩ d h g⟩
  let P : Z := {∅}
  have e : P ∈ M := w.model.1.sing w.model.1.empty
  have b : Base M P (reverse P) := ⟨w.model.1,reverse_order w.model.1 e⟩
  have n : (∅ : Z) ∈ P := mem_singleton.mpr rfl
  have r (q) (a : q ∈ P) : relates (reverse P) ∅ q := by
    obtain rfl := mem_singleton.mp a
    exact b.reflexive n
  have z : IsTop P (reverse P) ∅ :=
    ⟨n,fun _ k => reverse_mem.mpr ⟨k,n,fun _ a => (notMem_empty _ a).elim⟩⟩
  have d : Directed.Bounded M P (reverse P) α :=
    fun _ _ s _ _ => ⟨_,n,fun _ k => r _ (s k)⟩
  have c : LiteralClosed M P (reverse P) :=
    fun f _ _ => ⟨_,n,fun i => r _ (f i).property⟩
  obtain ⟨G,g,l⟩ := b.through w.count n
  have eq : G = P := ZFSet.ext fun _ =>
    ⟨fun k => g.cond _ k,fun k => g.upward _ l _ k (r _ k)⟩
  have u : extension M G = M := ZFSet.ext fun _ =>
    ⟨fun k => extension_inside w.model.1 (fun _ h => h) (eq.symm ▸ e) k,fun k => b.ground g k⟩
  have v := reflect_extension (show Step M P (reverse P) ∅ α from ⟨w,b,z,c⟩) d h g
  rwa [u] at v

variable {ψ χ : Form (Fin 1)} {high : Bool} {γ : UniversalDet.Ord}

theorem recognition : ∃ φ : Form (Fin 2), ∀ high V U α β γ ψ χ D G P R H Q T,
    Long.Pair91 high V U α β γ ψ χ D G P R H Q T → TwoNames V α →
    Recognizes V D φ ∧ Recognizes V (extension D H) φ ∧
    (Weak.Universal (Berkeley.N V).carrier →
      Recovered V D (extension D H) ∧
      (UniversalOD (extension D G) ∧ UniversalOD (extension D H) ↔ Psi D)) := by
  obtain ⟨φ,h⟩ := stable_test
  refine ⟨φ,?_⟩
  intro high V U α β γ ψ χ D G P R H Q T p k
  exact h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p (stable ⟨p.outer,p.count,p.large,p.first⟩ k)

end
end CanonicalContinuum.Reflection
