import Continuum.MMRecovery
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
open UniversalDet.Foundations.OrderTest
variable {φ : Form (Fin 4)} {σ : Z → Z}

/-- Fixed-arity forcing in a transitive ground. Use the condition
in question for check names, so there is no assumption of a top. -/
def Every (M P R : Z) (φ : Form (Fin 4)) (x y z : Z) :=
  ∃ N ∈ M, FilterShape M P N ∧ ∀ p ∈ P,
    ∃ a ∈ M, ∃ b ∈ M, ∃ c ∈ M, Trace Collects M p x a ∧
      Trace Collects M p y b ∧ Trace Collects M p z c ∧
      Forcing.forces M P R p φ ![N,a,b,c]

theorem arguments (φ : Form (Fin 4)) (p r q n a b c : ι) :
    Expressible (fun M v => Forcing.forces M (v p) (v r) (v q) φ ![v n,v a,v b,v c]) := by
  have h := Forcing.forces_code φ p r q ![n,a,b,c]
  have eq (v : Env ι) : v ∘ ![n,a,b,c] = ![v n,v a,v b,v c] := by
    funext i; fin_cases i <;> rfl
  simp only [eq] at h
  exact h

theorem every_code (φ : Form (Fin 4)) (p r x y z : ι) :
    Expressible (fun M v => Every M (v p) (v r) φ (v x) (v y) (v z)) := by
  unfold Every
  apply Expressible.bound
  apply Expressible.conj (shape_code _ _)
  apply Expressible.boundedAll
  iterate 3 apply Expressible.bound
  iterate 3 apply Expressible.conj (trace_code collects_code _ _ _)
  exact arguments _ _ _ _ _ _ _ _

theorem every_iff (b : Base M P R) (cnt : (M : Set Z).Countable)
    (i : x ∈ M) (j : y ∈ M) (k : z ∈ M) :
    Every M P R φ x y z ↔ ∀ G, Forcing.Generic M P R G →
      Holds (extension M G) φ ![G,x,y,z] := by
  have m := b.model
  have h := b.order.conditions
  have f := filterName_mem m h
  let env := fun p => ![filterName P,check p x,check p y,check p z]
  have e (p) (hp : p ∈ P) : InModel M (env p) := by
    intro n; fin_cases n
    · exact f
    · exact check_mem m (b.point hp) i
    · exact check_mem m (b.point hp) j
    exact check_mem m (b.point hp) k
  have eq (G) (g : Forcing.Generic M P R G) (p) (l : p ∈ G) :
      val G ∘ env p = ![G,x,y,z] := by
    funext n; fin_cases n
    · exact val_filterName (fun _ a => g.cond _ a)
    · exact val_check l _
    · exact val_check l _
    exact val_check l _
  constructor
  · rintro ⟨N,n,d,l⟩ G g
    obtain rfl := (shape_iff m h).mp d
    obtain ⟨p,q⟩ := g.nonempty
    have t := g.cond _ q
    obtain ⟨a,ha,v,hv,c,hc,r,s,u,y'⟩ := l p t
    obtain rfl := (check_iff m (b.point t) i ha).mp r
    obtain rfl := (check_iff m (b.point t) j hv).mp s
    obtain rfl := (check_iff m (b.point t) k hc).mp u
    rw [← eq G g p q]
    exact b.sound g q _ _ (e p t) y'
  intro a
  refine ⟨_,f,(shape_iff m h).mpr rfl,fun p hp => ?_⟩
  have v := b.point hp
  have f₁ := check_mem m v i
  have f₂ := check_mem m v j
  have f₃ := check_mem m v k
  refine ⟨_,f₁,_,f₂,_,f₃,(check_iff m v i f₁).mpr rfl,(check_iff m v j f₂).mpr rfl,
    (check_iff m v k f₃).mpr rfl,(b.semantics cnt hp φ _ (e p hp)).mpr ?_⟩
  intro G g t
  rw [eq G g p t]
  exact a _ g

end
end CanonicalContinuum.Reflection
