import Continuum.IdealDiagram

namespace CanonicalContinuum.Star.Iterate
noncomputable section
open UniversalDet ZFSet UniversalDet.Forcing UniversalDet.Iteration
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Referee CanonicalContinuum.Matrix
local notation "Ord" => UniversalDet.Ord
variable {M N K V B W U T H X Y P Q R G F I J D A x y z p i j : Z}
variable {ρ α β γ δ κ : Ord} {ι : Type}
local notation "Ω₀" => Ordinal.omega0
local notation "Λ" => α.toZFSet
local notation "Κ" => ρ.toZFSet
open UniversalDet.Search.Code
open CanonicalContinuum.Star
variable {E A₀ Z₀ L O L₁ D₁ B₁ k e q f g a b c t u v w h r : Z}
variable {S : Z}

def Connect (S w i j M I a N J b f : Z) :=
  Embeds M I a N J b f ∧ (i = j → ∀ x ∈ M, pair x x ∈ f) ∧
    (After i j → Step S w M I N J f)

def Links (S w D Y E : Z) :=
  ∀ i ∈ D, ∀ j ∈ D, Le i j → ∀ f ∈ S, Arc S E i j f →
    ∀ M ∈ S, ∀ I ∈ S, ∀ a ∈ S, Point S Y i M I a →
    ∀ N ∈ S, ∀ J ∈ S, ∀ b ∈ S, Point S Y j N J b → Connect S w i j M I a N J b f

/-- The directed union test, in a diagram already carrying coherent
injective maps which preserve and reflect membership and the ideal. -/
def Limits (S D Y E : Z) := ∀ j ∈ D, Limit.NoLast j →
    ∀ N ∈ S, ∀ J ∈ S, ∀ b ∈ S, Point S Y j N J b →
    ∀ z ∈ N, ∃ i ∈ j, ∃ f ∈ S, Arc S E i j f ∧ ∃ x ∈ S, pair x z ∈ f

structure Path (S w D Y E : Z) : Prop where
  trans : Tr S
  length : Listing.OrdinalTest D
  objects : Objects S D Y
  arrows : Arrows S D E
  coherent : Coherent S D E
  links : Links S w D Y E
  limits : Limits S D Y E

theorem connect_code (s w i j m h a n k b f : ι) :
    Expressible (fun _ v =>
      Connect (v s) (v w) (v i) (v j) (v m) (v h) (v a) (v n) (v k) (v b) (v f)) := by
  unfold Connect
  apply Expressible.conj (embeds_code _ _ _ _ _ _ _)
  apply Expressible.conj (by firstOrder)
  exact Expressible.impl (by firstOrder) (step_code _ _ _ _ _ _ _)

theorem links_code (s w d y e : ι) :
    Expressible (fun _ v => Links (v s) (v w) (v d) (v y) (v e)) := by
  unfold Links
  iterate 2 apply Expressible.boundedAll
  apply Expressible.impl (by firstOrder)
  apply Expressible.boundedAll
  apply Expressible.impl (by firstOrder)
  iterate 3 apply Expressible.boundedAll
  apply Expressible.impl (by firstOrder)
  iterate 3 apply Expressible.boundedAll
  apply Expressible.impl (by firstOrder)
  apply connect_code

theorem limits_code (s d y e : ι) :
    Expressible (fun _ v => Limits (v s) (v d) (v y) (v e)) := by firstOrder

theorem path_code (s w d y e : ι) :
    Expressible (fun _ v => Path (v s) (v w) (v d) (v y) (v e)) := by
  have a : Expressible (fun _ (v : ι → Z) => Tr (v s) ∧ Listing.OrdinalTest (v d) ∧
      Objects (v s) (v d) (v y) ∧ Arrows (v s) (v d) (v e) ∧ Coherent (v s) (v d) (v e) ∧
      Links (v s) (v w) (v d) (v y) (v e) ∧ Limits (v s) (v d) (v y) (v e)) := by
    apply Expressible.conj (by firstOrder)
    apply Expressible.conj (by firstOrder)
    exact (objects_code _ _ _).conj ((arrows_code _ _ _).conj ((coherent_code _ _ _).conj
      ((links_code _ _ _ _ _).conj (limits_code _ _ _ _))))
  obtain ⟨φ,h⟩ := a
  refine ⟨φ,fun M t z v i => (h M t z v i).trans ?_⟩
  exact ⟨fun c => ⟨c.1,c.2.1,c.2.2.1,c.2.2.2.1,c.2.2.2.2.1,c.2.2.2.2.2.1,c.2.2.2.2.2.2⟩,
    fun u => ⟨u.trans,u.length,u.objects,u.arrows,u.coherent,u.links,u.limits⟩⟩

end
end CanonicalContinuum.Star.Iterate
