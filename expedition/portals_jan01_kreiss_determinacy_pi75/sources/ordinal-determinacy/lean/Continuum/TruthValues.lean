import Continuum.SignedEvents
namespace CanonicalContinuum.Intermediate
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}
local notation "X₀" => events M P R
local notation "L₀" => space M X₀
local notation "Q₀" => negative P R U
local notation "R₀" => inclusion Q₀
local notation "H₀" => hits Q₀ G
local notation "Z₀" => prod X₀ signs
local notation "Y₀" => readBits K G T
local notation "T₀" => rules N M P R K T Y₀


def Says (G B : Z) := ∀ A b, pair A b ∈ B → (b = omegaZ ↔ Hit G A)

theorem acts_true (o : Base M P R) (g : Generic M P R G) (t' : Says G B)
    (v : A ∈ X₀) (i' : Acts P R K T L₀ X₀ signs omegaZ Y₀ B A b) :
    b = omegaZ ↔ Hit G A := by
  have k' := (in_events.mp v).1.1
  rcases i' with ⟨i,h,a',e⟩|⟨D,h,a',a,_,z',e⟩|⟨F,h,a',j',e⟩
  · rw [(hasCol_iff k').mp a']
    exact e.trans (col_hit g h).symm
  · rw [(hasOpp_iff k').mp a',BaseFacts.opp_hit o g h,← t' D a z']
    exact e
  rw [(hasUnion_iff k' (in_events.mp (BaseFacts.union_mem o h)).1.1).mp a',union_hit]
  apply e.trans
  constructor
  · rintro ⟨D,r',p'⟩
    exact ⟨D,r',(t' _ _ p').mp rfl⟩
  rintro ⟨D,r',p'⟩
  obtain ⟨a,_,s'⟩ := j' _ r'
  exact ⟨D,r',(t' _ _ s').mpr p' ▸ s'⟩

theorem correct_values (o : Base M P R) (g : Generic M P R G) (v : Generated N Z₀ T₀ H) : Says G H := by
  have e := v.induct (fun z => ∀ A b, z = pair A b → (b = omegaZ ↔ Hit G A)) (by
    rintro B k' s' h _ l p' A b rfl
    obtain ⟨a',b'⟩ := pair_mem_prod.mp l
    exact acts_true o g (fun i j p => h _ p i j rfl) a'
      ((pair_rules (in_space.mpr ⟨s',k'⟩) a' b').mp p'))
  exact fun A b j' => e _ j' _ _ rfl

def HasValue (H A : Z) := ∃ b ∈ signs, pair A b ∈ H

theorem assign (v : Generated N Z₀ T₀ H) (a' : A ∈ X₀)
    (e : ∃ b ∈ signs, Acts P R K T L₀ X₀ signs omegaZ Y₀ H A b) : HasValue H A := by
  obtain ⟨b,k',w⟩ := e
  exact ⟨b,k',v.closed _ (pair_mem_prod.mpr ⟨a',k'⟩)
    ((pair_rules (in_space.mpr ⟨v.sub,v.member⟩) a' k').mpr w)⟩

theorem values (d : Algebra M P R K T U) (v : Generated N Z₀ T₀ H) :
    ∀ A ∈ U, HasValue H A := by
  apply d.generated.induct
  intro B _ s' l A k' e
  apply assign v k'
  rcases (pair_filterPairs.mp e).2 with ⟨i,h,w⟩|⟨D,h,w⟩|⟨F,h,j',w⟩
  · obtain ⟨b,t',r'⟩ := label (i ∈ Y₀)
    exact ⟨_,t',.inl ⟨i,h,w,r'⟩⟩
  · obtain ⟨a,u,z'⟩ := l _ h
    obtain ⟨b,t',r'⟩ := label (a ≠ omegaZ)
    exact ⟨_,t',.inr (.inl ⟨D,s' h,w,a,u,z',r'⟩)⟩
  obtain ⟨b,t',r'⟩ := label (∃ D ∈ F, pair D omegaZ ∈ H)
  exact ⟨_,t',.inr (.inr ⟨F,h,w,fun _ i => l _ (j' _ i),r'⟩)⟩

theorem Algebra.hits_in (d : Algebra M P R K T U) (g : Generic M P R G)
    (n : ModelsZF N) (s' : M ⊆ N) (r' : Y₀ ∈ N) : H₀ ∈ N := by
  have l := rules_mem n s' d.base d.index d.table r'
  obtain ⟨H,h⟩ := generate n (n.product (s' (BaseFacts.event_mem d.base)) (signs_mem n)) l
  have t' := correct_values d.base g h
  have e : H₀ = (Q₀).sep fun A => pair A omegaZ ∈ H := by
    ext A
    rw [hit_iff,mem_sep]
    apply and_congr_right
    intro a'
    obtain ⟨b,_,u⟩ := values d h A (mem_sep.mp a').1
    exact ⟨fun j' => (t' _ _ u).mpr j' ▸ u,fun j' => (t' _ _ j').mp rfl⟩
  have c : Expressible (fun _ (w : Option (Fin 2) → Z) =>
    pair (w none) (w (some 0)) ∈ w (some 1)) := by firstOrder
  rw [e]
  exact c.sep n (s' d.neg_base.order.conditions) ![omegaZ,H]
    (by intro i; fin_cases i; exact n.omega_mem; exact h.member)
end
end CanonicalContinuum.Intermediate
