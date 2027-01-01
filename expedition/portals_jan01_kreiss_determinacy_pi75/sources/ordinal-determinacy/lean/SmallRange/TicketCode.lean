import SmallRange.Reflect

namespace VerificationMaster.SmallRange.Prefix
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Foundations
open Classical Forcing Iteration
variable {D H A B P R T I U X Y W N E F p q r s t k n u g z y x : Z} {ι : Type}
set_option maxHeartbeats 1500000

/- Quantify over all internal tuples and all dense open sets of the constructible section. -/

def FinTuple (ω C s : Z) := ∃ n ∈ ω, IsFunc n C s

def TicketRules (M ω C z A P R T B : Z) :=
  (∀ p ∈ P, ∃ s ∈ M, FinTuple ω C s ∧ pair p s ∈ B) ∧
  (∀ s ∈ M, FinTuple ω C s → ∀ t ∈ M, FinTuple ω C t → (∀ y ∈ s, y ∈ t) →
    ∀ p ∈ P, pair p s ∈ B → pair p t ∈ B) ∧
  (∀ s ∈ M, FinTuple ω C s → ∀ p ∈ P, ∀ q ∈ P,
    relates R p q → pair p s ∈ B → pair q s ∈ B) ∧
  (∀ s ∈ M, FinTuple ω C s → ∀ p ∈ P, ∀ q ∈ P, pair p s ∈ B → pair q s ∈ B →
    ∃ r ∈ P, relates R r p ∧ relates R r q ∧ pair r s ∈ B) ∧
  (∀ E ∈ M, Construct.RelL M z A E → Dense (fun p => p ∈ P) (relates R) E →
    ∀ s ∈ M, FinTuple ω C s → ∃ t ∈ M, FinTuple ω C t ∧ (∀ y ∈ s, y ∈ t) ∧
      ∃ p ∈ E, pair p t ∈ B) ∧
  (∀ s ∈ M, FinTuple ω C s → ∀ k ∈ ω, ∀ y ∈ C, pair k y ∈ s →
    ∀ n ∈ ω, (n ∈ y ↔ ∃ p ∈ P, pair p s ∈ B ∧ pair (pair k n) p ∈ T))

theorem ticket_iff : TicketRules D omegaZ (Cantor D) ∅ A P R T B ↔
    Tickets D (L D A) P R T B := by
  constructor
  · rintro ⟨a,b,c,d,f,g⟩
    refine ⟨?_,fun s t h k i => b s h.1 h.2 t k.1 k.2 (fun _ r => i r),
      fun s h => c s h.1 h.2,fun s h => d s h.1 h.2,?_,fun s h => g s h.1 h.2⟩
    · intro p q
      obtain ⟨s,j,k,u⟩ := a _ q
      exact ⟨s,⟨j,k⟩,u⟩
    intro E i j s h
    obtain ⟨t,k,r,q,u⟩ := f E (mem_sep.mp i).1 (mem_sep.mp i).2 j s h.1 h.2
    exact ⟨t,⟨k,r⟩,fun _ => q _,u⟩
  intro w
  refine ⟨?_,fun s i j t k l b => w.extend s t ⟨i,j⟩ ⟨k,l⟩ (fun _ => b _),
    fun s i j => w.weaker _ ⟨i,j⟩,fun s i j => w.joint _ ⟨i,j⟩,?_,
    fun s i j => w.bits _ ⟨i,j⟩⟩
  · intro p q
    obtain ⟨s,⟨j,k⟩,u⟩ := w.starts _ q
    exact ⟨s,j,k,u⟩
  intro E i j k s b h
  obtain ⟨t,⟨l,r⟩,q,u⟩ := w.dense _ (mem_sep.mpr ⟨i,j⟩) k s ⟨b,h⟩
  exact ⟨t,l,r,fun _ i => q i,u⟩

theorem linked_code (a b c h : ι) :
    Expressible (fun _ v => pair (pair (v a) (v b)) (v c) ∈ v h) := by
  have e : Expressible (fun M v => ∃ t ∈ M, t = pair (v a) (v b) ∧ pair t (v c) ∈ v h) := by
    firstOrder
  obtain ⟨p,k⟩ := e
  refine ⟨p,fun M t S v hv => (k M t S v hv).trans ?_⟩
  exact ⟨by rintro ⟨_,_,rfl,z⟩; exact z,fun z => ⟨_,fst_in t (t _ (hv h) z),rfl,z⟩⟩

theorem ticket_code (w c z a p r t b : ι) : Expressible fun M v =>
    TicketRules M (v w) (v c) (v z) (v a) (v p) (v r) (v t) (v b) := by
  unfold TicketRules FinTuple Dense relates
  apply Expressible.conj
  · firstOrder
  apply Expressible.conj
  · firstOrder
  apply Expressible.conj
  · firstOrder
  apply Expressible.conj
  · firstOrder
  apply Expressible.conj
  · apply Expressible.univ
    apply Expressible.impl (Construct.rel_code _ _ _)
    firstOrder
  firstOrder
  apply linked_code

end
end VerificationMaster.SmallRange.Prefix
