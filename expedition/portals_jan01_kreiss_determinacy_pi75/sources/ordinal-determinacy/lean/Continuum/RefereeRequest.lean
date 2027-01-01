import Continuum.ObstructionFormula
namespace CanonicalContinuum.Referee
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

def Message (M H P r s x : Z) := ∃ t ∈ M, t = pair s x ∧ pair (pair P r) t ∈ H

def Total (M w X B H : Z) := ∀ i ∈ w, ∀ P ∈ M, IsFunc i X P →
  ∀ r ∈ B, ∃ s ∈ B, ∃ x ∈ X, Message M H P r s x

theorem message_code (h p r s x : ι) : Expressible (fun M v =>
    Message M (v h) (v p) (v r) (v s) (v x)) := by
  unfold Message
  firstOrder
  apply Limit.pair_link

theorem total_code (w x b h : ι) : Expressible (fun M v =>
    Total M (v w) (v x) (v b) (v h)) := by
  unfold Total
  firstOrder
  apply Limit.pair_link

theorem message_iff (m : ModelsZF M) (l : B ∈ M) (e : X ∈ M) (v : s ∈ B) (d : x ∈ X) :
    Message M H P r s x ↔ pair s x ∈ Weak.request B X H P r := by
  constructor
  · rintro ⟨_,_,rfl,h⟩
    exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨v,d⟩,h⟩
  intro h
  exact ⟨_,m.ordered (m.trans _ l v) (m.trans _ e d),rfl,(mem_sep.mp h).2⟩

theorem total_iff (m : ModelsZF M) (l : B ∈ M) (e : X ∈ M) :
    Total M omegaZ X B H ↔ ∀ (u : List (Letter X)) (r : Letter B),
      (Weak.request B X H (posZ u) r.val).Nonempty := by
  constructor
  · intro h u r
    obtain ⟨s,v,x,d,p⟩ := h _ (natZ_in_omega _) _ (posZ_internal m e u) (posZ_isFunc u) _ r.property
    exact ⟨_,(message_iff m l e v d).mp p⟩
  intro h i a P _ f r b
  obtain ⟨n,rfl⟩ := omegaZ_cases a
  obtain ⟨u,_,rfl⟩ := posZ_onto f
  obtain ⟨t,w⟩ := h u ⟨r,b⟩
  obtain ⟨s,v,x,d,rfl⟩ := mem_prod.mp (mem_sep.mp w).1
  exact ⟨s,v,x,d,(message_iff m l e v d).mpr w⟩

def Record (seat : Seat) (M w o X B h H F R : Z) :=
  pair o h ∈ R ∧ ∀ i ∈ w, ∀ j ∈ w, Succ i j →
    ∀ P ∈ M, IsFunc i X P → (∀ z ∈ P, z ∈ F) →
    ∀ r ∈ B, ∀ s ∈ B, ∀ x ∈ X, pair i r ∈ R → pair j s ∈ R → pair i x ∈ F →
      (Weak.Own seat M w o i → Message M H P r s x) ∧ (¬ Weak.Own seat M w o i → s = r)

theorem own_code (b : Seat) (w o i : ι) :
    Expressible (fun M v => Weak.Own b M (v w) (v o) (v i)) := by
  cases b <;> unfold Weak.Own Weak.Outcome Match.alt <;> firstOrder

set_option maxHeartbeats 800000 in
theorem record_code (b : Seat) (w o x u h t f r : ι) :
    Expressible (fun M v => Record b M (v w) (v o) (v x) (v u) (v h) (v t) (v f) (v r)) := by
  unfold Record Succ
  cases b <;> firstOrder <;> apply Limit.pair_link

end
end CanonicalContinuum.Referee
