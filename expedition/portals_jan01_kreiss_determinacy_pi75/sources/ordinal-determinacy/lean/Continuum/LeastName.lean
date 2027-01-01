import Continuum.OrdinalNames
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
open UniversalDet.OrdinalDefinition UniversalDet.Foundations.Levy
variable {C Q Z₁ Z₂ H₁ H₂ c d f g h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}

theorem names_sound (m : ModelsZF M) (k : K ∈ M) (l : x ∈ M) (p : Names M K i x) : OD M x := by
  have o := Listing.ordinal_iff.mp p.1
  apply od_iff.mpr
  apply Def.by_unique m l (names_code (some (0 : Fin 2)) (some 1) none) ![K,i]
  · intro j; fin_cases j
    · exact parameter k o
    exact parameter (m.trans _ k p.2.1) (o.mem p.2.1)
  intro y _
  change Names M K i y ↔ y = x
  exact ⟨fun h => names_unique m k h p,fun e => e.symm ▸ p⟩

variable (Q₁ : Z → Z → Z → Prop)

def Offered (M X K i : Z) := ∃ x ∈ M, Names M K i x ∧ Q₁ M X x
def Available (M X K : Z) := ∃ i ∈ K, Offered Q₁ M X K i

def Chosen (M X x : Z) := Q₁ M X x ∧ ∃ K ∈ M, (∀ L ∈ K, ¬ Available Q₁ M X L) ∧
  ∃ i ∈ K, Names M K i x ∧ ∀ j ∈ i, ¬ Offered Q₁ M X K j

variable (formula : ∀ {σ : Type} (i j : σ), Expressible (fun M v => Q₁ M (v i) (v j)))
include formula

theorem offered_code (x k i : ι) :
    Expressible (fun M v => Offered Q₁ M (v x) (v k) (v i)) := by
  unfold Offered
  apply Expressible.bound
  exact (names_code _ _ _).conj (formula _ _)

theorem chosen_code (x y : ι) : Expressible (fun M v => Chosen Q₁ M (v x) (v y)) := by
  unfold Chosen Available
  apply Expressible.conj (formula _ _)
  apply Expressible.bound
  apply Expressible.conj
  · apply Expressible.boundedAll
    apply Expressible.neg
    apply Expressible.bounded
    apply offered_code Q₁ @formula
  apply Expressible.bounded
  apply Expressible.conj (names_code _ _ _)
  apply Expressible.boundedAll
  exact (offered_code Q₁ @formula _ _ _).neg

omit formula
theorem chosen_exists (m : ModelsZF M) (h : ∃ x, OD M x ∧ Q₁ M X x) :
    ∃ x ∈ M, Chosen Q₁ M X x := by
  obtain ⟨x,t,u⟩ := h
  obtain ⟨L,s,j,y,e⟩ := names m t
  obtain ⟨K,⟨k,g⟩,a⟩ := ZFSet.mem_wf.has_min {K | K ∈ M ∧ Available Q₁ M X K}
    ⟨L,s,j,y,x,t.1,e,u⟩
  obtain ⟨i,⟨l,b,v,n,w⟩,c⟩ := ZFSet.mem_wf.has_min {i | i ∈ K ∧ Offered Q₁ M X K i} g
  exact ⟨b,v,w,K,k,fun L d z => a L ⟨m.trans _ k d,z⟩ d,i,l,n,
    fun j h r => c j ⟨(Listing.ordinal_iff.mp n.1).mem_trans h l,r⟩ h⟩

theorem chosen_unique (m : ModelsZF M) (a : x ∈ M) (b : y ∈ M)
    (p : Chosen Q₁ M X x) (q : Chosen Q₁ M X y) : x = y := by
  obtain ⟨u,K,k,f,i,l,r,t⟩ := p
  obtain ⟨v,L,h,g,j,w,s,z⟩ := q
  have o := Listing.ordinal_iff.mp r.1
  rcases o.mem_trichotomous (Listing.ordinal_iff.mp s.1) with e|e|e
  · exact (g _ e ⟨i,l,x,a,r,u⟩).elim
  · subst L
    rcases (o.mem l).mem_trichotomous (o.mem w) with d|d|d
    · exact (z _ d ⟨x,a,r,u⟩).elim
    · subst j; exact names_unique m k r s
    exact (t _ d ⟨y,b,s,v⟩).elim
  exact (f _ e ⟨j,w,y,b,s,v⟩).elim

end
end CanonicalContinuum.Referee
