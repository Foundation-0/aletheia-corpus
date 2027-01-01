import Continuum.SeedDefinitions
namespace CanonicalContinuum.Long
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Matrix CanonicalContinuum.Referee
noncomputable section
variable {M N V D K B X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ρ μ : UniversalDet.Ord} {ι : Type}
local notation "Λ" => κ.toZFSet
local notation "Κ" => ρ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
variable {E₀ : Expanded} {L₀ : Language}
local notation "J₀" => E₀.carrier
local notation "K₀" => world V J₀ I
open CanonicalContinuum.Definition
variable {π : Z → Prop} {n : ℕ} {C : Z}
open UniversalDet.OrdinalDefinition
variable {c d e f g h w : Z}

/-- Every sufficiently rich set of labels suffices. The quantifiers on
labels and decoding graphs are internal for the later Collection step. -/
def Room (M T i x : Z) := ∀ U ∈ M, (∀ z ∈ T, z ∈ U) → (∀ z ∈ i, z ∈ U) →
    ∀ F ∈ M, Full U F → Reached M U F x

def Encodable (M T x : Z) := x ∈ M ∧ ∃ α : UniversalDet.Ord, α.toZFSet ∈ M ∧ Room M T α.toZFSet x

theorem room_code (t i x : ι) :
    Expressible (fun M v => Room M (v t) (v i) (v x)) := by
  unfold Room
  apply Expressible.univ
  apply Expressible.impl
  · firstOrder
  apply Expressible.impl
  · firstOrder
  apply Expressible.univ
  apply Expressible.impl
  · unfold Full
    apply Expressible.boundedAll
    apply Expressible.boundedAll
    apply Expressible.bounded
    apply number_expr
  unfold Reached
  apply Expressible.bounded
  apply computes_code

theorem atom (m : ModelsZF M) (y : x ∈ M) (p : Params T x) : Encodable M T x := by
  refine ⟨y,_,Width.max_mem m.omega_mem (Gap.up m (m.rankOrdinal y)),?_⟩
  intro U k l w F _ f
  refine reach_ordinal m k (fun _ i => w _ (sub (le_max_left _ _) i)) f ?_
  rcases p with o|h
  · have a := sub (show Order.succ x.rank ≤ max Ω₀ (Order.succ x.rank) from le_max_right _ _)
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_succ x.rank))
    rw [o.toZFSet_rank_eq] at a
    exact w _ a
  exact l _ h

theorem combine_rules (m : ModelsZF M) (a' : Encodable M T a) (b' : Encodable M T b)
    (c' : Encodable M T c) (d' : Encodable M T d) (y : x ∈ M) (v : rules M a b c d x) :
    Encodable M T x := by
  obtain ⟨_,α,u,h⟩ := a'
  obtain ⟨_,β,t,j⟩ := b'
  obtain ⟨_,γ,p,q⟩ := c'
  obtain ⟨_,δ,s,r⟩ := d'
  refine ⟨y,_,Width.max_mem m.omega_mem
    (Width.max_mem (Width.max_mem u t) (Width.max_mem p s)),?_⟩
  intro U k l w F z f
  have g (i) (h : i ∈ (max (max α β) (max γ δ)).toZFSet) : i ∈ U :=
    w _ (sub (le_max_right _ _) h)
  have left (i) (a : i ∈ (max α β).toZFSet) : i ∈ U := g _ (sub (le_max_left _ _) a)
  have right (i) (a : i ∈ (max γ δ).toZFSet) : i ∈ U := g _ (sub (le_max_right _ _) a)
  exact Referee.combine m k (fun _ i => w _ (sub (le_max_left _ _) i)) f
    (h U k l (fun _ i => left _ (sub (le_max_left _ _) i)) F z f)
    (j U k l (fun _ i => left _ (sub (le_max_right _ _) i)) F z f)
    (q U k l (fun _ i => right _ (sub (le_max_left _ _) i)) F z f)
    (r U k l (fun _ i => right _ (sub (le_max_right _ _) i)) F z f) y v

theorem encodable_generated (m : ModelsZF M) (v : Generated M x) : Encodable M T x := by
  have y := v.mem m
  obtain ⟨H,_,good,i,a,e⟩ := v
  induction i using ZFSet.inductionOn generalizing x with
  | _ i ih =>
    have step (b) (u : b ∈ M) (t : OrdinalDefinition.below H i b) : Encodable M T b := by
      obtain ⟨j,j',p⟩ := t
      exact ih j j' u (m.trans _ a j') p
    rcases good _ a _ y e with o|⟨A,p,B,r,C,s,D,t,c₁,c₂,c₃,c₄,b⟩
    · exact atom m y (.inl (Listing.ordinal_iff.mp o))
    exact combine_rules m (step _ p c₁) (step _ r c₂) (step _ s c₃) (step _ t c₄) y b

end
end CanonicalContinuum.Long
