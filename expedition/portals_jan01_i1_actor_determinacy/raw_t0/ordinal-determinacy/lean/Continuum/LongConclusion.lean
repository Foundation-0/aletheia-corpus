import Continuum.MixedGames
namespace CanonicalContinuum.Long
noncomputable section
open ZFSet UniversalDet UniversalDet.Search.Code UniversalDet.Search.Code.Small
open UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Successor
variable {s₀ s₁ : Presentation} {U D G H P R Q T X A Y S : Z} {δ α β η : UniversalDet.Ord}
open UniversalDet.Foundations UniversalDet.Foundations.Berkeley
open UniversalDet.Companion CanonicalContinuum.Definition CanonicalContinuum.Referee
variable {z : Z} {π : Z → Prop}
local notation "L₁" => extension D G
local notation "L₂" => extension D H
local notation "I₀" => η.toZFSet
local notation "J₁" => Expanded.carrier (N (extension D G))
variable {V B C M : Z} {ρ γ : UniversalDet.Ord}
variable {Ω : Cardinal.{0}} {φ ψ : Form (Fin 1)} {high : Bool}
local notation "V₀" => vonNeumann Ω.ord
open UniversalDet.Limit.Packing

def CommonData (D B : Z) :=
  D ⊆ B ∧ (∀ η : UniversalDet.Ord, η.toZFSet ∈ B ↔ η.toZFSet ∈ D) ∧
  omegaZ.powerset ∩ B = omegaZ.powerset ∩ D ∧
  ∀ f : ℕ → Z, (∀ i, (f i).IsOrdinal) → (seqZ f ∈ B ↔ seqZ f ∈ D)

theorem common_data (m : ModelsZF D) (b : ModelsZF B) (s : D ⊆ B)
    (l : OldPlays D B) (o : ∀ η : UniversalDet.Ord, η.toZFSet ∈ B → η.toZFSet ∈ D) :
    CommonData D B := by
  refine ⟨s,fun _ => ⟨o _,fun h => s h⟩,reals_eq m b s l,fun f a => ⟨fun h => ?_,fun h => s h⟩⟩
  apply CanonicalContinuum.old_lists m b l o f h
  intro i
  have w := snd_in b.trans (b.trans _ h ((seqZ_apply f i _).mpr rfl))
  rw [← (a i).toZFSet_rank_eq] at w ⊢
  exact o _ w

structure Leg (D B : Z) : Prop where
  zfc : ModelsZFC B
  count : (B : Set Z).Countable
  large : UnboundedExtendibles B
  data : CommonData D B
  prefixData : Prefixes D B
  canonical : (N B).carrier ⊆ D
  games : AllGroundGames (N B).carrier B
  hod : HOD (N B).carrier ⊆ HOD B ∧ HOD B ⊆ HOD D
  sets : ∀ S, (∀ x ∈ S, x.IsOrdinal) → (OD (N B).carrier S → OD B S) ∧ (OD B S → OD D S)
  capture : ∀ X ∈ D, ∀ A, IsPayoff B X A → OD B A → IsPayoff D X A ∧ OD D A
  parameters : ∀ z ∈ D, ∀ X ∈ D, ∀ A, IsPayoff B X A → Def B (With z) A →
    IsPayoff D X A ∧ Def D (With z) A

theorem Restores.leg (w : Restores s₀ U D G P R) : Leg D L₁ := by
  have p := w.prefixes
  refine ⟨w.zfc,extension_countable w.count G,w.large,
    common_data p.ground w.zfc.1 p.sub w.old (fun _ => p.ordinal),p,w.carrier,w.determined,
    w.hod,?_,?_,?_⟩
  · intro S t
    refine ⟨fun f => od_iff.mpr (ascend (Berkeley.sub _) w.definable (od_iff.mp f)),?_⟩
    intro h
    exact od_iff.mpr (p.bounded (fun _ k => k) (fun _ i j => parameter (p.old_ord i j) j)
      (od_iff.mp h) (fun _ i => p.old_ord (p.model.1.trans _ h.1 i) (t _ i)))
  · intro X x A a h
    obtain ⟨k,d⟩ := w.lower (fun _ i j => p.old_ord i j) (fun _ j => j) x a (od_iff.mp h)
    exact ⟨k,od_iff.mpr d⟩
  intro z hz X x A a h
  exact w.lower (π := With z) (fun _ i j => j.elim (p.old_ord i) (fun e => e.symm ▸ hz))
    (fun _ j => .inl j) x a h

structure Comparison91 (V D B C : Z) : Prop where
  before : CommonData D V
  left : Leg D B
  right : Leg D C
  meet : B ∩ C = D
  expanded : N B = N C
  outcomes : ∀ X ∈ D, ∀ A ∈ D, (∀ i, Wins B X A i ↔ Wins C X A i) ∧
    (WinnerIn B X A ↔ WinnerIn C X A) ∧ (¬WinnerIn B X A ↔ ¬WinnerIn C X A) ∧
    ¬ (Wins B X A .first ∧ Wins C X A .second)
  simultaneous : ∀ X ∈ (N B).carrier, X.Nonempty → ∀ A, IsPayoff (N B).carrier X A →
    WinnerIn B X A ∧ WinnerIn C X A ∧ ∀ i, Wins B X A i ↔ Wins C X A i
  sufficient : Psi D → UniversalOD B ∧ UniversalOD C
  exact : Definition.Class C ZFSet.IsOrdinal D →
    (UniversalOD B ∧ UniversalOD C ↔ Psi D) ∧
    (UniversalOD C ↔ Holds D psiFormula Empty.elim) ∧
    (UniversalOD C ↔ Scheme D) ∧ (UniversalOD C ↔ ODSystems D)

theorem Pair91.comparison (p : Pair91 high V U α β γ φ ψ D G P R H Q T) :
    Comparison91 V D L₁ L₂ := by
  have c := p.link
  have u := p.before
  have v := auxiliary p.outer.1 (u.sub u.width)
  refine ⟨common_data u.ground p.outer.1 u.sub u.plays ?_,c.left.leg,c.right.leg,?_,
    c.expanded,fun _ x _ a => c.verdicts x a,fun _ x n _ a => c.canonical_games x n a,c.psi,c.exact⟩
  · intro η h
    rw [p.exactGround]
    exact v.world_ord h
  ext x
  rw [mem_inter]
  exact ⟨fun a => c.meet a.1 a.2,fun a => ⟨c.left.present.sub a,c.right.present.sub a⟩⟩

theorem long_split (v : Vopenka Ω) (size : CanonicalContinuum.Canonical.ContinuumTwo V₀) :
    ∃ (V D B C : Z) (α β : UniversalDet.Ord),
      ModelsZFC V ∧ UnboundedExtendibles V ∧ Next V Ordinal.omega0 α ∧ Next V α β ∧
      D = listModel V β ∧ ListsFrom D V β ∧ ListsFrom D C β ∧
      Comparison91 V D B C ∧ Collapse.CH B ∧ CanonicalContinuum.Canonical.ContinuumTwo C ∧
      ¬ Collapse.CH C := by
  obtain ⟨V,U,α,β,γ,φ,ψ,M,G,P,R,H,Q,T,p,_,a,b,c⟩ := continuum_split v size
  exact ⟨V,M,_,_,α,β,p.outer,p.large,p.first,p.second,p.exactGround,p.before,p.longLists,
    p.comparison,a,b,c⟩

end
end CanonicalContinuum.Long
