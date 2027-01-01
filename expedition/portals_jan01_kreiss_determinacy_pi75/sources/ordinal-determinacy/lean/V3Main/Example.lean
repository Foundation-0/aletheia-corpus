import V3Main.Simultaneous
import V3Main.NewReal
import V3Main.Restored
import V3Transfer.Result
import Continuum.NewList
import Continuum.TwoStep
namespace V3Main
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Limit.Packing UniversalDet.MitchellChoice UniversalDet.Companion
open CanonicalContinuum CanonicalContinuum.Collapse CanonicalContinuum.Definition
variable {D W G M P R B C X A I J F S H K p q r x y z i j t k a b : Z}
variable {α β γ δ κ ε η : UniversalDet.Ord} {Ω : Cardinal.{0}}
local notation "Ω₀" => Ordinal.omega0

open UniversalDet.Measure UniversalDet.TA UniversalDet.Foundations UniversalDet.Foundations.Berkeley
open UniversalDet.Expanded UniversalDet.OrdinalDefinition V3Transfer
variable {U V L E T : Z}
local notation "w₀" => omegaZ
open CanonicalContinuum.Binary hiding base top add unused separate generic_split large small_against union_small compatible chain
open UniversalDet.Columns UniversalDet.Search.Code.Collapse CanonicalContinuum.Matrix
local notation "E₀" => ε.toZFSet
local notation "𝟚" => natZ 2
local notation "P₀" => CanonicalContinuum.Binary.conditions M w₀ E₀
local notation "R₀" => reverse P₀
local notation "V₁" => extension M G

open V3Invariant

open UniversalDet.MitchellChoice.Descent UniversalDet.Search.Code.Foundation

def Common (B C I A : Z) :=
  IsPayoff B I A ∧ OD B A ∧ ¬ WinnerIn B I A ∧
  IsPayoff C I A ∧ OD C A ∧ ¬ WinnerIn C I A ∧ A ∉ V3Invariant.J B

def AllLarge (B C : Z) :=
  ∃ β α : UniversalDet.Ord, β.toZFSet ∈ B ∧ α.toZFSet ∈ B ∧
    ∀ κ > α, Omega.Big B κ → Common B C κ.toZFSet
      (Obstruction.game B (rankIn B β) κ.toZFSet)

def OneGame (B C : Z) :=
  ∃ κ : UniversalDet.Ord, κ.toZFSet ∈ B ∧ κ.toZFSet ∈ C ∧ 0 < κ ∧
    ∃ A, Common B C κ.toZFSet A

theorem common_games (w : Bits.Cohen W δ ε H) (p : PairProperties (extension W H) C)
    (e : Escape (extension W H) C) : AllLarge (extension W H) C := by
  have m := w.ground.zfc.1
  obtain ⟨y,r,s⟩ := w.new_play
  obtain ⟨β,b,h⟩ := Obstruction.obstruction w.ground
  obtain ⟨α,a,g⟩ := h Ω₀ m.omega_mem
  refine ⟨β,α,b,a,?_⟩
  intro κ l k
  obtain ⟨t,d,n⟩ := g κ l k y r s
  obtain ⟨v,u⟩ := (p.payoffs _ k.card.1 _).mpr ⟨t,d⟩
  have ne : κ.toZFSet.Nonempty := ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr
    (Ordinal.omega0_pos.trans k.uncountable)⟩
  exact ⟨t,d,n,v,u,fun f => n ((p.winners _ k.card.1 _ t).2.2.1.mp f),
    e.2.2.2.2.2.2.2 _ k.card.1 (isOrdinal_toZFSet _) ne _ t n⟩

theorem all_to_one (p : PairProperties B C) (l : UnboundedExtendibles B) (e : AllLarge B C) :
    OneGame B C := by
  obtain ⟨β,α,_,a,f⟩ := e
  obtain ⟨κ,t,u⟩ := l _ a
  have b := High.big p.generic.1.1 u
  exact ⟨κ,b.card.1,(p.ordinals _).mpr b.card.1,Ordinal.omega0_pos.trans b.uncountable,
    _,f _ t b⟩

def Captured (D W : Z) :=
  ∀ X ∈ W, X.IsOrdinal → ∀ A, IsPayoff W X A → OD W A → A ∈ D

theorem captured (j : Integration.Joint Ω D K W) (g : Unified.ParameterGames D W) :
    Captured D W := by
  intro X v o A a d
  by_cases b : X.Nonempty
  · have all (x : Z) (t : x ∈ W) (h : x.IsOrdinal) : x ∈ D := by
      rw [j.identity]
      exact (V3Invariant.canonical j.zfc j.countable
        (unbounded_supercompacts j.zfc.1 j.exteriorLarge)).ordinals _ t h
    obtain ⟨_,n,φ,f,t,r,l⟩ := d
    exact (g X (all X v o) b _ a n φ f (fun i => all _ (t i) (r i)) l).1
  have h : A = ∅ := by
    ext y
    refine iff_of_false (fun z => ?_) (notMem_empty _)
    obtain ⟨x,_⟩ := a.2 _ z
    exact b ⟨_,(x 0).property⟩
  exact h.symm ▸ j.zf.empty

structure Split (D W B C : Z) : Prop where
  count : (B : Set Z).Countable
  large : UnboundedExtendibles B
  two : Canonical.ContinuumTwo B
  proper : reals W ⊂ reals B
  difference : (V3Invariant.J B) ≠ D
  reals : ∀ X ∈ Collapse.reals B, X ∈ (V3Invariant.J B)
  chosen : Chosen B C
  properties : PairProperties B C
  orders : SameOrders (V3Invariant.J B) B C
  normalB : Many (V3Invariant.J B) B
  normalC : Many (V3Invariant.J B) C
  fifthB : Fifth (V3Invariant.J B) B
  fifthC : Fifth (V3Invariant.J B) C
  simultaneous : ∀ κ, Cutoffs.Measurable W κ → Trace.Simultaneous D W (V3Invariant.J B) B C κ.toZFSet
  internal : Escape B C
  tail : AllLarge B C
  escape : OneGame B C
  negative : ¬ UniversalOD B ∧ ¬ UniversalOD C ∧ ¬ Captured (V3Invariant.J B) B ∧ ¬ Captured (V3Invariant.J B) C

theorem split (j : Integration.Joint Ω D K W) (a : Actual D W G) (ch : CH W)
    (w : Bits.Cohen W δ ε H) (c : Chosen (extension W H) C) :
    Split D W (extension W H) C := by
  have cnt := extension_countable j.countable H
  have m := w.ground.zfc
  have l := w.large_cardinals j.exteriorLarge
  have r := reals_in m.1 (V3Invariant.canonical m cnt (unbounded_supercompacts m.1 l))
  obtain ⟨X,x,n⟩ := w.new_real
  have d : V3Invariant.J (extension W H) ≠ D := fun h => n (j.inner.sub (h ▸ r _ x))
  have u : reals W ⊂ reals (extension W H) := by
    refine ⟨?_,fun h => n (in_space.mp (h x)).2⟩
    intro y i
    exact in_space.mpr ⟨(in_space.mp i).1,w.ground.sub (in_space.mp i).2⟩
  have v := Trace.many j a w
  have t := c.many (Berkeley.sub _) v
  have p := c.pair_properties
  have e := V3Invariant.escape j w.ground l c.identity c.shared
  have g := common_games w p e
  have b := all_to_one p l g
  refine ⟨cnt,l,w.two ch,u,d,r,c,p,c.orders (Berkeley.sub _),v,t,v.fifth m l,
    t.fifth p.zfc p.unbounded,fun _ h => Trace.simultaneous j a w c h,e,g,b,?_⟩
  obtain ⟨κ,i,k,o,A,q,s,y,z,f,h,r⟩ := b
  exact ⟨fun d => y (d κ i o A q s),fun d => h (d κ k o A z f),
    fun d => r (d _ i (isOrdinal_toZFSet _) _ q s),
    fun d => r (d _ k (isOrdinal_toZFSet _) _ z f)⟩

theorem pair_example (j : Integration.Joint Ω D K W) (a : Actual D W G) (g : Unified.ParameterGames D W) :
    CH W ∧ Captured D W ∧ Five D W ∧
      (∃ W', Chosen W W' ∧ PairProperties W W' ∧ SameOrders D W W' ∧ Five D W') ∧
      ∃ δ ε H C, Bits.Cohen W δ ε H ∧ Split D W (extension W H) C := by
  have f := restored_five j a
  have old : OldPlays D W := fun X h x u =>
    f.games.1 (fun i => (x i).val) u (fun i => j.zf.trans _ h (x i).property)
  have ch := actual_ch a old
  obtain ⟨δ,ε,H,w⟩ := Bits.obtain_cohen j.zfc j.countable
  obtain ⟨C,c⟩ := V3Transfer.companion w.ground.zfc (extension_countable j.countable H)
    (w.large_cardinals j.exteriorLarge)
  exact ⟨ch,captured j g,f,V3Transfer.one_model f,δ,ε,H,C,w,split j a ch w c⟩

end
end V3Main
