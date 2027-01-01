import SupportBase.Lift

namespace VerificationMaster.Support
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Foundations Foundations.Construct Literature Literature.Reduction
variable {fixed : Bool}
variable {W D H X I K L F U A B C i j x y z f g : Z} {α β : Ord}
set_option maxHeartbeats 1300000

variable {a b c d k l p q u v Y G w t : Z} {r : Family D}

theorem lift (m : ModelsZF D) (h : Y ∈ D) (e : G ∈ D) (u : UniqueValues G) :
    Uses D (fun r => ∀ {a b c d w}, Represents fixed r Y a → Represents fixed r Y b →
      Represents fixed r Y c → Represents fixed r Y d → w ∈ Y → pair (args a b c d) w ∈ G →
      Represents fixed r Y w) := by
  apply (Uses.one (curry_mem m h e)).gives
  rintro r s h' _ _ _ _ w ⟨a,ha,i,x,hx,hx',rfl⟩ ⟨b,hb,j,y,hy,hy',rfl⟩
    ⟨c,hc,k,z,hz,hz',rfl⟩ ⟨d,hd,l,v,hv,hv',rfl⟩ hw p
  have e1 := Family.graph_app s h' i ha
  have e2 := Family.graph_app s e1 j hb
  have e3 := Family.graph_app s e2 k hc
  have e4 := Family.graph_app s e3 l hd
  have pick : ∃ t ∈ Cantor D, (fixed = true → t = ∅) ∧
      Game.col D (natZ 0) t = x ∧ Game.col D (natZ 1) t = y ∧
      Game.col D (natZ 2) t = z ∧ Game.col D (natZ 3) t = v := by
    by_cases h0 : fixed = true
    · have empty (n : ℕ) : Game.col D (natZ n) ∅ = ∅ := by ext; simp [Game.col]
      exact ⟨_,mem_powers.mpr ⟨m.empty,empty_subset _⟩,fun _ => rfl,
        (empty _).trans (hx' h0).symm,(empty _).trans (hy' h0).symm,
        (empty _).trans (hz' h0).symm,(empty _).trans (hv' h0).symm⟩
    obtain ⟨t,ht,k⟩ := four m hx hy hz hv
    exact ⟨_,ht,fun f => (h0 f).elim,k⟩
  obtain ⟨t,ht,ht',q1,q2,q3,q4⟩ := pick
  refine ⟨_,apply_mem m h e ha hb hc hd,e4,_,ht,ht',apply_value u (apply_edge.mpr ⟨ht,hw,?_⟩)⟩
  rwa [read,q1,q2,q3,q4]

abbrev Op := Z → Z → Z → Z → Z → Prop
def Graph (R : Op) (Y : Z) :=
  (prod (prod (prod Y Y) (prod Y Y)) Y).sep fun p =>
    ∃ a ∈ Y, ∃ b ∈ Y, ∃ c ∈ Y, ∃ d ∈ Y, ∃ y ∈ Y, p = pair (args a b c d) y ∧ R a b c d y

def Code (D : Z) (R : Op) :=
  ∀ {ι : Type} [Fintype ι] (a b c d x : ι), Boundary.Rel D fun v =>
    R (v a) (v b) (v c) (v d) (v x)
variable {R : Op}

theorem graph_mem' (m : ModelsZF D) (h : Y ∈ D) (p : Code D R) : Graph R Y ∈ D := by
  have k := m.product h h
  unfold Graph args
  apply Rel.sep m (m.product (m.product k k) h)
  model
  apply p

theorem unique_graph (p : ∀ {a b c d x y}, a ∈ Y → b ∈ Y → c ∈ Y → d ∈ Y →
    x ∈ Y → y ∈ Y → R a b c d x → R a b c d y → x = y) :
    UniqueValues (Graph R Y) := by
  intro i x y h k
  obtain ⟨_,_,ha,_,hb,_,hc,_,hd,_,hx,e,v⟩ := mem_sep.mp h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hy,f,w⟩ := mem_sep.mp k
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  obtain ⟨a,rfl⟩ := pair_inj.mp f
  obtain ⟨b,c⟩ := pair_inj.mp a
  obtain ⟨rfl,rfl⟩ := pair_inj.mp b
  obtain ⟨rfl,rfl⟩ := pair_inj.mp c
  exact p ha hb hc hd hx hy v w

end
end VerificationMaster.Support
