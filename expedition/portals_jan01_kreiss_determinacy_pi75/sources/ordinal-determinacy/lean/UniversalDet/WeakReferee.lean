import UniversalDet.WeakName

/-! The single internal instruction table, the lower bound for a
completed referee transcript, and the winning assertion. -/
namespace UniversalDet.Weak
noncomputable section
open ZFSet Forcing Search.Code Iteration
variable {D M W X A P R G U B t p q τ H : Z} {b : Seat}

namespace Witness
variable (w : Witness D X A b)

def transition (M L B X R T p a : Z) :=
  ∃ l ∈ L, ∃ r ∈ B, ∃ q ∈ B, ∃ x ∈ X, p = pair l r ∧ a = pair q x ∧
    relates R q r ∧ ∃ z ∈ M, z = pair l x ∧ pair z q ∈ T

def rule := filterPairs (prod (prod (histories D omegaZ X) w.state) (prod w.state X))
  (transition D (histories D omegaZ X) w.state X w.R w.positive)

theorem rule_mem : w.rule ∈ D := by
  have m := w.base.model
  have hist := histories_mem m m.omega_mem w.letters
  have u := m.product (m.product hist w.state_mem) (m.product w.state_mem w.letters)
  let v := ![histories D omegaZ X,w.state,X,w.R,w.positive]
  have hv : InModel D v := by
    intro i
    fin_cases i
    · exact hist
    · exact w.state_mem
    · exact w.letters
    · exact w.base.order.order
    · exact w.positive_mem
  let a := fun i : Fin 5 => some (some (some i))
  have h : Expressible (fun M (v : Option (Option (Option (Fin 5))) → Z) =>
      transition M (v (a 0)) (v (a 1)) (v (a 2)) (v (a 3)) (v (a 4))
        (v (some none)) (v none)) := by
    unfold transition relates
    firstOrder
  obtain ⟨φ,ok⟩ := h
  apply m.filter u _ v hv φ
  intro k hk y hy z hz
  exact ok _ m.trans _ _ (((hv.cons (m.trans _ u hz)).cons hk).cons hy)

theorem request_iff (l : List (Letter X)) (r : Letter w.state) {q x : Z} :
    pair q x ∈ request w.state X w.rule (posZ l) r.val ↔
      q ∈ w.state ∧ x ∈ X ∧ relates w.R q r.val ∧ pair (pair (posZ l) x) q ∈ w.positive := by
  rw [request,mem_sep,pair_mem_prod,rule,pair_filterPairs]
  constructor
  · rintro ⟨⟨hq,hx⟩,_,a,_,s,_,t,_,y,_,e,k,u,z,_,rfl,h⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp k
    exact ⟨hq,hx,u,h⟩
  · rintro ⟨hq,hx,le,h⟩
    have hi := w.hist l
    exact ⟨⟨hq,hx⟩,pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨hi,r.property⟩,pair_mem_prod.mpr ⟨hq,hx⟩⟩,
      _,hi,_,r.property,_,hq,_,hx,rfl,rfl,le,_,
      w.base.model.trans _ w.bound_mem (pair_mem_prod.mpr ⟨hi,hx⟩),rfl,h⟩

def program : Program D X where
  state := w.state
  start := ⟨w.start,w.first⟩
  rule := w.rule
  states := w.state_mem
  instructions := w.rule_mem
  total := by
    intro l r
    obtain ⟨q,hq,x,hx,k⟩ := w.reply l r
    exact ⟨_,(w.request_iff l r).mpr ⟨hq,hx,k⟩⟩

variable {w} {x : Play (Letter X)} {r : Play (Letter w.program.state)}

theorem step (a : w.program.Transcript b x r) (n : ℕ) :
    relates w.R (r (n+1)).val (r n).val := by
  by_cases own : turn n = b
  · exact ((w.request_iff _ _).mp ((a.2 n).1 own)).2.2.1
  · rw [(a.2 n).2 own]
    exact w.base.reflexive (mem_sep.mp (show (r n).val ∈ w.state from (r n).property)).1

theorem through_all (a : w.program.Transcript b x r) (hr : playZ r ∈ D) :
    ∃ G, Generic D w.P w.R G ∧ w.start ∈ G ∧ ∀ n, (r n).val ∈ G := by
  have inP (n : ℕ) : (r n).val ∈ w.P :=
    (mem_sep.mp (show (r n).val ∈ w.state from (r n).property)).1
  let f : Play (Letter w.P) := fun n => ⟨_,inP n⟩
  obtain ⟨p,hp,k⟩ := w.closed f hr (step a)
  obtain ⟨G,g,h⟩ := w.base.through w.cnt hp
  have hits (n : ℕ) := g.upward _ h _ (inP n) (k n)
  exact ⟨G,g,w.old g (r 0).property (hits 0),hits⟩

theorem wins (w : Witness D X A b) : w.program.Wins b A := by
  intro x hx r hr a
  obtain ⟨G,g,h,hit⟩ := through_all a hr
  apply (w.sound G g h).play (w.base.zf g) (w.base.ground g w.letters)
    x (w.base.ground g hx)
  intro i hi
  have y := ((w.request_iff _ _).mp ((a.2 i).1 hi)).2.2.2
  have k : pair (posZ (prefixAt x i)) (x i).val ∈ bound D X :=
    pair_mem_prod.mpr ⟨w.hist _,(x i).property⟩
  exact ((w.table_for g).truth _ k).mpr ⟨_,hit (i+1),y⟩

end Witness

end
end UniversalDet.Weak
