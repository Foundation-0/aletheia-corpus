import Comparison.Branch

/-! Every pair in a legal Empty move gives a node. A tuple extending
a retained tuple one round later gives a child of that node. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion Tape
namespace Tuples
variable {R S P n k j x y p q r l G O E N : Z} {w : Weak.Program D X}

variable {u : Tape.Stream w.state X} {i₀ n₀ : ℕ}

theorem token_read (u : Tape.Stream B X) {q : Z}
    (h : Token D (posZ (prefixAt u n₀)) (natZ i₀) b R) :
    i₀ < n₀ ∧ state q u (i₀+1) = b ∧ (visible u i₀).val = R := by
  obtain ⟨_,_,rfl,e⟩ := h
  obtain ⟨j,k,g⟩ := (Match.history_mem _ _ _).mp e
  obtain ⟨a,t⟩ := pair_inj.mp g
  obtain rfl := natZ_inj.mp a
  exact ⟨k,pair_inj.mp ((entry u q i₀).symm.trans t.symm)⟩

theorem fits_earlier {x : Play (Letter X)} (ha : a ∈ I) (s : Shrinks x) (g : Grows I P x)
    (lt : i₀ ≤ n₀) (f : Fits P a t (x n₀).val) : Fits P a t (x i₀).val := by
  induction lt with
  | refl => exact f
  | @step n _ ih =>
    apply ih
    obtain ⟨r,hr,k,v⟩ := f
    by_cases e : turn n = .first
    · exact ⟨_,hr,s n e k,v⟩
    · obtain ⟨b,hb,h,p,_⟩ := g n e _ ha _ hr k
      exact ⟨_,hb,h,fun z hz => v _ (p z hz)⟩

theorem valid_on (m : ModelsZF D) (hx : X ∈ D) (ha : a ∈ I) (ht : t ∈ Positions D Y)
    (ok : Respects w .first u) (s : Shrinks (visible u)) (g : Grows I (Positions D Y) (visible u))
    (e : pair a t ∈ (visible u n₀).val) :
    Certified w I Y (posZ (prefixAt u (n₀+1))) a t := by
  intro i hi b _ R _ f
  obtain ⟨k,rfl⟩ := omegaZ_cases hi
  obtain ⟨lt,rfl,rfl⟩ := token_read u (q := w.start.val) f
  refine ⟨fits_earlier ha s g (Nat.le_of_lt_succ lt) ⟨_,ht,e,fun _ l => l⟩,?_,?_⟩
  · intro j _ z d _ S _ t
    obtain rfl := (succ_iff _ _).mp z
    obtain ⟨_,rfl,rfl⟩ := token_read u (q := w.start.val) t
    exact ⟨fun h _ a => s k ((Weak.Device.round_iff m k).mp h) a,
      fun h => g k (fun r => h ((Weak.Device.round_iff m k).mpr r))⟩
  · intro h _ sub l hl r hr v
    have eq := Match.agree v.1 (Match.history u k)
      (isFunc_iff.mp (Match.history u (n₀+1))).2.1 (fun _ z => sub _ z) (shorter u lt.le)
    subst h
    obtain ⟨_,rfl,rfl⟩ := (view_iff u k).mp v
    refine ⟨?_,fun h => (ok k).2 (fun r => h ((Weak.Device.round_iff m k).mpr r))⟩
    intro h
    exact ⟨_,m.ordered hl (m.trans _ w.states hr),_,
      m.trans _ (m.product w.states hx) (u k).property,rfl,entry _ _ _,
      (ok k).1 ((Weak.Device.round_iff m k).mp h)⟩

variable {w' : Weak.Program D (moves D I Y U)} {v : Tape.Stream w'.state (moves D I Y U)}

theorem stage_on (c : Arena D I Y U) (ok : Respects w' .first v)
    (s : Shrinks (visible v)) (g : Grows I (Positions D Y) (visible v))
    (even : turn n₀ = .first) (e : pair a t ∈ (visible v n₀).val) :
    pair (posZ (prefixAt v (n₀+1))) (pair a t) ∈ stages w' I Y := by
  have m := c.zf
  have hx := moves_mem c
  have hb := m.product w'.states hx
  have k := (data (visible v n₀).property).2 e
  obtain ⟨ha,ht⟩ := pair_mem_prod.mp k
  have ht' := m.trans _ (positions_in m c.domain) ht
  unfold stages
  refine mem_sep.mpr ⟨pair_mem_prod.mpr ⟨position m hb _,k⟩,
    _,posZ_internal m hb _,_,ha,_,ht,_,m.ordered (m.trans _ c.index ha) ht',rfl,rfl,?_,
    valid_on m hx ha ht ok s g e⟩
  exact ⟨_,(Weak.Device.round_iff m n₀).mpr even,_,natZ_in_omega (n₀+1),
    (succ_iff _ _).mpr rfl,Match.history v _,_,state_mem w'.start.property v _,
    _,(visible v n₀).property,real_token m hx v (history_at v (Nat.lt_succ_self n₀)),e⟩

theorem edge_on (c : Arena D I Y U) (ok : Respects w' .first v)
    (sh : Shrinks (visible v)) (g : Grows I (Positions D Y) (visible v))
    (even : turn n₀ = .first) (even' : turn (n₀+2) = .first)
    (e : pair a s ∈ (visible v n₀).val) (f : pair a t ∈ (visible v (n₀+2)).val)
    (l : Prolong s t) :
    pair (pair (posZ (prefixAt v (n₀+1))) (pair a s))
      (pair (posZ (prefixAt v (n₀+3))) (pair a t)) ∈ children w' I Y := by
  have k := stage_on c ok sh g even e
  have u := stage_on c ok sh g even' f
  have m := c.zf
  have hb := m.product w'.states (moves_mem c)
  have ht := m.product c.index (positions_in m c.domain)
  have a₁ := (data (visible v n₀).property).2 e
  have a₂ := (data (visible v (n₀+2)).property).2 f
  have one := Match.history v (n₀+1)
  have two := Match.history v (n₀+3)
  unfold children
  refine pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨k,u⟩,_,posZ_internal m hb _,_,posZ_internal m hb _,
    _,(pair_mem_prod.mp a₁).1,_,(pair_mem_prod.mp a₁).2,_,(pair_mem_prod.mp a₂).2,
    _,m.trans _ ht a₁,_,m.trans _ ht a₂,rfl,rfl,rfl,rfl,⟨fun _ z => shorter v (by omega) z,?_⟩,l,
    _,natZ_in_omega (n₀+1),_,natZ_in_omega (n₀+2),_,natZ_in_omega (n₀+3),
    (succ_iff _ _).mpr rfl,(succ_iff _ _).mpr rfl,one,two⟩
  intro eq
  rw [eq] at one
  have := natZ_inj.mp (Iteration.equal_length one two)
  omega

end Tuples

end
end UniversalDet.TA
