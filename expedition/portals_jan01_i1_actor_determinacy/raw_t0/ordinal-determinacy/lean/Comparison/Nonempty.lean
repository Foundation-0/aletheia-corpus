import Comparison.Defense

/-! Eliminate Empty. Take the least rank occurring anywhere in the
common fiber just after an Empty move. The following Empty move
forces a strictly smaller rank there. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion Tape
namespace Tuples
variable {R S P n k j x y p q r l G O E N : Z} {w : Weak.Program D X}

variable {e : Weak.Program D (moves D I Y U)}

theorem descent_impossible (c : Arena D I Y U) (hf : F ∈ D)
    (rk : Ranking (nodes D I Y e.state (moves D I Y U)) (children e I Y) G F)
    (y : Tape.Stream e.state (moves D I Y U)) (hy : playZ y ∈ D) (ok : Respects e .first y)
    (policy : Policy D I Y G F y) (g : Grows I (Positions D Y) (visible y)) : False := by
  let x := visible y
  have m := c.zf
  have hx := moves_mem c
  obtain ⟨i,hi,hit⟩ := common c x (visible_mem m e.states hx y hy)
  let P := Positions D Y
  let p := fun n => posZ (prefixAt y (n+1))
  have label (n : ℕ) (t : Z) (ht : t ∈ P) :
      ∃ k ∈ G, pair (pair (p n) (pair i t)) k ∈ F :=
    (isFunc_iff.mp rk.fn).2.2 _ (pair_mem_prod.mpr
      ⟨position m (m.product e.states hx) _,pair_mem_prod.mpr ⟨hi,ht⟩⟩)
  let occurs := fun k => k ∈ G ∧ ∃ n, turn n = .first ∧ ∃ t ∈ P, pair i t ∈ (x n).val ∧
    pair (pair (p n) (pair i t)) k ∈ F
  obtain ⟨s₀,h₀,a₀⟩ := hit 0
  obtain ⟨k₀,kG,l₀⟩ := label 0 s₀ h₀
  obtain ⟨k,⟨hk,n,even,t,ht,a,l⟩,least⟩ := ZFSet.mem_wf.has_min {k | occurs k}
    ⟨k₀,kG,0,rfl,s₀,h₀,a₀,l₀⟩
  have odd : turn (n+1) ≠ .first := fun h => (next_turn n).mp h even
  have even' := (next_turn (n+1)).mpr odd
  obtain ⟨z,hz,b⟩ := hit (n+2)
  obtain ⟨s,hs,f,inc⟩ := g _ odd i hi z hz b
  obtain ⟨d,r,hr,val,small⟩ := (policy n even i hi s hs).mp f
  have eq : r = k := by
    rcases (rk.ord.mem hr).mem_trichotomous (rk.ord.mem hk) with u|u|u
    · exact (least r ⟨hr,n,even,s,hs,d,(rated_iff m hf).mp val⟩ u).elim
    · exact u
    · exact (small k u t ht a ((rated_iff m hf).mpr l)).elim
  subst r
  have edge := edge_on c ok policy.shrinks g even even' d b inc
  obtain ⟨j,hj,tag⟩ := label (n+2) z hz
  exact least j ⟨hj,n+2,even',z,hz,b,tag⟩ (rk.decreases edge ((rated_iff m hf).mp val) tag)

theorem empty_loses (c : Arena D I Y U) : ¬ Weak.Can D (moves D I Y U) (game D I Y U) .first := by
  rintro ⟨e,h⟩
  have m := c.zf
  have hx := moves_mem c
  obtain ⟨G,hg,F,hf,rk⟩ := rank_exists m c.dc (nodes_mem m c.index c.domain e.states hx)
    (children_mem m c.index c.domain hx e) (no_path c h)
  obtain ⟨y,hy,ok,p⟩ := defense c hg hf rk
  have result := finish m hx e.states hx h (fun _ a => a) (fun _ a => a) y hy ok
  exact descent_impossible c hf rk y hy ok p (first m result p.shrinks).1

theorem nonempty_wins (c : Arena D I Y U) (ta : Weak.Universal D) :
    ∃ w : Weak.Program D (moves D I Y U), w.Wins .second (game D I Y U) :=
  (ta _ (moves_mem c) ⟨_,opening c⟩ _ (game_mem c)).resolve_left (empty_loses c)

end Tuples

end
end UniversalDet.TA
