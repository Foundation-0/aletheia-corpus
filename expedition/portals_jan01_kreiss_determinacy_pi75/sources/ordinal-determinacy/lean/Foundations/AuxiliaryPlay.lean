import Foundations.AuxiliaryControl

/-! A play consistent with the closed policy has literal histories
and successful responses, even when the infinite play is new. -/
namespace UniversalDet.Foundations.Auxiliary
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion
variable {M I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}

variable {ans : Letter (Inputs M K) → Letter K} {reply : Letter (Inputs M K) → Letter X}
  {next : Letter (Inputs M K) → Letter X → Letter (Positions M K)}

structure Controller (d : Game M K X U F) (ans : Letter (Inputs M K) → Letter K)
    (reply : Letter (Inputs M K) → Letter X)
    (next : Letter (Inputs M K) → Letter X → Letter (Positions M K)) : Prop where
  policy : ∀ b v, safe M K X U b.val v.val (ans (packed (M := M) (K := K) b v)).val
    (reply (packed b v)).val
  step : ∀ l v x, let r := packed (state d l) v
    (next r x).val = posZ (l ++ [note d v (ans r) x])

theorem Game.control (d : Game M K X U F) :
    ∃ ans reply next, Controller d ans reply next ∧ letterZ reply ∈ M ∧
      ∃ H ∈ M, Machine.Table H next := by
  obtain ⟨G,g,h⟩ := d.choose
  obtain ⟨f,k,u⟩ := select_pair h.1
  have one (r : Letter (Inputs M K)) (x : Letter X) :
      ∃ q : Letter (Positions M K), ∀ t, pair (pair r.val x.val) t ∈ table M K X G ↔ q.val = t := by
    obtain ⟨a,ha,z,hz,e⟩ := mem_prod.mp r.property
    obtain ⟨l,rfl⟩ := as_list ha
    let v : Letter K := ⟨_,hz⟩
    have eq : r = packed (state d l) v := Subtype.ext e
    subst r
    exact ⟨state d _,d.transition h u l v x⟩
  choose next b using one
  refine ⟨f,k,next,⟨fun a v => h.2 _ a.property _ v.property _ _ (u (packed a v)),?_⟩,
    projection d.model.1 (d.model.1.product d.board d.large) d.large d.visible g h.1 u,
    _,d.table_mem g,b⟩
  intro l v x r
  exact ((d.transition h u l v x _).mp ((b r x _).mpr rfl)).symm

variable {d : Game M K X U F} {x : Play (Letter X)}
  {r : Play (Letter (Positions M K))} {v : Play (Letter K)}

def records (d : Game M K X U F) (ans : Letter (Inputs M K) → Letter K)
    (x : Play (Letter X)) (r : Play (Letter (Positions M K))) (v : Play (Letter K)) (n : ℕ) :=
  note d (v n) (ans (packed (r n) (v n))) (x n)

theorem Controller.play (h : Controller d ans reply next)
    (o : (state d []).val ∉ openSet M K X U)
    (c : Machine.Executes (legal M K X U) (state d []) reply next x r v) (n : ℕ) :
    (r n).val = posZ (prefixAt (records d ans x r v) n) ∧
      (r n).val ∉ openSet M K X U := by
  induction n with
  | zero => rw [c.1]; exact ⟨by simp [prefixAt,state],o⟩
  | succ n ih =>
    let l := prefixAt (records d ans x r v) n
    have e : r n = state d l := Subtype.ext ih.1
    have step : (r (n+1)).val = posZ (l ++ [records d ans x r v n]) := by
      rw [(c.2 n).2.2]
      unfold records
      rw [e]
      exact h.step l _ _
    refine ⟨by rw [Search.prefix_succ]; exact step,?_⟩
    intro j
    apply (h.policy (r n) (v n) ih.2 (c.2 n).1).2 _ (x n).property
    · intro a
      rw [ih.1,Arena.owner_iff d.model.1 d.large,Search.prefix_length] at a
      exact congrArg Subtype.val ((c.2 n).2.1 a)
    · refine ⟨_,(records d ans x r v n).property,
        (record_iff d.cut (ans (packed (r n) (v n))).property (d.sub (x n).property)).mpr rfl,
        _,j,?_⟩
      rw [ih.1]
      exact (Arena.extend_iff d.model.1 l (records d ans x r v n)).mpr step.symm

end
end UniversalDet.Foundations.Auxiliary
