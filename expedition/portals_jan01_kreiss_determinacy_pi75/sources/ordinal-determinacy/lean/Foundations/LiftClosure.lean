import Foundations.LiftBuild

/-! Lift a whole sequence of values by choosing their representatives
in the enclosing model. In the new model, apply the shifted list of
functions to the original sequence of seeds. -/
namespace UniversalDet.Foundations.Lift
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}

namespace Built
variable {l : Z → Z} (bld : Built M Q I R J j D l)
include bld

theorem choose {x : ℕ → Z} (h : seqZ x ∈ M) (p : ∀ n, x n ∈ D) :
    ∃ f : ℕ → Point Q I J, seqZ (fun n => (f n).code) ∈ M ∧ ∀ n, l (f n).code = x n := by
  let T : Forcing.Binary (Fin 3) := fun _ v n t =>
    ∃ y ∈ v 0, pair n y ∈ v 1 ∧ pair t y ∈ v 2
  have c : Forcing.Definable T := by intro β v n t; unfold T; firstOrder
  have m := bld.model.1
  have s := terms_mem m bld.src bld.values.lo bld.support
  have w := relation_mem m c (v := ![D,seqZ x,graphOn (terms Q I J) l])
    (by intro n; fin_cases n; exact bld.target; exact h; exact bld.graph) m.omega_mem s
  obtain ⟨G,g,t,k⟩ := Omega.select bld.model m.omega_mem s w (by
    intro n i
    obtain ⟨n,rfl⟩ := omegaZ_cases i
    obtain ⟨f,e⟩ := (bld.values.range _).mp (p n)
    exact ⟨_,f.mem,relation_iff.mpr ⟨i,f.mem,_,p n,(seqZ_apply _ _ _).mpr rfl,
      pair_graphOn.mpr ⟨f.mem,e.symm⟩⟩⟩)
  obtain ⟨r,rfl⟩ := isFunc_iff_play.mp t
  choose f e using fun n => point_of (r n).property
  refine ⟨f,by simp_rw [e]; exact g,?_⟩
  intro n
  obtain ⟨_,_,_,_,a,b⟩ := relation_iff.mp (k ((at_nat r n).mpr rfl))
  rw [e]
  exact (pair_graphOn.mp b).2.symm.trans ((seqZ_apply _ _ _).mp a).symm

theorem closed (q : Lift.Closed M Q) (s : Lift.Closed M J) : Lift.Closed M D := by
  intro x h p
  obtain ⟨f,g,k⟩ := bld.choose h p
  obtain ⟨u,v⟩ := coordinates bld.model.1 g
  let d := bld.values
  let F := fun n => (f n).fn.graph
  let A := fun n => (f n).seed
  have y : seqZ F ∈ Q := q _ u (fun n => (f n).fn.member)
  have z : seqZ A ∈ D := d.transitive _ (show J ∈ D by rw [← d.support]; exact d.elementary.maps d.lo)
    (s _ v (fun n => (f n).inside))
  let T : Forcing.Binary (Fin 2) := fun W v i y =>
    ∃ a ∈ W, ∃ b ∈ W, pair i a ∈ v 0 ∧ pair i b ∈ v 1 ∧ pair a y ∈ b
  have c : Forcing.Definable T := by intro β v n t; unfold T; firstOrder
  have l' : UniqueValues (seqZ F) := by
    intro i a b r t
    obtain ⟨n,e⟩ := mem_range.mp r
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact (seqZ_apply F n _).mp t
  have m := d.source.1
  have e := d.elementary
  apply Lift.sequence d.model.1 c (v := ![seqZ A,d.shift (seqZ F)])
    (by intro n; fin_cases n; exact z; exact e.maps y) _ p
  intro n w _
  have l : pair (natZ n) (d.shift (F n)) ∈ d.shift (seqZ F) := by
    have t := e.entry m.trans d.transitive y ((seqZ_apply F n _).mpr rfl)
    rwa [d.fixed_low (d.dom.trans _ d.dom.1 (natZ_in_omega n))] at t
  have t : pair (A n) (x n) ∈ d.shift (F n) := by
    rw [← k]
    exact d.application (f n).fn (f n).inside
  constructor
  · rintro ⟨_,_,_,_,r,u,b⟩
    obtain rfl := (seqZ_apply A n _).mp r
    obtain rfl := e.unique m.trans d.transitive y l' l u
    exact e.unique m.trans d.transitive (f n).fn.member (isFunc_unique (f n).fn.fn) t b
  rintro rfl
  have r := (seqZ_apply A n _).mpr rfl
  exact ⟨_,snd_in d.transitive (d.transitive _ z r),_,e.maps (f n).fn.member,r,l,t⟩

end Built
end
end UniversalDet.Foundations.Lift
