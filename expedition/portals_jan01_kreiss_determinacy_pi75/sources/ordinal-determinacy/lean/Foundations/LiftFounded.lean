import Foundations.LiftTests

/-! Any internal descending chain on the presentation would reflect
to a sequence of evaluations descending in actual membership. -/
namespace UniversalDet.Foundations.Lift
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}

def Descent (I ω T : Z) :=
  ∃ s ∈ I, IsFunc ω I s ∧ ∀ n ∈ ω, ∃ k ∈ ω, Succ n k ∧
    ∃ x ∈ I, ∃ y ∈ I, pair k x ∈ s ∧ pair n y ∈ s ∧ ∃ p ∈ I, p = pair x y ∧ pair n p ∈ T

theorem descent_code : Expressible (fun _ (v : Fin 3 → Z) => Descent (v 0) (v 1) (v 2)) := by
  unfold Descent Succ
  firstOrder

theorem impossible (d : Level omegaZ I) (f : ℕ → Term Q I) :
    ¬ Descent I omegaZ (Lift.tests Q I (listFn f)) := by
  rintro ⟨_,_,h,k⟩
  obtain ⟨x,rfl⟩ := isFunc_iff_play.mp h
  let y := fun n => (f n).get (x n).val
  have l (n : ℕ) : y (n+1) ∈ y n := by
    obtain ⟨_,_,s,_,a,_,b,u,t,_,i,rfl,r⟩ := k _ (natZ_in_omega n)
    obtain rfl := (succ_iff _ _).mp s
    obtain rfl := (at_nat x _).mp u
    obtain rfl := (at_nat x _).mp t
    exact (matrix_iff a b).mp ((tests_iff d f n i).mp r)
  have no (z : Z) (n : ℕ) (e : y n = z) : False := by
    induction z using ZFSet.inductionOn generalizing n with
    | _ z ih => exact ih _ (show y (n+1) ∈ z by rw [← e]; exact l n) (n+1) rfl
  exact no _ 0 rfl

theorem Scale.no_descent (d : Scale Q I R J j) (f : ℕ → Point Q I J)
    (u : listFn (fun n => (f n).fn) ∈ Q) (v : seqZ (fun n => (f n).seed) ∈ J)
    (b : ∀ n, Lift.Belongs j (f (n+1)) (f n)) : False := by
  let g := fun n => (f n).fn
  have e := d.lift (v := ![I,omegaZ,Lift.tests Q I (listFn g)]) descent_code (by
    intro n; fin_cases n; exact d.small; exact d.left _ d.small d.dom.1
    exact tests_small d.source.1 d.lo u)
  apply impossible d.dom g
  apply e.mpr
  change Descent (j I) (j omegaZ) (j (Lift.tests Q I (listFn g)))
  rw [d.image,d.fixed _ d.dom.1]
  let p : Play (Letter J) := fun n => ⟨_,(f n).inside⟩
  refine ⟨_,v,play_isFunc p,?_⟩
  intro n h
  obtain ⟨n,rfl⟩ := omegaZ_cases h
  have l := d.pair_in (f (n+1)).inside (f n).inside
  exact ⟨_,natZ_in_omega (n+1),(succ_iff _ _).mpr rfl,_,(f (n+1)).inside,_,(f n).inside,
    (seqZ_apply _ _ _).mpr rfl,(seqZ_apply _ _ _).mpr rfl,_,l,rfl,(d.tests g u n l).mpr (b n)⟩

theorem Scale.founded (d : Scale Q I R J j) (m : ModelsZF M)
    (g : graphOn (ambient Q I) j ∈ M) (q : Lift.Closed M Q) (s : Lift.Closed M J) :
    Lift.Founded M (terms Q I J) (rel M Q I J (graphOn (ambient Q I) j)) := by
  intro x h b
  choose f e using fun n => point_of (x n).property
  have z : seqZ (fun n => pair (f n).fn.graph (f n).seed) ∈ M := by
    change seqZ (fun n => (f n).code) ∈ M
    simp_rw [e]
    exact h
  obtain ⟨a,v⟩ := coordinates m z
  apply d.no_descent f (q _ a (fun n => (f n).fn.member)) (s _ v (fun n => (f n).inside))
  intro n
  rw [← d.rel_iff m g,e,e]
  exact b n

end
end UniversalDet.Foundations.Lift
