import Foundations.LiftSequence

/-! Code the entire sequence of membership comparisons below the
small support. Its image records the comparison at every pair of
seeds in the host, including sequences new to the source. -/
namespace UniversalDet.Foundations.Lift
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}

def Tests (Q I ω G z : Z) :=
  ∃ n ∈ ω, ∃ k ∈ ω, Succ n k ∧ ∃ p ∈ I, z = pair n p ∧
    ∃ x ∈ I, ∃ y ∈ I, p = pair x y ∧
    ∃ f ∈ Q, ∃ g ∈ Q, pair k f ∈ G ∧ pair n g ∈ G ∧
      ∃ a ∈ Q, ∃ b ∈ Q, pair x a ∈ f ∧ pair y b ∈ g ∧ a ∈ b

def tests (Q I G : Z) := I.sep (Tests Q I omegaZ G)

theorem tests_small (m : ModelsZF Q) (i : I ∈ Q) (g : G ∈ Q) :
    tests Q I G ∈ ambient Q I := by
  have c : Expressible (fun M (v : Option (Fin 3) → Z) =>
      Tests M (v (some 0)) (v (some 1)) (v (some 2)) (v none)) := by
    unfold Tests Succ
    firstOrder
  exact small_mem (c.sep m i ![I,omegaZ,G] (by
    intro n; fin_cases n; exact i; exact m.omega_mem; exact g)) sep_subset

abbrev listFn (f : ℕ → Term Q I) := seqZ (fun n => (f n).graph)

theorem tests_iff (d : Level omegaZ I) (f : ℕ → Term Q I) (n : ℕ) (p : a ∈ I) :
    pair (natZ n) a ∈ tests Q I (listFn f) ↔ a ∈ matrix I (Member (f (n+1)) (f n)) := by
  constructor
  · intro k
    unfold tests at k
    obtain ⟨_,_,_,_,_,s,_,_,e,_,x,_,y,rfl,_,_,_,_,r,u,_,_,_,_,b,c,l⟩ := mem_sep.mp k
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    obtain rfl := (succ_iff _ _).mp s
    obtain rfl := (seqZ_apply _ _ _).mp r
    obtain rfl := (seqZ_apply _ _ _).mp u
    obtain rfl := ((f (n+1)).entry x).mp b
    obtain rfl := ((f n).entry y).mp c
    exact (matrix_iff x y).mpr l
  intro t
  unfold matrix filterPairs at t
  obtain ⟨x,h,y,k,rfl⟩ := mem_prod.mp (mem_sep.mp t).1
  have e := natZ_in_omega n
  exact mem_sep.mpr ⟨d.2.2 _ (d.trans _ d.1 e) _ p,_,e,_,natZ_in_omega (n+1),
    (succ_iff _ _).mpr rfl,_,p,rfl,_,h,_,k,rfl,_,(f (n+1)).member,_,(f n).member,
    (seqZ_apply _ _ _).mpr rfl,(seqZ_apply _ _ _).mpr rfl,_,(f (n+1)).maps h,_,(f n).maps k,
    (f (n+1)).atPoint h,(f n).atPoint k,(matrix_iff h k).mp t⟩

theorem Scale.tests (d : Scale Q I R J j) (f : ℕ → Term Q I) (u : listFn f ∈ Q)
    (n : ℕ) (p : a ∈ J) :
    pair (natZ n) a ∈ j (Lift.tests Q I (listFn f)) ↔
      a ∈ j (matrix I (Member (f (n+1)) (f n))) := by
  have h := d.dom.trans _ d.dom.1 (natZ_in_omega n)
  have c : Expressible (fun _ (v : Fin 4 → Z) =>
    ∀ x ∈ v 0, pair (v 1) x ∈ v 2 ↔ x ∈ v 3) := by firstOrder
  have r := d.lift (v := ![I,natZ n,Lift.tests Q I (listFn f),
      matrix I (Member (f (n+1)) (f n))]) c (by
    intro k; fin_cases k; exact d.small; exact d.left _ d.small h
    exact tests_small d.source.1 d.lo u
    exact matrix_small d.dom (member_mem d.source.1 d.lo _ _))
  have a' := r.mp (fun _ t => tests_iff d.dom f n t) _ (d.at_target p)
  change pair (j (natZ n)) a ∈ j (Lift.tests Q I (listFn f)) ↔ _ at a'
  rwa [d.fixed _ h] at a'

end
end UniversalDet.Foundations.Lift
