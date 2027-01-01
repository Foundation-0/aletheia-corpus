import Foundations.LiftValue

/-! Łoś's theorem for the shift. A witness at an unrelated seed
is moved to a pair, and existential truth is then projected back. -/
namespace UniversalDet.Foundations.Lift
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}

def env (π : Point Q I J → Z) (h : a ∈ J) (v : ι → Term Q I) (i : ι) :=
  π (on (v i) h)

theorem env_more (π : Point Q I J → Z) (h : a ∈ J) (v : ι → Term Q I) (f : Term Q I) :
    env π h (more f v) = bindVar (π (on f h)) (env π h v) :=
  funext fun i => by cases i <;> rfl

namespace Values
variable {π : Point Q I J → Z} (d : Values Q I R J j D π)
include d

theorem los [fi : Fintype ι] (p : Form ι) (h : a ∈ J) (v : ι → Term Q I) :
    Holds D p (env π h v) ↔ TrueAt j a p v := by
  induction p generalizing fi a with
  | eq i k => exact d.equal.trans (d.toScale.equal_at h v i k)
  | mem i k => exact d.mem.trans (d.toScale.member_at h v i k)
  | pred i =>
    refine ⟨fun u => False.elim u,fun u => ?_⟩
    obtain ⟨_,_,q⟩ := d.toScale.large_some h (Lift.point_mem d.source.1 d.lo (.pred i) v) u
    exact q
  | neg p ih => exact (not_congr (ih h v)).trans (d.toScale.neg h p v).symm
  | conj p q ih ik => exact (and_congr (ih h v) (ik h v)).trans (d.toScale.conj h p q v).symm
  | ex p ih =>
    constructor
    · rintro ⟨z,hz,l⟩
      obtain ⟨f,rfl⟩ := (d.range _).mp hz
      obtain ⟨g,e,_⟩ := d.toScale.first f.inside h f.fn
      choose u k b using fun i => d.toScale.second f.inside h (v i)
      have t := d.toScale.pair_in f.inside h
      have y : env π t u = env π h v := funext fun i => (d.same (k i)).symm
      have r : TrueAt j (pair f.seed a) p.ex u := by
        apply (d.toScale.exists_term t p u).mpr
        refine ⟨g,(ih t _).mp ?_⟩
        rw [env_more,y,← d.same e]
        exact l
      apply d.toScale.drop f.inside h (Lift.point_mem d.source.1 d.lo p.ex u)
        (Lift.point_mem d.source.1 d.lo p.ex v) _ r
      intro x i y l
      have a : Lift.eval u (pair x y) = Lift.eval v y := funext fun n => b n _ i _ l
      rw [a]
      exact fun z => z
    intro t
    obtain ⟨f,u⟩ := (d.toScale.exists_term h p v).mp t
    exact ⟨_,d.maps (on f h),env_more π h v f ▸ (ih h _).mpr u⟩

def shift (x : Z) : Z := by
  classical
  exact if h : x ∈ Q then π (on (Term.const d.source.1 d.lo h) d.cod.1) else ∅

theorem shift_eq (h : x ∈ Q) :
    d.shift x = π (on (Term.const d.source.1 d.lo h) d.cod.1) := by
  rw [shift,dite_eq_left h]

theorem elementary : Elementary (fun _ => False) Q D d.shift := by
  constructor
  · intro x h
    rw [d.shift_eq h]
    exact d.maps _
  intro n p v r
  let u := fun i => Term.const d.source.1 d.lo (r i)
  have e : d.shift ∘ v = env π d.cod.1 u := funext fun i => d.shift_eq (r i)
  have k (x) (i : x ∈ I) : Lift.eval u x = v :=
    funext fun a => Term.const_value d.source.1 d.lo (r a) i
  change Holds Q p v ↔ Holds D p (d.shift ∘ v)
  rw [e,d.los]
  constructor
  · intro l
    exact d.toScale.large_all d.cod.1 (fun x i => by rwa [k _ i])
  intro t
  obtain ⟨_,i,g⟩ := d.toScale.large_some d.cod.1 (Lift.point_mem d.source.1 d.lo p u) t
  rwa [k _ i] at g

end Values
end
end UniversalDet.Foundations.Lift
