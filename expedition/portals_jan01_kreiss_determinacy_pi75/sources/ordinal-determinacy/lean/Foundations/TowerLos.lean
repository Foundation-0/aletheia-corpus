import Foundations.TowerCollapse

/-! Łoś's theorem for the transitive target and the canonical elementary
map. The rank of values of representatives is unrestricted. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
variable {f h l : Rep M κ}

namespace Founded
variable (w : Founded M κ g)

theorem los [fi : Fintype ι] (p : Form ι) (v : ι → Rep M κ) :
    Holds w.target p (w.value ∘ v) ↔ Truth M κ g p v := by
  induction p generalizing fi with
  | eq i j => exact w.eq_value
  | mem i j => exact w.mem_value
  | pred i =>
    refine ⟨fun k => False.elim k,fun t => ?_⟩
    obtain ⟨_,_,e⟩ := Event.some w.toRun t
    exact e
  | neg p ih => exact (not_congr (ih v)).trans (w.toRun.neg p v).symm
  | conj p q r s => exact (and_congr (r v) (s v)).trans (w.toRun.conj p q v).symm
  | ex p ih =>
    rw [w.toRun.exists_rep]
    have e (f : Rep M κ) : w.value ∘ cons f v = bindVar (w.value f) (w.value ∘ v) :=
      funext fun i => by cases i <;> rfl
    constructor
    · rintro ⟨x,hx,t⟩
      obtain ⟨f,rfl⟩ := w.target_iff.mp hx
      exact ⟨f,(ih _).mp (by rwa [e])⟩
    rintro ⟨f,h⟩
    exact ⟨_,w.target_iff.mpr ⟨f,rfl⟩,by rw [← e]; exact (ih _).mpr h⟩

def map (x : Z) : Z := by
  classical
  exact if h : x ∈ M then w.value (Rep.constant w.model.1 w.card h) else ∅

theorem map_eq (h : x ∈ M) : w.map x = w.value (Rep.constant w.model.1 w.card h) := by
  rw [map,dite_eq_left h]

theorem elem : Elementary (fun _ => False) M w.target w.map := by
  constructor
  · exact fun _ h => w.target_iff.mpr ⟨_,(w.map_eq h).symm⟩
  intro n p v hv
  let b := fun i => Rep.constant w.model.1 w.card (hv i)
  have e : w.map ∘ v = w.value ∘ b := funext fun i => w.map_eq (hv i)
  have k (a) (ha : a ∈ Samples M κ) : interpret b a = v :=
    funext fun i => Rep.get_const w.model.1 w.card (hv i) ha
  change Holds M p v ↔ Holds w.target p (w.map ∘ v)
  rw [e,w.los]
  constructor
  · intro h
    exact w.toRun.always (fun _ t => by rwa [k _ t])
  intro h
  obtain ⟨a,ha,l⟩ := Event.some w.toRun h
  rwa [k _ ha] at l

theorem seed_test (hx : X ∈ rankIn M κ) (ha : A ∈ M) (d : A ⊆ CountableIn M X) :
    w.value (Rep.seed w.model.1 hx) ∈ w.map A ↔ pair X A ∈ g := by
  rw [w.map_eq ha,w.mem_value]
  apply w.toRun.event hx ha d
  intro a t
  rw [Rep.get_const _ _ _ t,Rep.get_seed _ _ t]

end Founded
end
end UniversalDet.Foundations.Tower
