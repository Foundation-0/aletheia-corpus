import Continuum.Schedule
namespace CanonicalContinuum.Coding
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Matrix
noncomputable section
variable {M I R K C D B E F G J H U V X A L x y z t u i j a b c : Z}

variable {κ : UniversalDet.Ord} {p q r s T : Z}
local notation "λ₀" => κ.toZFSet
local notation "P₀" => poset M I R λ₀ I
local notation "S₀" => inclusion P₀

local notation "A₀" => prod I λ₀
local notation "L₀" => order I R λ₀
local notation "F₀" => space M A₀

variable {W Y : Z}
local notation "Q₀" => preserving M I R λ₀ C B H
local notation "U₀" => assignments M I H

def Complete (M I R K X T W H x C B : Z) :=
  ∀ t ∈ assignments M I H, ∀ u ∈ assignments M I H, TaskAt M I R K X T W H x C B t u

namespace Setting
variable (d : Setting M I R κ)
include d

theorem complete_mono (b : Stage M I R κ C B) (f : Stage M I R κ D E)
    (k : Keeps C B H D E) (h : H ∈ λ₀) (v : Down X S₀ T) (a : x ∈ X)
    (p : Complete M I R λ₀ X T W H x C B) : Complete M I R λ₀ X T W H x D E :=
  fun _ t _ u => d.task_mono b f k h (d.assignment h t) (d.assignment h u) v a (p _ t _ u)

theorem complete_front (b : Stage M I R κ C B) (h : H ∈ λ₀) (n : H.Nonempty)
    (nl : ¬Limit.NoLast H) (k : X ∈ M) (q : T ∈ M) (v : Down X S₀ T) (a : x ∈ X)
    (l : relates S₀ B p) (w : Settled M I R λ₀ X T p) :
    ∃ D E, Stage M I R κ D E ∧ Keeps C B H D E ∧
      Complete M I R λ₀ X T (support M I R λ₀ X T p) H x D E := by
  have m := d.base.model
  have o := d.forcing d.toBoard.all.1
  have base := d.preserving_base b h
  let W := support M I R λ₀ X T p
  let Z' := schedule P₀ S₀ X T W I (C ∩ H) x Q₀ U₀
  have u := d.assignments_mem h
  have z : Z' ∈ M := schedule_mem o k q (d.support_mem k q (o.right l)) d.toBoard.all.1
    (m.intersection b.club.mem (m.trans _ d.levels h)) (m.trans _ k a) base.order.conditions u
  have dense : DenseAt (prod U₀ U₀) Q₀ (inclusion Q₀) Z' := by
    intro y hy E he
    obtain ⟨t,ht,u,hu,rfl⟩ := mem_prod.mp hy
    obtain ⟨D,e,r⟩ := d.preserving_iff.mp he
    have t' := d.assignment h ht
    have u' := d.assignment h hu
    have le := o.chain (below_iff.mpr ⟨e.cond,b.cond,r.1⟩) l
    obtain ⟨F,Y,f,i,s⟩ := d.task_dense e h nl t' u' v a le w
    have keep := r.trans i
    have y' : Y ∈ Q₀ := d.preserving_iff.mpr ⟨F,f,keep⟩
    refine ⟨Y,y',below_iff.mpr ⟨y',he,i.1⟩,schedule_iff.mpr ⟨ht,hu,y',?_⟩⟩
    rw [← keep.2]
    exact (d.entry_iff f h t' u').mpr s
  have start : B ∈ Q₀ := d.preserving_iff.mpr ⟨C,b,Keeps.refl _ _ _⟩
  obtain ⟨E,he,_,tasks⟩ := all_short d.zfc base d.levels (m.product u u) (d.pair_size h n)
    (fun _ a => d.preserving_closed b a) z dense start
  obtain ⟨D,e,r⟩ := d.preserving_iff.mp he
  refine ⟨D,E,e,r,?_⟩
  intro t ht u hu
  obtain ⟨Y,y,l,s⟩ := tasks _ (pair_mem_prod.mpr ⟨ht,hu⟩)
  obtain ⟨F,f,j⟩ := d.preserving_iff.mp y
  have t' := d.assignment h ht
  have u' := d.assignment h hu
  have v' := (schedule_iff.mp s).2.2.2
  rw [← j.2] at v'
  exact d.task_mono f e (j.between r (below_iff.mp l).2.2) h t' u' v a
    ((d.entry_iff f h t' u').mp v')

end Setting

end
end CanonicalContinuum.Coding
