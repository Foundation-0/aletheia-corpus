import SuslinSelect.Reach

namespace VerificationMaster.SuslinSelect
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Pullback Classical
variable {D I K U P A B C H X Y R S T G F x y z b c a p q r s t i j k n u v w : Z}
set_option maxHeartbeats 1600000
open Stronger.Cone Companion Boundary.ChoiceGame
open Game CodesAD

variable {f : Z → Z}

theorem sequence_old (m : ModelsZF D) (h : Fn D f) : seqZ (fun n => f (natZ n)) ∈ D := by
  have e : seqZ (fun n => f (natZ n)) = graphOn omegaZ f := by
    ext z
    rw [seqZ,mem_range,mem_graphOn]
    constructor
    · rintro ⟨n,rfl⟩
      exact ⟨_,natZ_in_omega n,rfl⟩
    rintro ⟨i,k,rfl⟩
    obtain ⟨n,rfl⟩ := omegaZ_cases k
    exact ⟨n,rfl⟩
  exact e.symm ▸ graph_mem m m.omega_mem h

theorem one_length (m : ModelsZF D) (u : IsMeasure D I U) (hp : P ∈ D)
    (l : Fn D f) (c : ∀ i ∈ omegaZ, f i ⊆ A)
    (a : A ∈ pos D U P) (b : ∀ i ∈ im A (ev P), ∃ n ∈ omegaZ, i ∈ im (f n) (ev P)) :
    ∃ n ∈ omegaZ, f n ∈ pos D U P := by
  by_contra h
  have o := dom u
  let Y := fun n => I \ im (f n) (ev P)
  have k : Fn D Y := by unfold Y; uniform
  have all (n : ℕ) : Y (natZ n) ∈ U := by
    have w := natZ_in_omega n
    have v := l.val (natZ_mem m n)
    have t : im (f (natZ n)) (ev P) ∈ powers D I := by
      refine mem_powers.mpr ⟨im_mem m v (by model),?_⟩
      intro i e
      obtain ⟨x,r,rfl⟩ := im_iff.mp e
      exact (u.parts (mem_sep.mp a).2).2 (im_iff.mpr ⟨_,c _ w r,rfl⟩)
    exact (u.decides _ t).resolve_left fun e => h ⟨_,w,mem_sep.mpr
      ⟨mem_powers.mpr ⟨v,fun _ g => (mem_powers.mp (mem_sep.mp a).1).2 (c _ w g)⟩,e⟩⟩
  obtain ⟨i,e⟩ := u.nonempty (u.inter _ (mem_sep.mp a).2 _ (u.complete _ (sequence_old m k) all))
  obtain ⟨x,t⟩ := mem_inter.mp e
  obtain ⟨n,g,z⟩ := b i x
  obtain ⟨j,rfl⟩ := omegaZ_cases g
  exact (mem_sdiff.mp ((mem_sep.mp t).2 j)).2 z

def domainAt (D z : Z) (f : Z → Z) (i : Z) :=
  (Cantor D).sep fun x => ∃ y ∈ Cantor D, pair z (link D (natZ 0) x y) ∈ f i

theorem domain_fn (m : ModelsZF D) (a : z ∈ Cantor D) (h : Fn D f) :
    Fn D (domainAt D z f) := by
  have o := (mem_powers.mp a).1
  have c := cantor_mem m
  let k := fun z => CodesAD.triple D (natZ 0) (left z) (right z)
  have q : Fn D k := triple_fn m (natZ_mem m 0)
  have eq : link D (natZ 0) = fun x y => k (pair x y) := rfl
  unfold domainAt
  rw [eq]
  model

theorem represented_set {p₀ : Z → Z → Prop} (m : ModelsZF D) (h : Represented D K p₀) :
    ∃ S, Suslin D S ∧ ∀ x y, pair x y ∈ S ↔ x ∈ Cantor D ∧ y ∈ Cantor D ∧ p₀ x y := by
  obtain ⟨T,c,q⟩ := h
  let p := fun x y => Projection D K T x y
  have t : Pred₂ D p := by
    have b := sequences_in m c.labels
    have z := c.old
    unfold Pred₂ p Projection At
    model
  obtain ⟨S,j,k,l⟩ := coded m (cantor_mem m) (cantor_mem m) t
  refine ⟨_,⟨j,k,K,T,c,fun x a y b => by rw [l,and_iff_right a,and_iff_right b]⟩,?_⟩
  intro x y
  rw [l]
  exact and_congr_right fun a => and_congr_right fun b => (q _ a _ b).symm

end
end VerificationMaster.SuslinSelect
