import Goldberg.Opponent

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {p₀ q₀ : Z → Prop} {p₂ q₂ : Z → Z → Prop} {f g : Z → Z}
variable {A₀ B₀ : Z → Prop}
variable {h k : Z → Z}

open CodesAD

theorem edges_cross (m : ModelsZF D) (dc : DC D) (ad : AD D) (p : Cross D fun x y => ev P x ∈ ev P y) :
    Cross D fun x y => y ∈ edges D P x := by
  apply crossed m
  have d := top m
  have u := arg_cont (A₀ := fun _ => True) m
  have v := param_cont (A₀ := fun _ => True) m
  have l := Cross.pull m (analytic m dc ad (simple (natural_bound m) 1)) d u v
  have r := Cross.pull m (analytic m dc ad (fromFirst (natural_bound m))) d u v
  have t : DecideOn D (fun _ => True) fun z => ∃ y ∈ Cantor D,
      ((root D (arg D z) = natZ 2 ∧ ev P y ∈ ev P (param D (arg D z))) ∨
        root D (arg D z) = natZ 3) ∧ Answers D (arg D z) (param D z) y := by
    apply decide_some m dc ad
    have a := extend_pos m d
    have j := u.shift m
    have q := j.col_k m 0
    have b := param_cont (A₀ := extend D fun _ => True) m
    have e := Cross.pull m p a b (j.col_k m 2)
    have tag (n : ℕ) := decide_eq m a q (constant_real (CodesAD.tag_real m n))
    exact (((tag 2).and m e).or m (tag 3)).and m (answers m dc ad a j (v.shift m) b)
  apply DecideOn.iff (l.or m (r.or m t))
  intro x i _
  have b := v.2.1 _ i trivial
  simp only [edges,mem_sep,and_iff_right b]
  exact Iff.rfl

theorem rank_eq (m : ModelsZF D) (p : Cross D fun x y => ev P x ∈ ev P y)
    (o : I.IsOrdinal) (t : IsFunc (Cantor D) I P) (d : Positive D A₀)
    (u : ContinuousAt D A₀ f) (v : ContinuousAt D A₀ g) :
    DecideOn D A₀ fun x => ev P (f x) = ev P (g x) := by
  apply DecideOn.iff (((Cross.pull m p d u v).or m (Cross.pull m p d v u)).neg)
  intro x j r
  constructor
  · intro e
    exact ((o.mem (value t (u.2.1 _ j r))).mem_trichotomous
      (o.mem (value t (v.2.1 _ j r)))).elim (fun q => (e (.inl q)).elim)
        fun q => q.elim id (fun h => (e (.inr h)).elim)
  intro e
  simp only [e,or_self]
  exact mem_irrefl _

end
end VerificationMaster.Goldberg
