import Goldberg.Countable

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Propagation Pullback.CutTree
variable {n : ℕ}

def aleph (D : Z) : ℕ → Z
  | 0 => omegaZ
  | n+1 => hart D (aleph D n)

theorem aleph_fn (m : ModelsZF D) : ∃ f, Fn D f ∧ ∀ n, f (natZ n) = aleph D n := by
  have a : Fn D (fun x => hart D (right x)) := by
    apply Tm.hartogs m
    unfold right
    model
  obtain ⟨p,⟨f,h,r⟩,u,v⟩ := recurse m m.omega_mem (g := fun _ x => hart D x) a
  refine ⟨_,h,?_⟩
  intro n
  rw [r]
  induction n with
  | zero => exact u
  | succ n ih => rw [v,ih]; rfl

theorem aleph_old (m : ModelsZF D) (n : ℕ) : aleph D n ∈ D := by
  induction n with
  | zero => exact m.omega_mem
  | succ n ih => exact (hart_spec m ih).1

theorem next_aleph (m : ModelsZF D) (n : ℕ) : Hart D (aleph D n) (aleph D (n+1)) :=
  (hart_spec m (aleph_old m n)).2

theorem aleph_ord (m : ModelsZF D) (n : ℕ) : (aleph D n).IsOrdinal := by
  cases n with
  | zero => exact isOrdinal_toZFSet _
  | succ n => exact (next_aleph m n).1

theorem hart_step (m : ModelsZF D) (h : H ∈ D) (o : I.IsOrdinal) (v : Hart D I H) :
    I ∈ H := by
  by_contra e
  have l := (o.notMem_iff_subset v.1).mp e
  exact v.2.1 (emb_of_fn m h (q := fun x => x) (by model) (fun _ i => l i) fun _ _ _ _ j => j)

theorem aleph_step (m : ModelsZF D) (n : ℕ) : aleph D n ∈ aleph D (n+1) :=
  hart_step m (aleph_old m _) (aleph_ord m _) (next_aleph m n)

theorem aleph_increasing (m : ModelsZF D) {k : ℕ} (a : n ≤ k) : aleph D n ⊆ aleph D k := by
  induction a with
  | refl => exact fun _ e => e
  | step h ih => exact fun _ e => (aleph_ord m _).mem_trans (ih e) (aleph_step m _)

theorem initial_hart (m : ModelsZF D) (h : H ∈ D)
    (s : Hart D I H) (z : omegaZ ∈ H) : Initial D H := by
  refine ⟨z,?_⟩
  rintro x e ⟨f,u,g,r⟩
  obtain ⟨q,y,t,l⟩ := s.2.2 _ e
  apply s.2.1
  exact emb_of_fn m h (q := fun x => ev q (ev f x)) (by model)
    (fun _ j => t _ (g _ j)) fun _ w _ v b => r _ w _ v (l _ (g _ w) _ (g _ v) b)

theorem aleph_initial (m : ModelsZF D) (n : ℕ) : Initial D (aleph D (n+1)) :=
  initial_hart m (aleph_old m _) (next_aleph m n)
    (aleph_increasing m (n := 1) (Nat.succ_le_succ (Nat.zero_le n)) (aleph_step m 0))

theorem aleph_ne (m : ModelsZF D) (n : ℕ) : (aleph D n).Nonempty :=
  ⟨_,aleph_increasing m (n := 0) (Nat.zero_le n) (natZ_in_omega 0)⟩

theorem real_below (m : ModelsZF D) (t : Theta D T) (o : I.IsOrdinal) (p : RealCover D I P) :
    I ∈ T :=
  CutRanks.image_lt m t o (fun _ => ⟨_,p.1,p.2.1,fun _ j => im_iff.mp (p.2.2 j)⟩)

theorem aleph_ranked (m : ModelsZF D) (dc : DC D) (ad : AD D) (n : ℕ) :
    ∃ P, RankedCover D (aleph D n) P := by
  induction n with
  | zero => exact ⟨_,countable m⟩
  | succ n ih =>
    obtain ⟨P,p⟩ := ih
    exact successor m dc ad (aleph_old m n) (aleph_ord m n) (aleph_ne m n)
      (aleph_old m _) (next_aleph m n) p

theorem aleph_cut (m : ModelsZF D) (dc : DC D) (ad : AD D) (n : ℕ) :
    Available D (aleph D n) := by
  obtain ⟨P,p⟩ := aleph_ranked m dc ad n
  exact cut_ranked m dc ad (aleph_old m n) (aleph_ord m n) p

theorem base_ranked (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    (i : I ∈ D) (o : I.IsOrdinal) (h : Initial D I) (p : RankedCover D I P) :
    (∀ U V, IsMeasure D I U → IsMeasure D I V → ProductTest D I I U V) ∧ TA.Square.UAAt D I := by
  have m := lr.1.1
  obtain ⟨T,t,_⟩ := theta_exists m
  have x := cut_ranked_relative w lr ad i o p
  apply SelectionBase.base w lr ad t (real_below m t o p.1) h _ p.1.1 o p.1.2.1 p.1.2.2 p.2.1
  intro j u
  have b := m.trans _ i u
  exact CommonBase.downward m b
    (emb_of_fn m b (q := fun x => x) (by model) (fun _ v => o.mem_trans v u)
      (fun _ _ _ _ y => y)) x

end
end VerificationMaster.Goldberg
