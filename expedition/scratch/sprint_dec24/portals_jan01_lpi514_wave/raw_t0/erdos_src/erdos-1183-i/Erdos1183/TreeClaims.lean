import Erdos1183.TreeWaves

/-! Three kinds of estimates on a named remote row. The single-row
estimates include preselected phase filters. The pair estimate tests
a large union or the existence of a thin prescribed match. -/

namespace Erdos1183.Tree.Remote
open Finset Growth Growth.Design Word Terminal Terminal.Neighbourhood Incoming
open scoped Classical BigOperators
noncomputable section

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
    {P : Node α} {wt : α → ℕ} {S : Finset ℕ} {v : RunRow}
    {n H B m e a l C w k r d Q h b g K : ℕ} {p : Kit H}

def losses (i : ℕ) := 256*stretch i

def candidates (S : Finset ℕ) (n k r : ℕ) (v : RunRow) :=
  n+1 < v.step ∧ k-r ≤ v.gaps ∧ v.gaps ≤ k ∧ v.sites 0 ⊆ S

theorem candidate (hv : Named P wt Q h b (k-r) k v) (hs : P.places wt ⊆ S) :
    candidates S (weight wt P.active) k r v := by
  have hz : 0 ∈ P.levels wt := by
    simpa only [weight,sum_empty] using
      (Node.level_mem (P := P) (wt := wt) ∅ (by intro _ _ _;simp))
  exact ⟨hv.step,hv.1,hv.2.1,(hv.support hz).trans hs⟩

def zone (p : Kit H) (m e B n : ℕ) :=
  rack p m e (middle p m e B (n+1)) losses

structure Claims (p : Kit H) (S : Finset ℕ) (n B m e a l w K k r C : ℕ) : Prop where
  main : ∀ v, candidates S n k r v →
    ∃ D : Fibre p.book S n m e a l w K v,
      Ordinary S n (fun x : ℕ => p.book.plus m a l x) v C r D.centers D.fee ∧
      ∀ i, p.book.Band i v.step → ∀ hi : i ∈ p.book.hidden m e,
        Within (fun x : ℕ => p.book.plus m a l x) v (success S n [v]) (losses i) ∧
        Prescribed S n (fun x : ℕ => p.book.plus m a l x) v C D.centers D.fee
          (phase ((zone p m e B n).channel ⟨i,hi⟩) (scaleY i) (n+1) v)
  pair : ∀ v u, candidates S n k r v → candidates S n k r u →
    (∀ j, 2*(v.sites j ∩ u.sites j).card ≤ k+2) →
    Paired S n (fun x : ℕ => p.book.plus m a l x) (fun x : ℕ => p.book.W m e x)
      v u C r ((zone p m e B n).slots (n+1))

theorem Claims.row (t : Claims p S n B m e a l w K k r C)
    (hu : ∀ x ∈ S, x < p.book.D (m-1)) (ht : Horizon p m e a l (n+1))
    (hf : Floor (n+1) C (fibreCost K 1) g r e)
    (hk : 2*(r+k+3) ≤ lg (n+1)) (hv : candidates S n k r v) :
    Nonempty (RowCheck (zone p m e B n) S n a l w K r C v) := by
  obtain ⟨D,ho,hp⟩ := t.main v hv
  obtain ⟨hl,_,hx,hs⟩ := hv
  have hm : v.step < p.book.D (m-1) := by
    have hy := hu _ (hs (RunRow.mem_sites.mpr ⟨1,D.long,rfl⟩))
    omega
  obtain ⟨i,hi⟩ := ht.travel p hf hl.le hm D.long (by omega)
  let d := min (losses i) (v.gaps+1)
  have h₁ : d ≤ v.gaps+1 := min_le_right _ _
  have h₂ : d ≤ losses i := min_le_left _ _
  refine ⟨⟨i,v.gaps,d,D,hi,ho,sufficient (Nat.succ_pos _) (by omega),?_⟩⟩
  intro hj
  obtain ⟨hy,hc⟩ := hp i hi.step hj
  refine ⟨?_,h₂,?_,hf.phase_room hi.seen (by omega) (h₂.trans ?_),hc⟩
  · change (v.gaps:ℤ) ≤ (mag i:ℤ)
    exact_mod_cast (hf.gaps hi.seen (show v.gaps ≤ lg (n+1) by omega)).le
  · intro j hj'
    exact le_min (hy j hj') (Nat.sub_le ..)
  · unfold losses
    omega


theorem Claims.measure (t : Claims p S (weight wt P.active) B m e a l w K k r C)
    (hu : ∀ x ∈ S, x < p.book.D (m-1)) (ht : Horizon p m e a l (P.length wt))
    (hf : Floor (P.length wt) C (fibreCost K 1) g r e)
    (hk : 2*(r+k+3) ≤ lg (P.length wt)) (hc : 10*(r+limit B (P.length wt)+2) ≤ k)
    (hp : ∀ x, 0 < wt x) (hw : WidthLE ↥P.active w) (hs : P.places wt ⊆ S) :
    Measure P wt Q h b k r (fun x : ℕ => p.book.plus m a l x)
      (fun x : ℕ => p.book.W m e x) C (fibreCost K 1)
      ((zone p m e B (weight wt P.active)).slots (P.length wt)) := by
  refine Remote.measure ?_ ?_ ?_
  · exact (Nat.mul_le_mul_left 10 (Nat.add_le_add_right
      (Nat.add_le_add_left (middle_card p m e _ _) _) _)).trans hc
  · intro v hv
    obtain ⟨s⟩ := t.row hu ht hf hk (candidate hv hs)
    exact s.read hv hs hp hw
  · intro v u hp
    exact (t.pair v u (candidate hp.first hs) (candidate hp.second hs) hp.small).pair hp hs


end
end Erdos1183.Tree.Remote


