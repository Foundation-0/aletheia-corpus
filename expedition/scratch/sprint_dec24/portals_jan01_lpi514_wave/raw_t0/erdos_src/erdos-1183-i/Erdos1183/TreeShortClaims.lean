import Erdos1183.TreeNoRemote
import Erdos1183.TerminalShortInputs

/-! Remote rank tests with the rectangle and width fee on guarded
centres. This uses neither trajectories nor palette thresholds. -/

namespace Erdos1183.Tree.Remote
open Finset Growth Growth.Design Word Terminal Terminal.Neighbourhood Terminal.Run Incoming
open scoped Classical BigOperators
noncomputable section

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
    {P : Node α} {wt : α → ℕ} {S : Finset ℕ} {v : RunRow}
    {n H B m e a l C w k r d Q h b g K F : ℕ} {p : Kit H}

structure ShortClaims (p : Kit H) (S : Finset ℕ) (n B m e a l K F k r C : ℕ) : Prop where
  main : ∀ v, candidates S n k r v →
    ∃ D : ShortFibre p.book S n m a l K v,
      Ordinary S n (fun x : ℕ => p.book.plus m a l x) v C r D.centers F ∧
      ∀ i, p.book.Band i v.step → ∀ hi : i ∈ p.book.hidden m e,
        Within (fun x : ℕ => p.book.plus m a l x) v (success S n [v]) (losses i) ∧
        Prescribed S n (fun x : ℕ => p.book.plus m a l x) v C D.centers F
          (phase ((zone p m e B n).channel ⟨i,hi⟩) (scaleY i) (n+1) v)
  pair : ∀ v u, candidates S n k r v → candidates S n k r u →
    (∀ j, 2*(v.sites j ∩ u.sites j).card ≤ k+2) →
    Paired S n (fun x : ℕ => p.book.plus m a l x) (fun x : ℕ => p.book.W m e x)
      v u C r ((zone p m e B n).slots (n+1))

theorem ShortClaims.measure (t : ShortClaims p S (weight wt P.active) B m e a l K F k r C)
    (hu : ∀ x ∈ S, x < p.book.D (m-1)) (ht : Horizon p m e a l (P.length wt))
    (hf : Floor (P.length wt) C (fibreCost K 1) g r e)
    (hk : 2*(r+k+3) ≤ lg (P.length wt)) (hc : 10*(r+limit B (P.length wt)+2) ≤ k)
    (hp : ∀ x, 0 < wt x) (hs : P.places wt ⊆ S)
    (hcap : ∀ v, Named P wt Q h b (k-r) k v → LightCap wt P.active F) :
    Measure P wt Q h b k r (fun x : ℕ => p.book.plus m a l x)
      (fun x : ℕ => p.book.W m e x) C (fibreCost K 1)
      ((zone p m e B (weight wt P.active)).slots (P.length wt)) := by
  refine Remote.measure ?_ ?_ ?_
  · exact (Nat.mul_le_mul_left 10 (Nat.add_le_add_right
      (Nat.add_le_add_left (middle_card p m e _ _) _) _)).trans hc
  · intro v hv
    have hu' := candidate hv hs
    obtain ⟨D,ho,hp'⟩ := t.main v hu'
    have hy : Horizontal P wt D.centers (fibreCost K 1) F :=
      ⟨D.count (hv.allStarts (Subset.refl _)) hs hp (hcap v hv)⟩
    obtain ⟨hl,hb,hx,hs'⟩ := hu'
    have hg : 0 < v.gaps := by omega
    have hm : v.step < p.book.D (m-1) := by
      have hy := hu _ (hs' (RunRow.mem_sites.mpr ⟨1,hg,rfl⟩))
      omega
    obtain ⟨i,hi⟩ := ht.travel p hf hl.le hm hg (by omega)
    let d := min (losses i) (v.gaps+1)
    have h₁ : d ≤ v.gaps+1 := min_le_right _ _
    have h₂ : d ≤ losses i := min_le_left _ _
    refine ⟨i,v.gaps,d,_,_,hi,ho.read hv hs hy,sufficient (Nat.succ_pos _) (by omega),?_⟩
    intro hj
    obtain ⟨hw,hc'⟩ := hp' i hi.step hj
    refine ⟨?_,h₂,?_,hf.phase_room hi.seen (by omega) (h₂.trans ?_),hc'.filtered hv hs⟩
    · change (v.gaps:ℤ) ≤ (mag i:ℤ)
      exact_mod_cast (hf.gaps hi.seen (show v.gaps ≤ lg (P.length wt) by omega)).le
    · intro j hj'
      exact le_min (hw _ (hv.success hs hj')) (Nat.sub_le ..)
    · unfold losses
      omega
  · intro v u hp
    exact (t.pair v u (candidate hp.first hs) (candidate hp.second hs) hp.small).pair hp hs


end
end Erdos1183.Tree.Remote



