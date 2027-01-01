import VerificationMaster.Test

namespace VerificationMaster.SC
noncomputable section
open ZFSet UniversalDet SieveTransport Search.Code Search.Code.Small Measure TA Boundary
variable {M I U J W F A B X Y R x y H T D S : Z} {δ κ η α β : Ord} {p : Z → Z → Prop}


variable {K L : Z}
theorem valid (m : ModelsZF M) (i : I ∈ M) (u : U ∈ M) (l : L ∈ M) (k : K ∈ M)
    (h : Test M K L I U) (w : omegaZ ∈ K) :
    Sieve.fineNormal (Sieve.inside M) L I U ∧ Sieve.completeBelow (Sieve.inside M) I U K := by
  have co : Sieve.completeBelow (Sieve.inside M) I U K := by
    intro b t f a
    obtain ⟨hf,q⟩ := maps_iff.mp a
    have z : f ∈ M := hf
    have n := m.trans _ k t
    have r := hit m i h (q := fun s => ∀ x ∈ b, ∀ B ∈ U, pair x B ∈ f → s ∈ B)
      (by model) (h.2.2.2.2.2.1 b t f z q)
    obtain ⟨A,t,e⟩ := r
    refine ⟨_,t,fun s => (e s).trans (and_congr_right (fun _ => ?_))⟩
    exact ⟨fun a x B p => a x (pair_mem_prod.mp (q.1 (at_iff.mp p))).1 B
      (pair_mem_prod.mp (q.1 (at_iff.mp p))).2 (at_iff.mp p),
      fun a x _ B _ p => a x B (at_iff.mpr p)⟩
  refine ⟨⟨⟨ultra m i u h,omegaZ,omega_iff.mpr ⟨m.omega_mem,rfl⟩,co _ w⟩,?_,?_⟩,co⟩
  · intro x a
    have p := m.trans _ l a
    exact hit m i h (by model) (h.2.2.2.2.1 _ a)
  intro f a
  obtain ⟨hf,q⟩ := maps_iff.mp a
  have z : f ∈ M := hf
  have r := hit m i h (q := fun s => ∀ x ∈ s, ∀ B ∈ U, pair x B ∈ f → s ∈ B)
    (by model) (h.2.2.2.2.2.2 f z q)
  obtain ⟨A,t,e⟩ := r
  refine ⟨_,t,fun s => (e s).trans (and_congr_right (fun _ => ?_))⟩
  exact ⟨fun a x B b p => a x b B (pair_mem_prod.mp (q.1 (at_iff.mp p))).2 (at_iff.mp p),
    fun a x b B _ p => a x B b (at_iff.mpr p)⟩

theorem liftTest (m : ModelsZF M) (v : Full M X) (h : Test X K L I U)
    (i : I ∈ X) (p : prod L (powers M I) ∈ X) (s : ∀ i ∈ K, i ⊆ L) : Test M K L I U := by
  have box {J f : Z} (a : J ⊆ L) (b : f ∈ M) (c : IsFunc J U f) : f ∈ X := by
    refine v _ p (mem_powers.mpr ⟨b,?_⟩)
    intro z hz
    obtain ⟨x,k,A,u,rfl⟩ := mem_prod.mp (c.1 hz)
    exact pair_mem_prod.mpr ⟨a k,mem_powers.mpr ⟨snd_in m.trans (m.trans _ b hz),h.2.1 _ u⟩⟩
  exact ⟨h.1,h.2.1,fun _ a r => h.2.2.1 _ (v _ i (mem_powers.mpr ⟨a,r⟩)) r,
    h.2.2.2.1,h.2.2.2.2.1,
    fun _ a _ b c => h.2.2.2.2.2.1 _ a _ (box (s _ a) b c) c,
    fun _ b c => h.2.2.2.2.2.2 _ (box (fun _ k => k) b c) c⟩

end
end VerificationMaster.SC
