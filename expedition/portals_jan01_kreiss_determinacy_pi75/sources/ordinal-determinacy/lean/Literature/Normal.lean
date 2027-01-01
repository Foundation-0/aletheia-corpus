import Literature.Pair

/-! A regressive map of the Church–Kleene supremum is constant on a cone.
Player II tries to write a code strictly above the regressive value
at the degree of the whole play. -/
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 2100000
open Boundary.ChoiceGame Stronger.Cone Companion Classical
variable {M N T W : Z} {p : ℕ → Z}
namespace Game

theorem push_iff (m : ModelsZF D) (ad : AD D) (k : OmegaOne D K) {P : Z → Prop} (h : Pred D P) :
    AE (omegaPush D K) P ↔ AE (Boundary.martin D) fun s => P (ck D K s) :=
  push_event m (martin m ad) k.old (ck_fn m k)
    (AE.of_all (martin m ad) fun _ a => ck_total m ad k a) h

def succeeds (D K F x : Z) :=
  ∃ b ∈ K, Codes D (out D .second (natZ 0) x) b ∧
    ev F (ck D K (degree D (digits x))) ∈ b

theorem succeeds_pred (m : ModelsZF D) (k : OmegaOne D K) (hf : F ∈ D) :
    Pred D (fun x => ¬ succeeds D K F x) := by
  have w := m.omega_mem
  have zero := m.empty
  have hk := k.old
  have t := table_mem m
  have o := out_fn m .second (natZ_mem m 0)
  have u := natZ_mem m 1
  have f := ck_fn m k
  have d := Machine.degree_fn m
  unfold succeeds Codes Presents Boundary.Injects num digits
  repeat' first | apply f.use | apply d.use | apply o.use | modelStep | uniform

theorem second_wins (m : ModelsZF D) (ad : AD D) (k : OmegaOne D K) (hf : F ∈ D)
    (a : AE (omegaPush D K) fun i => ev F i ∈ i) :
    ∃ σ : Strat, strategyZ σ ∈ D ∧ ∀ x ∈ replies D .second σ, succeeds D K F x := by
  rcases determines m ad (succeeds_pred m k hf) with ⟨σ,h,q⟩|⟨σ,h,q⟩
  · obtain ⟨y,hy,c,e⟩ := picked m ad h ((push_iff m ad k (by model)).mp a)
    obtain ⟨b,r,g,z,hz,v⟩ := (ck_iff m k).mp e
    obtain ⟨u,hu,eu,ju⟩ := paired m hy hz
    have comp := TuringReducible.trans c ((degree_equiv hu hy).mp eu).2
    have old := Match.internal m m.omega_mem h (send_old m hu)
    apply False.elim
    apply q _ ((follows m old).mpr (against_first _ _))
    refine ⟨_,r,?_,?_⟩
    · rwa [out,written m hu (against_second _ _),ju]
    rwa [first_match m hu σ h comp,eu]
  exact ⟨_,h,fun _ e => not_not.mp (q _ e)⟩

theorem normal (m : ModelsZF D) (ad : AD D) (k : OmegaOne D K) :
    RegressiveNormal D K (omegaPush D K) := by
  intro F hf _ a
  obtain ⟨σ,h,q⟩ := second_wins m ad k hf a
  have ok : ∀ x ∈ replies D .second σ, ∃ b ∈ K, Codes D (out D .second (natZ 0) x) b := by
    intro x e
    obtain ⟨b,r,t,_⟩ := q x e
    exact ⟨_,r,t⟩
  obtain ⟨b,r,u⟩ := bound m ad k (replies_old m h .second) (replies_complete m _ _)
    (out_fn m .second (natZ_mem m 0)) (out_cont m _ (natZ_in_omega _)) ok
  have v := (pushed m ad k).1
  by_contra no
  have all : AE (omegaPush D K) (fun i => ∀ j ∈ b, ¬ ev F i = j) := by
    apply AE.count m v (k.small _ r) (P := fun j i => ¬ ev F i = j) (by model)
    intro j e
    have oj := m.trans _ k.old (k.ord.mem_trans e r)
    exact AE.other (fun t => no ⟨_,t⟩) m v (by model)
  have ob := m.trans _ k.old r
  obtain ⟨y,hy,c,e⟩ := picked m ad h ((push_iff m ad k (by model)).mp all)
  have old := Match.internal m m.omega_mem (send_old m hy) h
  have f : playZ (against (send D y) σ) ∈ replies D .second σ :=
    (follows m old).mpr (against_second _ _)
  obtain ⟨l,hl,w,p⟩ := q _ f
  rw [second_match m hy σ h c] at p
  exact e _ ((k.ord.mem r).mem_trans p (u _ f _ hl w)) rfl

end Game

end
end UniversalDet.Literature
