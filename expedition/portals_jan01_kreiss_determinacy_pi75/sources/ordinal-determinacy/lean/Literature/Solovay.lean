import Literature.Realize

/-! The Solovay game with two arrays of wellorder codes. Player I loses
a tie at the first invalid column. Each winning strategy realizes every
point of a club as a score against a suitable opponent. -/
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 650000
open Boundary.ChoiceGame Stronger.Cone Companion Classical
variable {M N T W : Z} {p : ℕ → Z}
namespace Game

theorem total_fn (m : ModelsZF D) (k : OmegaOne D K) (r : Seat) : Fn D (total D K r) := by
  have f := read_fn m k.old
  have w := m.omega_mem
  have s := side_fn m r
  have tab := table_mem m
  apply Tm.union m
  apply Tm.image (q := fun v i => readOrd D K (out D r i (v ()))) m (Tm.const w)
  apply f.use
  unfold out col num
  repeat' first | apply s.use | modelStep

theorem payoff (m : ModelsZF D) (k : OmegaOne D K) (a : A ∈ D) :
    Pred D (fun x => Good D K .first .second x ∧ (All D K .second x → score D K x ∈ A)) := by
  have u := total_fn m k .first
  have v := total_fn m k .second
  have z : Fn D (score D K) := Tm.join m u v
  have s := side_fn m .first
  have t := side_fn m .second
  have w := m.omega_mem
  have tab := table_mem m
  have zero := m.empty
  have hk := k.old
  unfold Good Before All Valid Codes Presents Boundary.Injects out col num
  repeat' first | apply z.use | apply s.use | apply t.use | modelStep | uniform

theorem dichotomy (m : ModelsZF D) (ad : AD D) (k : OmegaOne D K) (a : A ∈ D) :
    ∃ B ∈ D, Club K B ∧ (B ⊆ A ∨ ∀ i ∈ B, i ∉ A) := by
  rcases determines m ad (payoff m k a) with ⟨σ,h,f⟩|⟨σ,h,f⟩
  · obtain ⟨B,hb,b,t⟩ := realizes m ad k (replies_old m h .first) (replies_complete m _ _)
      (fun _ e => seq e) (fun _ e => (f _ e).1) (fun _ e => against_one m e h)
    refine ⟨_,hb,b,.inl ?_⟩
    intro i hi
    obtain ⟨x,l,e,_,y,g⟩ := t _ hi
    have r : score D K x = i := by
      unfold score
      rw [y]
      exact ZFSet.ext fun _ => mem_union.trans ⟨fun q => q.elim (fun c => g c) id,Or.inr⟩
    exact r ▸ (f _ l).2 e
  obtain ⟨B,hb,b,t⟩ := realizes m ad k (replies_old m h .second) (replies_complete m _ _)
    (fun _ e => seq e) (fun _ e => good_other (f _ e)) (fun _ e => against_two m e h)
  refine ⟨_,hb,b,.inr ?_⟩
  intro i hi a'
  obtain ⟨x,l,e,_,y,g⟩ := t _ hi
  have r : score D K x = i := by
    unfold score
    rw [y]
    exact ZFSet.ext fun _ => mem_union.trans ⟨fun q => q.elim id (fun c => g c),Or.inl⟩
  exact f x l ⟨fun _ h _ => e _ h,fun _ => r.symm ▸ a'⟩

end Game

theorem ck_projection (m : ModelsZF D) (ad : AD D) (k : OmegaOne D K) :
    omegaPush D K = clubFilter D K := by
  have v := (pushed m ad k).1
  ext A
  constructor
  · intro h
    have a := v.parts h
    obtain ⟨B,b,t,e⟩ := Game.dichotomy m ad k a.1
    refine mem_sep.mpr ⟨mem_powers.mpr a,_,b,t,e.resolve_right ?_⟩
    intro no
    obtain ⟨i,_,u,l⟩ := ((AE.of_mem (club_large m ad k b t)).and v (AE.of_mem h)).get v
    exact no i u l
  intro h
  obtain ⟨a,B,b,t,e⟩ := mem_sep.mp h
  exact v.upward _ (club_large m ad k b t) _ a e

theorem solovay : Boundary.Solovay := by
  intro D m ad K k
  rw [← ck_projection m ad k]
  exact ⟨(pushed m ad k).1,Game.normal m ad k⟩

end
end UniversalDet.Literature
