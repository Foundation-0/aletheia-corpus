import Descent.Mixture

namespace VerificationMaster.Descent
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Propagation
variable {W D K L I J N U V T F G H A B C X Y S Q P R E M Z' i j a b x y z : Z}
set_option maxHeartbeats 1700000

/-- N₀ = lim_N H, with concentration on earlier indices. -/
structure Base (D K M N H : Z) : Prop where
  zf : ModelsZF D
  ord : K.IsOrdinal
  first : IsMeasure D K M
  last : IsMeasure D K N
  fibres : Family D K K H
  earlier : AE N fun i => i ∈ ev H i
  law : ∀ p, Pred D p → (AE M p ↔ AE N fun i => AE (ev H i) p)

theorem from_ketonen (m : ModelsZF D) (o : K.IsOrdinal) (b : IsMeasure D K M)
    (n : IsMeasure D K N) (r : Ketonen D K M N) : ∃ H, Base D K M N H := by
  obtain ⟨H,h,f,t⟩ := r
  have v : Family D K K H := ⟨h,f⟩
  have k := dom n
  have l := (t _ (b.onAlgebra b.unit)).mp b.unit
  rw [concentration o f] at l
  have e : AE N fun i => i ∈ ev H i := by
    refine ⟨_,l,?_⟩
    intro i a
    obtain ⟨_,_,_,x,d⟩ := mem_sep.mp a
    rwa [ev_eq (isFunc_iff.mp f).2.1 x]
  refine ⟨H,m,o,b,n,v,e,?_⟩
  intro p hp
  have y := Rel.sep m k hp
  have a : K.sep p ∈ powers D K := mem_powers.mpr ⟨y,sep_subset⟩
  have j := test_internal m k (measures_internal m k) h y
  refine Iff.trans ⟨fun w => w.to_sep b y,AE.of_sep⟩ ((t _ a).trans ?_)
  refine Iff.trans ⟨AE.of_mem,fun w => w.to_mem n (mem_powers.mpr ⟨j,sep_subset⟩)⟩
    (AE.by_agreement n (e.mono n ?_))
  intro i c d
  have w := v.atIndex c
  obtain ⟨x,g,_⟩ := f.2 i c
  have u : pair i (ev H i) ∈ H := (ev_eq (isFunc_iff.mp f).2.1 g).symm ▸ g
  rw [test_iff f u]
  exact ⟨fun z => AE.of_sep ((AE.mono (AE.of_mem z) w
    (q := fun x => x ∈ K.sep p) fun _ _ t => (mem_inter.mp t).1).to_mem w a),
    fun z => w.inter _ (z.to_sep w y) _ d⟩

end
end VerificationMaster.Descent
