import Literature.Solovay
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}


theorem cone_club (m : ModelsZF D) (ad : AD D) (k : OmegaOne D K) (h : x ∈ Cantor D) :
    ∃ B ∈ D, Club K B ∧ ∀ i ∈ B, ∃ d ∈ degrees D, x ∈ d ∧ ck D K d = i := by
  have v := martin m ad
  have a := (mem_powers.mp h).1
  let Y := (degrees D).sep fun d => x ∈ d
  have y : Y ∈ D := Rel.sep m (dom v) (by model)
  have q := ck_fn m k
  have e : im Y (ck D K) ∈ omegaPush D K := by
    unfold omegaPush Boundary.push
    apply mem_sep.mpr
    refine ⟨mem_powers.mpr ⟨im_mem m y q,?_⟩,?_⟩
    · intro i r
      obtain ⟨d,b,rfl⟩ := im_iff.mp r
      exact ck_total m ad k (mem_sep.mp b).1
    exact (martin_fine m v h).mono v fun _ r t => im_iff.mpr ⟨_,mem_sep.mpr ⟨r,t⟩,rfl⟩
  rw [ck_projection m ad k] at e
  obtain ⟨B,hb,l,g⟩ := (mem_sep.mp e).2
  refine ⟨_,hb,l,?_⟩
  intro i t
  obtain ⟨d,b,rfl⟩ := im_iff.mp (g t)
  exact ⟨_,(mem_sep.mp b).1,(mem_sep.mp b).2,rfl⟩

theorem clubexample (m : ModelsZF D) (ad : AD D) (k : OmegaOne D K) :
    Boundary.push D K (Boundary.martin D) (ck D K) = clubFilter D K ∧
    RegressiveNormal D K (clubFilter D K) ∧ Obstruction D K (clubFilter D K) := by
  have u := ck_projection m ad k
  exact ⟨u,(solovay D m ad K k).2,u ▸ obstruction m ad k⟩

theorem club (m : ModelsZF D) (ad : AD D) : Integration.ClubPart D := by
  obtain ⟨K,k⟩ := first_uncountable m
  obtain ⟨_,n,u,f,v,p,a,b,_,_,l⟩ := clubexample m ad k
  exact ⟨_,k,u,n,f,v,p,a,b,l⟩

theorem joined_club (m : ModelsZF D) (ad : AD D) (k : OmegaOne D K) :
    ImageOf D (Cantor D) (K ∪ degrees D) ∧
    Joined D K (degrees D) (clubFilter D K) (Boundary.martin D) ∧ ¬ RealUA D ∧ ¬ ArbitraryUA D := by
  obtain ⟨_,_,_,_,_,_,_,_,a,b,_⟩ := clubexample m ad k
  exact ⟨a,b,(commonreal m ad).2⟩

end
end UniversalDet.Literature
