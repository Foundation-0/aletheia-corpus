import Foundations.PovedaLayers

/-! If the outer model adds no countable sequences, a generic for
the closed sample order is itself a club on its union there. -/
namespace UniversalDet.Foundations.Poveda
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}

theorem common_in_filter (m : ModelsZFC M) (hv : OldPlays M V)
    (hk : K ∈ M) (c : ClosedUnbounded M U P) (gen : Generic M P (endSteps K P) H)
    (f : ℕ → Z) (hf : seqZ f ∈ V) (h : ∀ i, f i ∈ H) :
    ∃ r ∈ H, ∀ i, EndExtends K (f i) r := by
  let F : Play (Letter P) := fun i => ⟨_,gen.cond _ (h i)⟩
  exact joint_member m (step_base m.1 hk c.member) (end_closed c _) gen f
    (hv _ c.member F hf) h

theorem filter_cofinal (m : ModelsZFC M) (v : ModelsZFC V) (sub : M ⊆ V)
    (hv : OldPlays M V) (hk : K ∈ M) (c : ClosedUnbounded M U P)
    (gen : Generic M P (endSteps K P) H) (h : H ∈ V) (ha : a ∈ CountableIn V (⋃₀ H)) :
    ∃ r ∈ H, a ⊆ r := by
  by_cases ne : a.Nonempty
  · let O := filterPairs (prod H a) fun y x => x ∈ y
    have ho : O ∈ V := by
      apply table_mem v.1 (v.1.product h (countable_parts ha).1) ![] (fun i => i.elim0) _
        (fun _ u => u none ∈ u (some none))
      · firstOrder
      exact fun _ _ _ _ _ _ => Iff.rfl
    obtain ⟨f,hf,_,k⟩ := cover_countable (step_base v.1 (sub hk) h) (dc_zfc v)
      ho ha ne gen.nonempty (by
        intro p hp x hx
        obtain ⟨q,hq,l⟩ := mem_sUnion.mp ((countable_parts ha).2 hx)
        obtain ⟨r,hr,i,j⟩ := gen.directed _ hp _ hq
        exact ⟨_,hr,end_step.mpr ⟨hr,hp,(end_step.mp i).2.2⟩,pair_filterPairs.mpr
          ⟨pair_mem_prod.mpr ⟨hr,hx⟩,(end_step.mp j).2.2.1 _ l⟩⟩)
    obtain ⟨r,hr,t⟩ := common_in_filter m hv hk c gen (fun i => (f i).val) hf (fun i => (f i).property)
    refine ⟨_,hr,?_⟩
    intro x hx
    obtain ⟨i,e⟩ := k _ hx
    exact (t i).1 _ (pair_filterPairs.mp e).2
  obtain ⟨r,hr⟩ := gen.nonempty
  exact ⟨_,hr,fun _ q => (ne ⟨_,q⟩).elim⟩

theorem filter_club (m : ModelsZFC M) (v : ModelsZFC V) (sub : M ⊆ V)
    (hv : OldPlays M V) (hk : K ∈ M) (hu : U ∈ M) (c : ClosedUnbounded M U P)
    (gen : Generic M P (endSteps K P) H) (h : H ∈ V) :
    ClosedUnbounded V (⋃₀ H) H := by
  have a := same_club m.1 (fun _ k => k) sub (fun _ _ _ k => k) hv hu c (sub c.member)
  refine ⟨h,fun _ k => count_subset v.1 (a.domain (gen.cond _ k)) (v.1.trans _ h k)
    (fun _ e => e) ?_,
    fun _ k => filter_cofinal m v sub hv hk c gen h k,?_⟩
  · exact fun _ l => mem_sUnion.mpr ⟨_,k,l⟩
  intro f hf l k
  obtain ⟨r,hr,t⟩ := common_in_filter m hv hk c gen f hf l
  have w := a.closed _ hf (fun i => gen.cond _ (l i)) k
  refine gen.upward _ hr _ w (end_step.mpr ⟨gen.cond _ hr,w,?_,?_⟩)
  · intro x hx
    obtain ⟨i,e⟩ := chain_iff.mp hx
    exact (t i).1 _ e
  intro X hx xk y hy e
  obtain ⟨i,u⟩ := chain_iff.mp hx
  exact chain_iff.mpr ⟨_,(t i).2 _ u xk _ hy e⟩

end
end UniversalDet.Foundations.Poveda
