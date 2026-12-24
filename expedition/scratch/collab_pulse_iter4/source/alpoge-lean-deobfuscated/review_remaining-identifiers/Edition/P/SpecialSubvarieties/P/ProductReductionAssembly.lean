/- Reading edition
Combines several previously established product, orbit and slice statements into one
implication, assembling the main reduction step for the product construction of the block
branch.
-/

import P.SpecialSubvarieties.O.OrbitSlicesAndMinimalSpecialSets
import P.SpecialSubvarieties.P.ProductsOfDefinableSubvarieties

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.B
open PureShimura2 hiding orbitSet
open MixedShimura3 MixedShimura3.MixedDatum ShimuraComponentBounds.BoxCombinatorics Function
open Siegel2.F (coordForm)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable (a : OptimalSubvarietyInputs) (y : LieAndAnalyticInputs) (fx : GrowthBounds.IsTrivialOn)
include a y fx

theorem product_reduction_assembly : ProductTransferReduction := fun t l1 scaledBoxBudget hTransfer g r j B B' e normalizePermEnds M M' κ κ' _ _ θ θ' coordWeight L L' => by
  obtain ⟨scaledNOneLe, aMulNOneLe, ⟨k, firstIndexCard⟩, hRouting, hLast⟩ := scaledBoxBudget g r j B B' e normalizePermEnds
  obtain ⟨T1, hT1Spec⟩ := hTransfer g r j B B' e normalizePermEnds M M' κ κ' θ θ' coordWeight L L'
  obtain ⟨𝒯, hTMod⟩ := L.mod
  obtain ⟨hMod, hSMulMem⟩ := L'.mod
  obtain ⟨witness, hWitness⟩ := exists_importedModel_piPower hTMod j
  have hSpecFst := (a.G.f.hFieldInput _ _ _ _ _ hSMulMem).1
  have hFirstComp := (a.G.f.hFieldInput _ _ _ _ _ hWitness).1
  have N := a.G.f.hNSucc _ _ _ (a.G.f.hFieldInput _ _ _ _ _ hTMod).1
  have N' := a.G.f.hNSucc _ _ _ hSpecFst
  have boundAux := a.G.f.hNSucc _ _ _ hFirstComp
  have d0 : ∀ {W p}, shiftedVertexProduct e p ∈ B'.X _ → shiftedVertexProduct e p ∈ W → p ∈ down2 (r := r) e M W := fun m h => ⟨_, fun i => ⟨(aMulNOneLe _).1 m i, mem_orbit_hull rfl⟩, h⟩
  have d1 : ∀ {W W'}, W ⊆ W' → down2 (r := r) e M W ⊆ down2 e M W' := fun s _ ⟨p, u, v⟩ => ⟨p, u, s v⟩
  have hImageSubset : shiftedVertexProduct e '' piPower j (B.X r) ⊆ B'.X _ := by rintro _ ⟨p, h, rfl⟩; exact (aMulNOneLe p).2 fun i => h i trivial
  have d2 : ∀ {W}, W ⊆ shiftedVertexProduct e '' piPower j (B.X r) → down2 e M (levelOrbit M' W) = down2 e M W := fun s => Set.Subset.antisymm (by
    rintro q ⟨p, u, v⟩
    obtain ⟨_, w, -, v⟩ := exists_mutual_orbit_mem a (s.trans hImageSubset) v
    obtain ⟨p₀, m, rfl⟩ := s w
    obtain ⟨c1, c2⟩ := orbit_subvariety_dim_zero a l1 L' (hImageSubset ⟨_, m, rfl⟩)
    obtain ⟨finiteness_branch_of_auxiliary_results, slotLabels⟩ := hT1Spec _ (orbit_hull_mono (Set.singleton_subset_iff.2 ⟨_, m, rfl⟩)) c1
    have : down2 e M (levelOrbit M' {shiftedVertexProduct e p₀}) ⊆ Set.univ.pi fun i => levelOrbit M {p₀ i} := by_contra fun h => Nat.not_lt_zero _
      (((boundAux.2.2.2.2 _ (pi_subvariety hTMod fun i => (orbit_subvariety_dim_zero a l1 L (m i trivial)).1)).2 _ finiteness_branch_of_auxiliary_results
        ⟨fun q h => ⟨p₀, fun i => ⟨m i trivial, h i trivial⟩, mem_orbit_hull rfl⟩, h⟩).trans_eq (slotLabels.trans c2))
    exact ⟨p₀, fun i => ⟨m i trivial, this ⟨p, u, v⟩ i trivial⟩, w⟩) (d1 fun _ => mem_orbit_hull)
  have hSubsetImage2 : ∀ {l p}, IsAdmissibleExtension l (shiftedVertexProduct e p) → pairedLocus l (shiftedVertexProduct e p) ⊆ Set.range (shiftedVertexProduct e) → pairedLocus l (shiftedVertexProduct e p) ⊆ shiftedVertexProduct e '' piPower j (B.X r) := fun o s z u => by
    obtain ⟨q, rfl⟩ := s u
    exact ⟨q, fun i _ => (aMulNOneLe q).1 ((admissible_slice_properties l1 o).2.2.1 u) i, rfl⟩
  have hSubsetImage : ∀ {l p}, IsAdmissibleExtension l (shiftedVertexProduct e p) → pairedLocus l (shiftedVertexProduct e p) ⊆ Set.range (shiftedVertexProduct e) →
      Siegel2.F.Subvariety2 (piPower j (B.X r)) (coordForm (scale2 (stateAt (MixedShimura2.co M) θ))) (down2 e M (pairedLocus l (shiftedVertexProduct e p))) ∧
      Siegel2.F.dim (piPower j (B.X r)) (coordForm (scale2 (stateAt (MixedShimura2.co M) θ))) (down2 e M (pairedLocus l (shiftedVertexProduct e p))) = hFinMod l (shiftedVertexProduct e p) := fun o s => by
    obtain ⟨c1, c2⟩ := L'.alg _ _ (admissible_slice_properties l1 o).1
    rw [← c2, ← d2 (hSubsetImage2 o s)]
    exact hT1Spec _ (orbit_hull_mono (hSubsetImage2 o s)) c1
  have wr : ∀ {p}, shiftedVertexProduct e p ∈ B'.X _ → pairedLocus (specialHull ⊥ (shiftedVertexProduct e p)) (shiftedVertexProduct e p) ⊆ Set.range (shiftedVertexProduct (r := r) e) := fun m z u =>
    have o := (firstIndexCard _).2 ⟨m, _, rfl⟩
    ((firstIndexCard z).1 ((admissible_slice_properties l1 o).2.2.2.le (bot_slice_subset_slice a l1 o u))).2
  have hIsLeast : ∀ {p}, shiftedVertexProduct e p ∈ B'.X _ → IsLeast {Z | isProductSpecial (r := r) e M Z ∧ p ∈ Z} (productSpecialClosure e M p) := fun {p} m => by
    refine ⟨⟨⟨_, p, admissible_bot_span l1 m, wr m, rfl⟩, d0 m (admissible_slice_properties l1 (admissible_bot_span l1 m)).2.1⟩, ?_⟩
    rintro _ ⟨⟨l, p₀, o, s, rfl⟩, p₁, u, v⟩ q ⟨q₁, u', v'⟩
    choose γ g1 δ g2 _ hComp10 hComp11 using fun i => (u i).2
    obtain rfl : _ = p₁ := funext hComp10
    obtain rfl := funext hComp11
    obtain ⟨γ', c1, c2⟩ := exists_product_lowFixing_element a j γ fun i => MixedShimura2.fixes_low_of_mem_level_group a.l (g1 i)
    obtain ⟨δ', finiteness_branch_of_auxiliary_results, slotLabels⟩ := exists_product_congruence_element y.lv _ j _ e normalizePermEnds δ fun i => roundedWeight_le_scaled y.lv _ L.level2.2.1 (g2 i)
    have c : ∀ x, (∀ i, x i ∈ B.X r) → modularAction γ' δ' (shiftedVertexProduct e x) = shiftedVertexProduct e fun i => modularAction (γ i) (δ i) (x i) := fun x h =>
      Prod.ext (c2 _ fun i => (h i).1) (slotLabels fun i => (x i).2)
    obtain ⟨-, -, hPred2, eA⟩ := admissible_slice_properties l1 o
    have hBoundComp := (modular_action_preserves_canonical t l1 hyPolar c1 finiteness_branch_of_auxiliary_results (hPred2 v)).2.1
    rw [c _ fun i => (u i).1] at hBoundComp
    obtain ⟨w, hWidthBound, periodVector3⟩ := hBoundComp.ge v'
    have cube_apply_eq_zero := eA.ge ((admissible_slice_properties l1 (eA.le v)).2.2.2.le (bot_slice_subset_slice a l1 (eA.le v) hWidthBound))
    obtain ⟨x, hx, rfl⟩ := hSubsetImage2 o s cube_apply_eq_zero
    obtain rfl := scaledNOneLe ((c x fun i => hx i trivial).symm.trans periodVector3)
    exact ⟨x, fun i => ⟨hx i trivial, orbit_mem_trans a (Set.singleton_subset_iff.2 (hx i trivial)) ⟨_, g1 i, _, g2 i, _, rfl, rfl⟩ (u' i).2⟩, cube_apply_eq_zero⟩
  have d3 : ∀ {Z}, Siegel2.F.Closed2 (piPower j (B.X r)) (coordForm (scale2 (stateAt (MixedShimura2.co M) θ))) Z → down2 e M (levelOrbit M' (shiftedVertexProduct e '' Z)) ⊆ Z := fun c => by
    rw [d2 (Set.image_mono (MixedShimura2.ProjectiveTransfer.closed_subset_ambient c))]
    rintro q ⟨_, u, p, v, w⟩
    obtain rfl := scaledNOneLe w
    have m := fun i => mem_X_of_mem_contraction a l1 L (u i).1 (u i).2
    exact mem_closed_of_proj_equiv c (fun i _ => m i) v fun i => (L.sep _ (m i) _ (u i).1).2 (orbit_mem_symm a (u i).1 (u i).2)
  have hSubvarietyMem : ∀ {W}, W ⊆ levelOrbit M' (shiftedVertexProduct e '' piPower j (B.X r)) → Siegel2.F.Subvariety2 (B'.X _) (coordForm (stateAt (MixedShimura2.co M') θ')) W →
      Siegel2.F.sectionMassDefect (piPower j (B.X r)) (coordForm (scale2 (stateAt (MixedShimura2.co M) θ))) (isProductSpecial e M) (down2 e M W) =
        Siegel2.F.sectionMassDefect (B'.X _) (coordForm (stateAt (MixedShimura2.co M') θ')) (SpecialSet2 M' ⊥) W := fun {W} s c => by
    obtain ⟨_, ⟨⟨p, m, rfl⟩, u⟩, v⟩ := exists_point_slice_containing a l1 L' (P := shiftedVertexProduct e '' piPower j (B.X r) ∩ W) c (Set.inter_subset_left.trans hImageSubset) fun w h => by
      obtain ⟨z, u, v, v'⟩ := exists_mutual_orbit_mem a hImageSubset (s h)
      exact orbit_hull_mono (Set.singleton_subset_iff.2 (Set.mem_inter u (hom_isSaturated a l1 L' c.1 h v))) v'
    have m := hImageSubset ⟨p, m, rfl⟩
    have o := admissible_bot_span l1 m
    have q := isLeast_special_containing a y t l1 L' m
    rw [defect_eq_dim_sub_of_least a.G.f.hNSucc hSpecFst ⟨⟨q.1.1, v⟩, fun Z h => q.2 ⟨h.1, h.2 u⟩⟩, defect_eq_dim_sub_of_least a.G.f.hNSucc hFirstComp (Z := productSpecialClosure e M p)
      ⟨⟨(hIsLeast m).1.1, (d1 v).trans (d2 (hSubsetImage2 o (wr m))).le⟩, fun Z h => (hIsLeast m).2 ⟨h.1, h.2 (d0 m u)⟩⟩]
    exact congrArg₂ (fun u v : ℕ => (u : ℤ) - v) ((hSubsetImage o (wr m)).2.trans (L'.alg _ _ (admissible_slice_properties l1 o).1).2.symm) (hT1Spec W s c).2
  refine ⟨⟨?_, ⟨?_, fun p m => hIsLeast (hImageSubset ⟨p, m, rfl⟩)⟩, ?_, ?_⟩, fun Z W c ⟨hWidthBound, periodVector3, cube_apply_eq_zero⟩ => ?_⟩
  · rintro _ ⟨l, p, o, s, rfl⟩
    exact (hSubsetImage o s).1
  · have := countable_lieLattice (B := B') (r := r * j)
    refine (Set.countable_range fun l : B'.L (r * j) => down2 e M {z | IsAdmissibleExtension l z}).mono ?_
    rintro _ ⟨l, p, o, -, rfl⟩
    exact ⟨l, congrArg _ (admissible_slice_properties l1 o).2.2.2.symm⟩
  · rintro _ Z p ⟨l, x, n, -, rfl⟩ h T lt -
    obtain ⟨-, hPred2, f, -⟩ := ((l1 g r B).2 l x).2 n
    obtain ⟨c1, c2⟩ := L.alg _ _ n
    obtain ⟨z, hzMem, hzSpec⟩ := exists_point_slice_containing a l1 L c1 hPred2 subset_rfl
    choose q cartanForm_map_one complement_mul_add theta_structure_properties using fun i => exists_mutual_orbit_mem a hPred2 (h i).2.1
    have m := (aMulNOneLe q).2 fun i => hPred2 (cartanForm_map_one i)
    have hAlg := fun z h => (L.alg _ z (admissible_slice_properties l1 (admissible_bot_span l1 h)).1).2
    refine ⟨q, fun i => ⟨hPred2 (cartanForm_map_one i), (L.sep _ (MixedShimura2.ProjectiveTransfer.closed_subset_ambient c1.1 (h i).2.1) _ (hPred2 (cartanForm_map_one i))).2 (complement_mul_add i)⟩,
      (Nat.cast_le.2 ((hSubsetImage (admissible_bot_span l1 m) (wr m)).2.le.trans (hLast l x q n cartanForm_map_one))).trans ?_⟩
    rw [Nat.cast_add, Nat.cast_sum]
    refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
    obtain ⟨n', e1, e2, -⟩ := f _ (cartanForm_map_one i)
    have hBotRel2 := ((((l1 g r B).2 l _).2 n').2.2.1 z (e1.ge hzMem)).2.2.2 ⊥ (bot_le_lie _)
    have hUpperBound := (N.2.2.2.1 _ _ (lt.2 ⟨(isLeast_special_containing a y t l1 L (hPred2 hzMem)).1.1, hzSpec⟩)).trans (hAlg z (hPred2 hzMem)).le
    have hLowerBound := (hAlg _ (hPred2 (cartanForm_map_one i))).ge.trans (N.2.2.2.1 _ _ ((isLeast_special_containing a y t l1 L (hPred2 (cartanForm_map_one i))).2 ⟨(h i).1, by
      obtain ⟨⟨l', x', o, -, e⟩, -, u⟩ := h i
      exact hom_isSaturated a l1 L (e ▸ (L.alg _ _ (admissible_slice_properties l1 o).1).1.1) u (complement_mul_add i)⟩))
    omega
  · intro V Y p c lt h s
    have hSubvarietyOfBot : ∀ Y, uniformAuxiliaryCoordinateData M ⊥ Y → Siegel2.F.Subvariety2 (B.X r) (coordForm (stateAt (MixedShimura2.co M) θ)) Y := by
      rintro _ ⟨l, x, n, -, rfl⟩
      exact (L.alg _ _ n).1
    have hMono := MixedShimura2.ProjectiveTransfer.closed_subset_ambient (hSubvarietyOfBot Y lt.1.1).1
    obtain ⟨n, -, hPred2, -⟩ := admissible_slice_properties l1 (admissible_bot_span l1 ((aMulNOneLe p).2 fun i => hMono (lt.1.2 (h i))))
    have key : ∀ τ : Finset (Fin j), ∀ q, (∀ i, q i ∈ Y) → (∀ i ∉ τ, q i ∈ V) → q ∈ productSpecialClosure e M p := fun τ => by
      induction τ using Finset.induction_on with
      | empty => exact fun q _ u => s fun i _ => u i (Finset.notMem_empty i)
      | insert i τ _ ih =>
        intro q u v
        let F := fun x : Fin j → B.P r => {z | shiftedVertexProduct e (update x i z) ∈ pairedLocus (specialHull ⊥ (shiftedVertexProduct e p)) (shiftedVertexProduct e p)}
        have hBotRel : ∀ x, (F x).Nonempty → uniformAuxiliaryCoordinateData M ⊥ (levelOrbit M (F x)) := fun x ⟨z, m⟩ => by
          obtain ⟨n', e1, -⟩ := (((l1 _ _ B').2 _ _).2 n).2.2.1 _ m
          obtain ⟨k, hkSpec, hkEq⟩ := hRouting _ _ i n'
          refine ⟨k, _, hkSpec, bot_le_lie _, congrArg _ ?_⟩
          simp only [hkEq, e1, update_idem, F]
        obtain ⟨_, ⟨x, ⟨x1, scaled_C_zero_add_beta_le_C_zero_aux⟩, rfl⟩, c'⟩ := PrimeFiltrationFamily.subset_member_of_countable_cover a.G.f.binaryTag hTMod c (((Set.countable_univ_pi fun k => orbit_singleton_countable2 (M := M) (q k)).mono
          (Set.inter_subset_left (t := {x | (F x).Nonempty}))).image fun x => levelOrbit M (F x))
          (by rintro _ ⟨x, h, rfl⟩; exact (hSubvarietyOfBot _ (hBotRel x h.2)).1) fun z m => by
            obtain ⟨x, x1, scaled_C_zero_add_beta_le_C_zero_aux⟩ := ih (update q i z) ((forall_update_iff q fun _ z => z ∈ Y).2 ⟨lt.1.2 m, fun k _ => u k⟩)
              ((forall_update_iff q fun k z => k ∉ τ → z ∈ V).2 ⟨fun _ => m, fun k h h' => v k (by simp [h, h'])⟩)
            have hxMemF : x i ∈ F (update x i (q i)) := by simpa only [F, Set.mem_setOf_eq, update_idem, update_eq_self] using scaled_C_zero_add_beta_le_C_zero_aux
            refine ⟨_, ⟨update x i (q i), ⟨fun k _ => (forall_update_iff x fun k z => z ∈ levelOrbit M {q k}).2 ⟨mem_orbit_hull rfl, fun k h => ?_⟩ k,
              _, hxMemF⟩, rfl⟩, orbit_hull_mono (Set.singleton_subset_iff.2 hxMemF) (update_self i z q ▸ (x1 i).2)⟩
            exact orbit_mem_symm a (x1 k).1 (update_of_ne h z q ▸ (x1 k).2)
        obtain ⟨γ, g1, δ, g2, z, m, e1⟩ := lt.2 ⟨hBotRel x scaled_C_zero_add_beta_le_C_zero_aux, c'⟩ (u i)
        exact ⟨update x i z, fun k => ⟨(aMulNOneLe _).1 (hPred2 m) k, (forall_update_iff x fun k z => q k ∈ levelOrbit M {z}).2
          ⟨⟨γ, g1, δ, g2, z, rfl, e1⟩, fun k _ => orbit_mem_symm a (hMono (u k)) (x1 k trivial)⟩ k⟩, m⟩
    exact (dim_pi_ge_sum hTMod fx _ (fun _ => Y) (fun _ => hSubvarietyOfBot Y lt.1.1) (by simp)).trans (boundAux.2.2.2.1 _ _ fun q u =>
      key Finset.univ q (fun i => u i trivial) fun i v => absurd (Finset.mem_univ i) v)
  · obtain ⟨f1, f2⟩ := N'.2.1 _ (T1 W hWidthBound.1)
    have hImageMono := orbit_hull_mono (M := M') (Set.image_mono (f := shiftedVertexProduct e) (MixedShimura2.ProjectiveTransfer.closed_subset_ambient c))
    have hImageMonoAux := orbit_hull_mono (M := M') (Set.image_mono (f := shiftedVertexProduct e) periodVector3)
    obtain ⟨_, ⟨W', ⟨⟨u1, hu1Spec⟩, -⟩, rfl⟩, hImageSpec⟩ := (boundAux.2.2.1 _ (f1.image (down2 e M)) (by
      rintro _ ⟨W', u, rfl⟩
      exact (hT1Spec W' (u.1.2.trans (hImageMonoAux.trans hImageMono)) u.1.1).1.1)).2 W hWidthBound fun p m => by
        obtain ⟨W', u, v⟩ := f2.le (mem_orbit_hull ⟨p, m, rfl⟩)
        exact ⟨_, ⟨W', u, rfl⟩, d0 (MixedShimura2.ProjectiveTransfer.closed_subset_ambient u.1.1.1 v) v⟩
    obtain rfl := hImageSpec.antisymm ((d1 hu1Spec).trans (d3 hWidthBound.1))
    refine ⟨W', ⟨u1, hu1Spec.trans hImageMonoAux, fun W'' v1 v2 v3 => ?_⟩, rfl⟩
    obtain ⟨hLeft, hRight⟩ := hT1Spec W'' (v3.trans hImageMono) v1
    rw [← hSubvarietyMem (v3.trans hImageMono) v1, ← hSubvarietyMem (hu1Spec.trans (hImageMonoAux.trans hImageMono)) u1]
    refine cube_apply_eq_zero _ hLeft ⟨d1 v2.1, fun h => ?_⟩ ((d1 v3).trans (d3 c))
    exact absurd ((N'.2.2.2.2 _ u1).2 _ v1 v2) (not_lt.2 (hRight.ge.trans ((boundAux.2.2.2.1 _ _ h).trans (hT1Spec W' (hu1Spec.trans (hImageMonoAux.trans hImageMono)) u1).2.le)))
end ShimuraComponentBounds.B
