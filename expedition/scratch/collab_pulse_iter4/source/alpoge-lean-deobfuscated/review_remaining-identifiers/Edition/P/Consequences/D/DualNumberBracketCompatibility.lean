/- Reading edition
Builds two algebra maps into iterated dual numbers from a pair of derivations, checks
their compatibility with inclusions, and derives the Lie bracket identity for the
cotangent relation coefficients.
-/

module
public import P.Consequences.D.DualNumberMapsAndChartSubtraction

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
namespace InfinitesimalFormClosedness
open MvPolynomial TrivSqZeroExt InfinitesimalFormExistence
variable {k : Type} [Field k] {L : Type} [Field L] [Algebra k L]

def dualDoubleOuter (D : Derivation k L L) : DualNumber L →ₐ[k] DualNumber (DualNumber L) :=
  dualNumberHom (AlgHom.id k _) (fun u => inl (D u.fst) + inr (D u.snd)) (fun a b => by ext <;> simp <;> ring)
    (fun a b => by ext <;> simp [D.leibniz, smul_eq_mul] <;> ring) (fun c => by ext <;> simp [algebraMap_eq_inl'])

def dualDoubleInner (D' : Derivation k L L) : DualNumber L →ₐ[k] DualNumber (DualNumber L) :=
  dualNumberHom ((derivationDualHom D').comp (fstHom k L L)) (fun u => derivationDualHom D' u.snd) (fun a b => by simp)
    (fun a b => by simp; ring) (fun c => by simp [algebraMap_eq_inl'])

theorem outer_comp_inl (D : Derivation k L L) :
    (dualDoubleOuter D).comp (inlAlgHom k L L) = (outerDualNumberHom L).comp (derivationDualHom D) :=
  AlgHom.ext fun t => by ext <;> simp [dualDoubleOuter, outer_dual_inclusion_apply, dual_number_hom_apply, derivation_dual_hom_apply]

theorem inner_comp_inl (D' : Derivation k L L) :
    (dualDoubleInner D').comp (inlAlgHom k L L) = (inlAlgHom k (DualNumber L) (DualNumber L)).comp (derivationDualHom D') :=
  AlgHom.ext fun t => by ext <;> simp [dualDoubleInner, dual_number_hom_apply, derivation_dual_hom_apply]

theorem inl_comp_inl_eq :
    (inlAlgHom k (DualNumber L) (DualNumber L)).comp (inlAlgHom k L L) = (outerDualNumberHom L).comp (inlAlgHom k L L) :=
  AlgHom.ext fun t => by ext <;> simp [outer_dual_inclusion_apply]

end InfinitesimalFormClosedness

open MvPolynomial TrivSqZeroExt InfinitesimalFormExistence InfinitesimalFormClosedness in
theorem bracket_relation_holds : InfinitesimalFormClosedness := by
  intro k _ r ι ρ T o e c h0 ht hc L _ _ b x hb hxb hXb a D D'
  obtain ⟨P, hP⟩ := T.exists_point_of_chart_solution hb hxb hXb
  have hDiffBound : ∀ D : Derivation k L L, T.FieldInequalityAt (T.map (derivationDualHom D) P - T.map (inlAlgHom k L L) P) o
      fun a => inl (algebraMap k L (e a)) + inr (∑ l, aeval x (c a b l) * D (x l)) := fun D =>
    hc L b x (fun l => D (x l)) _ _ (T.mapsTo3 _ hP) (T.mapsTo3 _ hP)
  have hQ' : T.FieldInequalityAt (T.map (inlAlgHom k (DualNumber L) (DualNumber L)) (T.map (derivationDualHom D') P)) b
      fun l => inl (derivationDualHom D' (x l)) := T.mapsTo3 _ (T.mapsTo3 _ hP)
  have hP1 : T.FieldInequalityAt (T.map (dualDoubleOuter D) (T.map (derivationDualHom D') P)) b
      fun l => inl (derivationDualHom D' (x l)) + inr (inl (D (x l)) + inr (D (D' (x l)))) :=
    chart_coords_congr T (T.mapsTo3 _ (T.mapsTo3 _ hP)) (by funext l; ext <;> simp [dualDoubleOuter, dual_number_hom_apply, derivation_dual_hom_apply])
  have hP2 : T.FieldInequalityAt (T.map (dualDoubleInner D') (T.map (derivationDualHom D) P)) b
      fun l => inl (derivationDualHom D' (x l)) + inr (derivationDualHom D' (D (x l))) :=
    chart_coords_congr T (T.mapsTo3 _ (T.mapsTo3 _ hP)) (by funext l; ext <;> simp [dualDoubleInner, dual_number_hom_apply, derivation_dual_hom_apply])
  have h12 := identity_chart_sub_of_additive T h0 ht (hc _ b _ _ _ _ hP1 hQ') (hc _ b _ _ _ _ hP2 hQ')
  rw [sub_sub_sub_cancel_right] at h12
  have hX1 : T.FieldInequalityAt (T.map (swap L) (T.map (dualDoubleOuter D) (T.map (derivationDualHom D') P - T.map (inlAlgHom k L L) P))) o
      fun a => inl (algebraMap k (DualNumber L) (e a)) +
        inr (inl (∑ l, aeval x (c a b l) * D' (x l)) + inr (D (∑ l, aeval x (c a b l) * D' (x l)))) :=
    chart_coords_congr T (T.mapsTo3 _ (T.mapsTo3 _ (hDiffBound D')))
      (by funext a; ext <;> simp [swap_apply2, dualDoubleOuter, dual_number_hom_apply, algebraMap_eq_inl'])
  have hX2 : T.FieldInequalityAt (T.map (swap L) (T.map (inlAlgHom k (DualNumber L) (DualNumber L))
      (T.map (derivationDualHom D') P - T.map (inlAlgHom k L L) P))) o
      fun a => inl (algebraMap k (DualNumber L) (e a)) + inr (inl (∑ l, aeval x (c a b l) * D' (x l))) :=
    chart_coords_congr T (T.mapsTo3 _ (T.mapsTo3 _ (hDiffBound D'))) (by funext a; ext <;> simp [swap_apply2, algebraMap_eq_inl'])
  have hSwapCoords := chart_coords_congr T (T.mapsTo3 (swap L) (identity_chart_sub_of_additive T h0 ht hX1 hX2))
    (show _ = fun a => inl (algebraMap k (DualNumber L) (e a)) +
      inr (inr (D (∑ l, aeval x (c a b l) * D' (x l)))) by
        funext a; ext <;> simp [swap_apply2, algebraMap_eq_inl'])
  rw [map_sub, map_map_of_comp_eq T (swap L) (swap L) (AlgHom.id k _) (fun s => by ext <;> simp [swap_apply2]),
    map_map_of_comp_eq T (swap L) (swap L) (AlgHom.id k _) (fun s => by ext <;> simp [swap_apply2]), T.map_id,
    T.map_id] at hSwapCoords
  have hDerivCoords : T.FieldInequalityAt (T.map (dualDoubleInner D') (T.map (derivationDualHom D) P - T.map (inlAlgHom k L L) P)) o
      fun a => inl (algebraMap k (DualNumber L) (e a)) +
        inr (inl (∑ l, aeval x (c a b l) * D (x l)) + inr (D' (∑ l, aeval x (c a b l) * D (x l)))) :=
    chart_coords_congr T (T.mapsTo3 _ (hDiffBound D))
      (by funext a; ext <;> simp [dualDoubleInner, dual_number_hom_apply, derivation_dual_hom_apply, algebraMap_eq_inl'])
  have hOuterCoords : T.FieldInequalityAt (T.map (outerDualNumberHom L) (T.map (derivationDualHom D) P - T.map (inlAlgHom k L L) P)) o
      fun a => inl (algebraMap k (DualNumber L) (e a)) + inr (inl (∑ l, aeval x (c a b l) * D (x l))) :=
    chart_coords_congr T (T.mapsTo3 _ (hDiffBound D)) (by funext a; ext <;> simp [outer_dual_inclusion_apply, algebraMap_eq_inl'])
  have hV := identity_chart_sub_of_additive T h0 ht hSwapCoords (identity_chart_sub_of_additive T h0 ht hDerivCoords hOuterCoords)
  have e1 : T.map (dualDoubleOuter D) (T.map (inlAlgHom k L L) P) = T.map (outerDualNumberHom L) (T.map (derivationDualHom D) P) := by
    rw [T.map_map, T.map_map, outer_comp_inl]
  have e2 : T.map (dualDoubleInner D') (T.map (inlAlgHom k L L) P) =
      T.map (inlAlgHom k (DualNumber L) (DualNumber L)) (T.map (derivationDualHom D') P) := by
    rw [T.map_map, T.map_map, inner_comp_inl]
  have hInlComp : T.map (inlAlgHom k (DualNumber L) (DualNumber L)) (T.map (inlAlgHom k L L) P) =
      T.map (outerDualNumberHom L) (T.map (inlAlgHom k L L) P) := by
    rw [T.map_map, T.map_map, inl_comp_inl_eq]
  have hCommutator : T.map (dualDoubleOuter D) (T.map (derivationDualHom D') P - T.map (inlAlgHom k L L) P) -
      T.map (inlAlgHom k (DualNumber L) (DualNumber L)) (T.map (derivationDualHom D') P - T.map (inlAlgHom k L L) P) -
      (T.map (dualDoubleInner D') (T.map (derivationDualHom D) P - T.map (inlAlgHom k L L) P) -
        T.map (outerDualNumberHom L) (T.map (derivationDualHom D) P - T.map (inlAlgHom k L L) P)) =
      T.map (dualDoubleOuter D) (T.map (derivationDualHom D') P) - T.map (dualDoubleInner D') (T.map (derivationDualHom D) P) := by
    simp only [map_sub, e1, e2, hInlComp]; abel
  rw [hCommutator] at hV
  have key := congrArg (fun u => u.snd.snd) (congrFun (chart_coords_unique T hV h12) a)
  simp only [aeval_map_coords2] at key
  simp [derivation_dual_hom_apply, TrivSqZeroExt.snd_sum, Derivation.commutator_apply, mul_sub, Finset.sum_sub_distrib,
    Finset.sum_add_distrib] at key ⊢
  clear * - key
  linear_combination key

end ArithmeticResults.LogCotangent2
