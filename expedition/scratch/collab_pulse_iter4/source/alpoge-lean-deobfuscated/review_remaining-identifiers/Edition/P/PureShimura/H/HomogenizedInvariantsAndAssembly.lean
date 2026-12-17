/- Reading edition
Defines a homogenized invariant attached to degree one coordinates, proves it is
compatible with Frobenius maps and has bounded degree, then assembles many hypotheses into
a final statement.
-/

import P.PureShimura.R.ReductionEquivalenceTransport
import P.PureShimura.P.PrimePowerLevelAndFrobeniusAssembly

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.isBoundedMeasurable2
open PureShimura2.LinearGroup hiding k
open Matrix PureShimura2.L PureShimura2.LinearGroup.SubmoduleModel PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.MatrixGroup.AuxiliaryBounds.termModel
variable {T : AuxiliaryBounds} {a : Fin (T.n + 1) → T.R} {J : T.R}

def IsHeightData (a : Fin (T.n + 1) → T.R) (J : T.R) : Prop := (∀ b, T.extendedDegree 1 (a b)) ∧ ∀ t : Fin T.n → T.F,
  (∀ b, T.φ (t b) = T.ι (a b.succ) / T.ι (a 0)) → T.ι J = T.ι (a 0) ^ (T.k * (T.n + 1)) * T.detPowerForm t
theorem IsHeightData.map (h : IsHeightData a J) {σ Φ} (s : T.IsFrobeniusMatrix σ Φ) : IsHeightData (fun b => Φ (a b)) (Φ J) := ⟨fun b => s.2.1 _ _ (h.1 b), fun t' e => by
  choose t ht using fun b : Fin T.n => exists_phi_eq_div (h.1 b.succ) (h.1 0)
  rw [← ext_iota, h.2 t ht, map_mul, map_pow, ext_iota, s.2.2 t t' fun b => by rw [e, ht, map_div₀, ext_iota, ext_iota]]⟩
theorem IsHeightData.eq (h : IsHeightData a J) {a' J'} (h' : IsHeightData a' J') (n : a 0 ≠ 0) (n' : a' 0 ≠ 0) (e : ∀ b, a b * a' 0 = a' b * a 0) :
    J' * a 0 ^ (T.k * (T.n + 1)) = J * a' 0 ^ (T.k * (T.n + 1)) := iota_injective (by
  choose t ht using fun b : Fin T.n => exists_phi_eq_div (h.1 b.succ) (h.1 0)
  rw [map_mul, map_mul, h.2 t ht, h'.2 t fun b => by
    rw [ht, div_eq_div_iff ((map_ne_zero_iff _ iota_injective).2 n) ((map_ne_zero_iff _ iota_injective).2 n'), ← map_mul, ← map_mul, e], map_pow, map_pow]
  ring)
theorem IsHeightData.degree4 (h : IsHeightData a J) : T.extendedDegree (T.k * (T.n + 1) + 1) J := by
  choose t ht using fun b : Fin T.n => exists_phi_eq_div (h.1 b.succ) (h.1 0)
  have q := h.2 t ht
  obtain ⟨j, f, g, u, v, e⟩ := (T.mem_const_range_iff _).1 ⟨T.h * (of fun a b => T.d a (t b)).det ^ T.k, rfl⟩
  rw [detPowerForm, e] at q
  by_cases c : g = 0
  · rw [iota_injective (q.trans (by simp [c] : _ = T.ι 0))]; exact fun _ _ => by simp
  have d := degree_mul4 (degree_mul4 (extended_degree_pow (h.1 0) (T.k * (T.n + 1))) T.hNeZeroUnit.2) u
  rw [one_mul, ← iota_injective (show T.ι (J * g) = T.ι (a 0 ^ _ * T.ν * f) by
    rw [map_mul, q, map_mul, map_mul, map_pow, mul_assoc, mul_assoc, div_mul_cancel₀ _ ((map_ne_zero_iff _ iota_injective).2 c), mul_assoc])] at d
  have := torusCoaction_homogeneous d
  rw [map_mul, torusCoaction_homogeneous v, ← Polynomial.monomial_mul_monomial, mul_left_inj' (by simpa using c)] at this
  simpa [this] using coeff_torusCoaction_homogeneous J (T.k * (T.n + 1) + 1)

theorem algebraic_transfer (fn : GaloisTransportOfHomomorphisms) : Lattice3.FrobLiftConjugatesGenerators := by
  rintro D C M T o m p t is σ y y' u Ψ g g' k - ⟨hMapRelation, hCoordEq, mk⟩ li
  obtain ⟨d, h⟩ := (o.inj.2 _).1 ⟨g, rfl⟩
  obtain ⟨d', h'⟩ := (o.inj.2 _).1 ⟨g', rfl⟩
  obtain ⟨u', w, -⟩ := (inverse_matching_holds D (correspondenceOfDatum C) σ _ _ u k).1
  have p2 := Nat.mul_pos p p
  have lv : ∀ g, ∀ γ ∈ D.level2 M, o.mat g = queryKey γ.1 → g ∈ m.Γ := fun g γ a e => (is.level2 g).2 ⟨γ, a, by rw [e, one_mul, mul_one]⟩
  have key : ∀ y, ∃ s : ℂ, s ≠ 0 ∧ ∀ j, ∀ f ∈ T.fixedPoints m.Γ, T.extendedDegree j f → Ψ f = f → T.ev y (T.ρ g' (Ψ (T.ρ g⁻¹ f))) = s ^ j * T.ev y f := fun y => by
    obtain ⟨_, v, n, e⟩ := exists_conj_preimage2 inverse_matching_holds (T := correspondenceOfDatum C) k (Nat.mul_pos p2 (pow_pos h.1 2)) ((t.mul_right _).mul_right _) _
      (o.im.1.le ⟨g'⁻¹ • y, rfl⟩)
    obtain ⟨x, rfl⟩ := o.im.1.ge (C.wf _ _ _ _ n).1
    obtain ⟨_, v', n', e'⟩ := (correspondenceOfDatum C).tot _ σ _ _ u p2 (t.mul_right _) k _ (h.2.1.2 _ (C.wf _ _ _ _ n).1)
    obtain ⟨r, q, -, c⟩ := modularAction fn h h' p2 (t.mul_right _) w.c w.symm.c w.i ((ratCongr_iff_limMatrix_intertwines w.c w.c).1 li) n n' e
      (sameValueAt_trans (sameValueAt_mul2 e' congr_refl2) (w.inv _ p2).2)
    rw [← o.eqv, ← o.eqv, smul_inv_smul] at q
    obtain ⟨s₂, q₂⟩ := mk M m.Γ p lv _ _ r q (sameValueAt_trans c e')
    obtain ⟨s₁, q₁⟩ := mk (M * d ^ 2) (m.Γ.comap (MulAut.conj g).toMonoidHom) (Nat.mul_pos p (pow_pos h.1 2)) (fun a γ b z =>
      let ⟨γ', b', z'⟩ := exists_conjugate_congruence h b
      lv (g * a * g⁻¹) γ' b' (by rw [map_mul, map_mul, z, z', mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one])) _ _ v n
      (mul_assoc M M _ ▸ e)
    refine ⟨s₂ / s₁, by simp, fun j f b dg z => ?_⟩
    have e1 := (hMapRelation.2.1 _ _ (homogeneous_rho (g := g⁻¹) dg) s₁ _).symm.trans (q₁ _ fun a r => by
      rw [← rho_mul_apply, show a * g⁻¹ = g⁻¹ * (g * a * g⁻¹) by group, rho_mul_apply, b (g * a * g⁻¹) r])
    rw [ev_rho g⁻¹, inv_inv, ← q₂ f b, z, show T.ev _ f = _ from dg s₂ y] at e1
    rw [ev_rho, div_pow, div_mul_eq_mul_div, ← e1, mul_div_cancel_left₀ _ (by simp)]
  have hKeySpec := fun y i => (key y).choose_spec.2 1 _ (m.z_mem_invariants i) (m.hOneLeZ2 i) (hCoordEq i)
  refine fun i => (T.ρ g').injective ((eq_of_agree_on_eigenvectors fun y => ?_).trans (rho_rho_inv g' _).symm)
  obtain ⟨I, n, -⟩ := m.theta_tangent_eq_zero_of_proportional y
  rw [map_mul, mul_ne_zero_iff] at n
  have n0 : m.z (I 0) ≠ 0 := fun z => n.1 (by rw [z, map_zero])
  have j : IsHeightData (fun b => m.z (I b)) (m.J I) := ⟨fun b => m.hOneLeZ2 _, m.jac I⟩
  have hMappedRelation := j.map hMapRelation
  simp only [hCoordEq] at hMappedRelation
  have e := congrArg (T.ev y) (j.eq (((j.map (o.can.1 g⁻¹)).map hMapRelation).map (o.can.1 g')) n0 (by simpa using n0) fun b => eq_of_agree_on_eigenvectors fun x =>
    (map_mul _ _ _).trans (((congrArg _ (hKeySpec x _)).trans (by ring)).trans ((congrArg (· * _) (hKeySpec x _)).symm.trans (map_mul _ _ _).symm)))
  rw [map_mul, map_mul, map_pow, map_pow] at e
  replace e := (congrArg (· * _) ((key y).choose_spec.2 _ _ (m.hJMem5 I) j.degree4 (mul_right_cancel₀ (pow_ne_zero _ n0)
    (j.eq hMappedRelation n0 n0 fun _ => rfl)))).symm.trans (e.trans (congrArg (_ * · ^ _) (hKeySpec y _)))
  rw [hKeySpec, pow_one, mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero (T.k * (T.n + 1)) (key y).choose_spec.1) n.2)
    (pow_ne_zero (T.k * (T.n + 1)) n.1)) (show _ * (key y).choose = _ * 1 by linear_combination e), one_mul]

theorem main_theorem_of_inputs4 (idealUnit : Siegel2.F.GaloisTransitivity) (p1 : Siegel2.F.hMulBound6) (hFrob5 : Siegel2.F.GenericPointOverCountable) (frameworkInput : F.SpecialPointCountabilityAndDensity) (c2 : F.hTwoLeC) (inertia_of_inputs : F.InertiaFiniteness) (ib : BoundedQuotientIntegralOver) (bounds_pull : stabilizes)
    (hDim10 : ExistsJointDomainModels) (sg : FullModelReductionAbove) (b2 : ReductionMatchesSubfamily) : normProduct.goodReductionFromInputs := fun ⟨_, _, _, _, fn, hFunctionAux, _, dep, _, _, _, _, _, sp, _⟩ =>
  have hUnitAux := special_residues_of_inputs idealUnit frameworkInput inertia_of_inputs (of_algebraic_integer_galois c2) hFunctionAux (exists_root_of_pow_eq sp)
  main_theorem_holds idealUnit frameworkInput (of_algebraic_integer_galois c2) hDim10 sg linear_combination_not_torsion pairModel_property scaled_translate_of_good_reduction hkBound6 model_projection_properties b2 (move fn) hUnitAux (good_reduction_residues_of_inputs idealUnit inertia_of_inputs frameworkInput hDim10 sg linear_combination_not_torsion pairModel_property star exists_bounded_algebraic_lift model_projection_properties level3_galois_action_lift hUnitAux)
    (level_witness_of_inputs idealUnit (move fn) (similitude_valuation_squaring dep bounds_pull hDim10 exists_bounded_algebraic_lift (pow_bound_le_counting_bound p1 hFrob5 ib) model_projection_properties))

end PureShimura2.isBoundedMeasurable2
