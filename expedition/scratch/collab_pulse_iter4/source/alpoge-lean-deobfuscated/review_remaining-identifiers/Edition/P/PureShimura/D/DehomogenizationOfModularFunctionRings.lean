/- Reading edition
Relates homogeneous elements of a graded function ring to level subrings via a
dehomogenization map, matching integrality, invariance and congruence-group membership on
both sides.
-/

import P.PureShimura.M.ModelCompatibilityAndReductionHypotheses
import P.PureShimura.S.SubringChartsAndValueCompatibility
import P.PureShimura.G.GoodReductionDehomogenization

set_option autoImplicit false
noncomputable section
namespace PureShimura2.extendLie.DegreeProjectionAndEtale
open PureShimura2.normProduct CompatibleTransport Subring
open MatrixGroup (AuxiliaryBounds TorsionExponents Is)
open MatrixGroup.AuxiliaryBounds (iota_injective ext_iota ev_rho rho_mul_apply rho_rho_inv degree_mul4 extended_degree_pow homogeneous_rho homogeneous_algebraMap coeff_torusCoaction_homogeneous torusCoaction_homogeneous torusCoaction_eval_one eq_zero_of_ev eq_of_agree_on_eigenvectors IsTrivialOn)
open matrixSubring2 (Val)
open isBoundedMeasurable2 (GradingRep)
variable {D : Datum2} {C : D.ThetaFamilyData} {s : GradedPairingData} {K : TriBits} {T : AuxiliaryBounds} {o : TorsionExponents T D} {m : T.termModel} {ε : m.κ ≃ Fin (C.r 3)} {W : CompatibleTransport D C s K}
  {ψ : W.F ≃+* T.F} {f f' z : T.R} {j j' M : ℕ} {g : T.G} {x : T.X} {a b : W.F} {i : Fin (C.r 3)} {e : T.R →+* W.F}
  {V : ValuationSubring ℂ} {A : Subgroup T.G} {y : Vec2 D.n ℝ}

theorem extendedDegree_add (h : T.extendedDegree j f) (h' : T.extendedDegree j f') : T.extendedDegree j (f + f') := fun s x => by simp only [map_add, h s x, h' s x, mul_add]
theorem extendedDegree_one : T.extendedDegree 0 1 := fun s x => by simp
theorem homogeneous_zero2 : T.extendedDegree j 0 := fun s x => by simp
theorem homogeneous_pow4 (h : T.extendedDegree 1 z) (n : ℕ) : T.extendedDegree n (z ^ n) := by have := extended_degree_pow h n; rwa [one_mul] at this
theorem extendedDegree_of_mul (n : f' ≠ 0) (h' : T.extendedDegree j' f') (h : T.extendedDegree (j + j') (f * f')) : T.extendedDegree j f := by
  have e : T.indicatorWeight f = Polynomial.monomial j f := mul_right_cancel₀ (b := Polynomial.monomial j' f') (by simpa using n) (by
    rw [Polynomial.monomial_mul_monomial, ← torusCoaction_homogeneous h, map_mul, torusCoaction_homogeneous h'])
  have := coeff_torusCoaction_homogeneous f j
  rwa [e, Polynomial.coeff_monomial_same] at this
theorem iota_ne_zero (n : f ≠ 0) : T.ι f ≠ 0 := (map_ne_zero_iff _ iota_injective).2 n
theorem ne_zero_of_ev_ne_zero (n : T.ev x f ≠ 0) : f ≠ 0 := fun e => n (by rw [e, map_zero])
theorem mem_fixed_bot2 (f : T.R) : f ∈ T.fixedPoints ⊥ := fun g m => by rw [Subgroup.mem_bot.1 m, map_one]; rfl
theorem rescaleUnit (a : T.F) : ∃ j p q, T.extendedDegree j p ∧ T.extendedDegree j q ∧ q ≠ 0 ∧ T.φ a * T.ι q = T.ι p := by
  obtain ⟨j, p, q, u, v, w⟩ := (T.mem_const_range_iff _).1 ⟨a, rfl⟩
  by_cases c : q = 0
  · exact ⟨0, 0, 1, homogeneous_zero2, extendedDegree_one, one_ne_zero, by simp [w, c]⟩
  · exact ⟨j, p, q, u, v, c, by rw [w, div_mul_cancel₀ _ (iota_ne_zero c)]⟩
theorem exists_homogeneous_rep {S : Subring T.R} (co : ∀ f ∈ S, ∀ j, (T.indicatorWeight f).coeff j ∈ S) (z : S) (hOneLeZ2 : T.extendedDegree 1 z.1) (b : S) :
    ∃ (N : ℕ) (b' : S), T.extendedDegree N b'.1 ∧ ∀ (X : Type) [CommRing X] (v : S →+* X), v z = 1 → v b' = v b := by
  have e : ∑ j ∈ Finset.range ((T.indicatorWeight b.1).natDegree + 1), (⟨_, co _ b.2 j⟩ : S) = b := Subtype.ext (by
    simpa [Polynomial.eval_eq_sum_range] using torusCoaction_eval_one b.1)
  refine ⟨(T.indicatorWeight b.1).natDegree, ∑ j ∈ Finset.range ((T.indicatorWeight b.1).natDegree + 1), ⟨_, co _ b.2 j⟩ * z ^ ((T.indicatorWeight b.1).natDegree - j),
    Finset.sum_induction _ (fun c : S => T.extendedDegree _ c.1) (fun _ _ => extendedDegree_add) homogeneous_zero2 fun j k => ?_, fun X _ v u => .trans ?_ (congrArg v e)⟩
  · have := degree_mul4 (coeff_torusCoaction_homogeneous b.1 j) (homogeneous_pow4 hOneLeZ2 ((T.indicatorWeight b.1).natDegree - j))
    rwa [Nat.add_sub_cancel' (Finset.mem_range_succ_iff.1 k)] at this
  · simp only [map_sum, map_mul, map_pow, u, one_pow, mul_one]
theorem exists_group_elem_of_commensurator {d : ℕ} {α : SquareMatrix D.n ℚ} (o : TorsionExponents T D) (h : IsBoundedIsogeny D D d α) : ∃ g, o.mat g = α := (o.inj.2 α).2 ⟨d, h⟩
theorem mem_level_group_iff (L : GradingRep (D' := D) o 1 M A) : g ∈ A ↔ ∃ γ ∈ D.level2 M, o.mat g = queryKey γ.1 := by
  simpa only [Matrix.one_mul, Matrix.mul_one] using L g
theorem exists_mem_eq_cast (L : GradingRep (D' := D) o 1 M A) {γ : IntGL D.n} (h : γ ∈ D.level2 M) : ∃ g ∈ A, o.mat g = queryKey γ.1 :=
  let ⟨g, u⟩ := exists_group_elem_of_commensurator o (rationalAut_of_mem_congruenceSubgroup h); ⟨g, (mem_level_group_iff L).2 ⟨γ, h, u⟩, u⟩
theorem mem_logT_iff_forall (L : GradingRep (D' := D) o 1 M A) : a ∈ W.logT M ↔ ∀ g ∈ A, W.π (o.mat g) a = a := mem_invariantSubring_iff.trans
  ⟨fun h _ k => let ⟨γ, u, v⟩ := (mem_level_group_iff L).1 k; v ▸ h γ u, fun h _ k => let ⟨g, u, v⟩ := exists_mem_eq_cast L k; v ▸ h g u⟩
theorem le_gamma (h : Is o 1 C 3 m) (v : IsPositiveMultipleOfThree M) (L : GradingRep (D' := D) o 1 M A) : A ≤ m.Γ := fun _ k =>
  let ⟨γ, u, w⟩ := (mem_level_group_iff L).1 k; (mem_level_group_iff h.level2).2 ⟨γ, roundedWeight_le_scaled v.2 u, w⟩
theorem level_group_properties (h : Is o 1 C 3 m) (v : IsPositiveMultipleOfThree M) (L : GradingRep (D' := D) o 1 M A) : m.logT A :=
  ⟨(o.op A).2 ⟨M, v.1, fun _ γ u w => (mem_level_group_iff L).2 ⟨γ, u, w⟩⟩, le_gamma h v L, ⟨fun g k c => by
    obtain ⟨γ, u, w⟩ := (mem_level_group_iff L).1 k
    obtain ⟨δ, u', w'⟩ := (mem_level_group_iff h.level2).1 c.2
    obtain ⟨γ', p, q⟩ := exists_congruence_conj_mul (M := M) (rationalAut_of_mem_congruenceSubgroup u') (δ := γ) (by simpa using u)
    refine (mem_level_group_iff (g := c.1 * g.1 * c.1⁻¹) L).2 ⟨γ', p, ?_⟩
    rw [← w, ← w'] at q
    rw [map_mul, map_mul]
    exact (congrArg (· * o.mat c.1⁻¹) q).trans (by rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one])⟩⟩
theorem exists_gradingRep (o : TorsionExponents T D) (M : ℕ) : ∃ A, GradingRep (D' := D) o 1 M A :=
  ⟨⟨⟨⟨{g | ∃ γ ∈ D.level2 M, o.mat g = queryKey γ.1}, fun ⟨γ, u, w⟩ ⟨δ, u', w'⟩ => ⟨γ * δ, mul_mem u u', by rw [map_mul, w, w', cast_mul_val]⟩⟩,
    1, one_mem _, (map_one _).trans cast_one2.symm⟩, fun ⟨γ, u, w⟩ => ⟨γ⁻¹, inv_mem u, by
      rw [← cast_inv2, ← w]; exact (Matrix.inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])).symm⟩⟩,
    fun g => by simp only [Matrix.one_mul, Matrix.mul_one]; rfl⟩
theorem inj (ψ : W.F ≃+* T.F) (h : T.φ (ψ a) = T.φ (ψ b)) : a = b := ψ.injective (T.φ.injective h)
def normalized (ψ : W.F ≃+* T.F) (z : T.R) (e : T.R →+* W.F) : Prop := z ≠ 0 ∧ ∀ j f, T.extendedDegree j f → T.φ (ψ (e f)) = T.ι f / T.ι z ^ j
theorem normalized.iff (h : normalized ψ z e) (d : T.extendedDegree j f) : T.φ (ψ a) * T.ι z ^ j = T.ι f ↔ e f = a := by
  rw [← eq_div_iff (pow_ne_zero _ (iota_ne_zero h.1)), ← h.2 j f d]
  exact ⟨fun u => (inj ψ u).symm, fun u => u ▸ rfl⟩
theorem normalized.one2 (h : normalized ψ z e) (d : T.extendedDegree 1 z) : e z = 1 := (h.iff d).1 (by simp)

variable (t : Compat o m ε W ψ)
include t
theorem traceOrthogonalCenter (g g' : T.G) (l i) : T.φ (ψ (W.ζ (o.mat g) l / W.ζ (o.mat g') i)) =
    T.ι (T.ρ g⁻¹ (m.z (ε.symm l))) / T.ι (T.ρ g'⁻¹ (m.z (ε.symm i))) := by
  rw [map_div₀, map_div₀, ← t.algRoot, ← t.algRoot, mul_div_mul_right _ _ (iota_ne_zero T.hNeZeroUnit.1)]
theorem hOneLeZ2 (g : T.G) (l i) : T.φ (ψ (W.ζ (o.mat g) l / W.ζ 1 i)) = T.ι (T.ρ g⁻¹ (m.z (ε.symm l))) / T.ι (m.z (ε.symm i)) := by
  have := traceOrthogonalCenter t g 1 l i
  rwa [map_one o.mat, inv_one, map_one T.ρ] at this
theorem thetaPowerProducts (i l) : T.φ (ψ (W.f i l)) = T.ι (m.z (ε.symm l)) / T.ι (m.z (ε.symm i)) := by
  have := hOneLeZ2 t 1 l i
  rwa [map_one o.mat, inv_one, map_one T.ρ] at this
theorem zeta_ne_zero_iff : W.ζ 1 i ≠ 0 ↔ m.z (ε.symm i) ≠ 0 := by
  have := t.algRoot 1 i
  rw [map_one o.mat, inv_one, map_one T.ρ, AlgEquiv.one_apply] at this
  rw [← map_ne_zero_iff _ iota_injective (x := m.z _), ← this]
  simp [T.hNeZeroUnit.1]
theorem exists_normalized_hom (n : W.ζ 1 i ≠ 0) : ∃ e, normalized ψ (m.z (ε.symm i)) e :=
  let ⟨e, h⟩ := MatrixGroup.AuxiliaryBounds.exists_normalized_hom (m.hOneLeZ2 _) ((zeta_ne_zero_iff t).1 n)
  ⟨ψ.symm.toRingHom.comp e, h.1, fun j f d => (congrArg T.φ (ψ.apply_symm_apply _)).trans (h.2 j f d)⟩
theorem action_transport_identity (u : T.φ (ψ a) * T.ι f' = T.ι f) (g : T.G) : T.φ (ψ (W.π (o.mat g) a)) * T.ι (T.ρ g⁻¹ f') = T.ι (T.ρ g⁻¹ f) := by
  have := congrArg (T.ext (T.ρ g⁻¹).toRingEquiv) u
  rwa [map_mul, ext_iota, ext_iota, ← t.pi] at this
variable (h : normalized ψ (m.z (ε.symm i)) e)
include h
theorem dehomog_algebraMap (c : AlgNumbers) : e (algebraMap _ _ c) = algebraMap _ _ c := (h.iff (homogeneous_algebraMap c)).1 (by rw [t.cs, pow_zero, mul_one])
theorem dehomog_coord_eq (l) : e (m.z (ε.symm l)) = W.f i l := inj ψ (by rw [h.2 1 _ (m.hOneLeZ2 _), thetaPowerProducts t, pow_one])
theorem dehomog_mem_Z : ∀ f ∈ m.A V ⊤, e f ∈ W.Z V.toSubring i := m.aLeM (S := (W.Z V.toSubring i).comap e)
  (fun c u => show e _ ∈ _ from (dehomog_algebraMap t h c).symm ▸ le_sup_left (a := constantLift _ _) (algebraMap_mem5 u))
  fun k => show e (m.z k) ∈ W.Z _ i by rw [← ε.symm_apply_apply k, dehomog_coord_eq t h]; exact ratio_mem_chartSubring _
theorem dehomog_integral_mem (u : IsIntegral (m.A V ⊤) f) : e f ∈ W.normalization4 (W.Z V.toSubring i) := u.map_of_comp_eq (e.restrict _ _ (dehomog_mem_Z t h)) e rfl
theorem pi_ev_eq_rho (k : g ∈ m.Γ) (f : T.R) : W.π (o.mat g) (e f) = e (T.ρ g⁻¹ f) := by
  obtain ⟨N, c, u, rfl⟩ := T.inducedMap f
  simp only [map_sum]
  refine Finset.sum_congr rfl fun j _ => ((h.iff (homogeneous_rho (u j))).1 ?_).symm
  have := action_transport_identity t ((congrArg _ (map_pow T.ι _ j)).trans ((h.iff (u j)).2 rfl)) g
  rwa [map_pow, m.z_mem_invariants _ _ (inv_mem k), map_pow] at this
theorem dehomog_mem_B (v : IsPositiveMultipleOfThree M) (L : GradingRep (D' := D) o 1 M A) : ∀ f ∈ m.B V A, e f ∈ W.B V.toSubring M i := fun f u =>
  ⟨(mem_logT_iff_forall L).2 fun g k => by rw [pi_ev_eq_rho t h (le_gamma t.is.1 v L k), (m.mem_integral_iff.1 u).1 _ (inv_mem k)], dehomog_integral_mem t h (m.mem_integral_iff.1 u).2⟩
theorem exists_homogeneous_preimage_Z (u : a ∈ W.Z V.toSubring i) : ∃ j, ∃ f ∈ m.A V ⊤, T.extendedDegree j f ∧ e f = a := by
  obtain ⟨f, k, rfl⟩ := chartSubring_le (S := (m.A V ⊤).map e) (lift_le2 fun c v => ⟨_, m.algebraMap_mem5 v, dehomog_algebraMap t h c⟩) (fun l => ⟨_, m.z_mem2 V _, dehomog_coord_eq t h l⟩) u
  obtain ⟨N, b, p, q⟩ := exists_homogeneous_rep (fun _ => m.coeff_torusCoaction_mem_A) ⟨_, m.z_mem2 V (ε.symm i)⟩ (m.hOneLeZ2 _) ⟨f, k⟩
  exact ⟨N, b, b.2, p, q _ (e.comp (Subring.subtype _)) (h.one2 (m.hOneLeZ2 _))⟩
theorem exists_homogeneous_preimage_integral (u : a ∈ W.normalization4 (W.Z V.toSubring i)) : ∃ j f, IsIntegral (m.A V ⊤) f ∧ T.extendedDegree j f ∧ e f = a := by
  obtain ⟨n, v⟩ := exists_pow_mul_isIntegral_of_away (S := (m.A V ⊤).map T.ι) ⟨_, m.z_mem2 V (ε.symm i), rfl⟩ (isIntegral_map_of_generators_integral (T.φ.comp ψ.toRingHom) (fun s k => integers_mem_valuationSubring (by
    obtain ⟨j, f, p, q, r⟩ := exists_homogeneous_preimage_Z t h k
    exact ⟨j, f, p, ((mul_comm _ _).trans ((h.iff q).2 r)).symm⟩)) u)
  have v' : IsIntegral (m.A V ⊤) (T.ι (m.z (ε.symm i)) ^ n * T.φ (ψ a)) :=
    v.map_of_comp_eq ((m.A V ⊤).equivMapOfInjective T.ι iota_injective).symm.toRingHom (.id _) (RingHom.ext fun b =>
      congrArg Subtype.val (((m.A V ⊤).equivMapOfInjective T.ι iota_injective).apply_symm_apply b))
  obtain ⟨f, r⟩ := IsIntegrallyClosed.isIntegral_iff.1 (v'.tower_top (A := T.R))
  obtain ⟨j, p, q, dp, dq, q0, w⟩ := rescaleUnit (ψ a)
  have d : T.extendedDegree n f := extendedDegree_of_mul q0 dq (by
    rw [show f * q = m.z (ε.symm i) ^ n * p from iota_injective (by rw [map_mul, map_mul, r, mul_assoc, w, map_pow])]
    exact degree_mul4 (homogeneous_pow4 (m.hOneLeZ2 _) n) dp)
  exact ⟨n, f, isIntegral_algebraMap_iff.1 (r.symm ▸ v'), d, (h.iff d).1 ((mul_comm _ _).trans r.symm)⟩
theorem exists_homogeneous_preimage_B (v : IsPositiveMultipleOfThree M) (L : GradingRep (D' := D) o 1 M A) (u : a ∈ W.B V.toSubring M i) : ∃ j, ∃ f ∈ m.B V A, T.extendedDegree j f ∧ e f = a := by
  obtain ⟨j, f, p, q, rfl⟩ := exists_homogeneous_preimage_integral t h u.2
  refine ⟨j, f, m.mem_integral_iff.2 ⟨fun g k => iota_injective (((h.iff (homogeneous_rho q)).2 ?_).symm.trans ((h.iff q).2 rfl)), p⟩, q, rfl⟩
  rw [← (mem_logT_iff_forall L).1 u.1 _ (inv_mem k), pi_ev_eq_rho t h (le_gamma t.is.1 v L (inv_mem k)), inv_inv]
omit t h
theorem heights_statement_holds : FormCharacterization := fun _ _ _ _ _ _ m _ _ _ _ _ _ t _ _ n _ =>
  let ⟨_, h⟩ := exists_normalized_hom t n
  ⟨⟨fun u => let ⟨j, f, p, q, r⟩ := exists_homogeneous_preimage_Z t h u; ⟨j, f, p, q, (h.iff q).2 r⟩, fun ⟨_, f, p, q, r⟩ => (h.iff q).1 r ▸ dehomog_mem_Z t h f p⟩,
    ⟨fun u => let ⟨j, f, p, q, r⟩ := exists_homogeneous_preimage_integral t h u; ⟨j, f, m.mem_integral_iff.2 ⟨mem_fixed_bot2 f, p⟩, q, (h.iff q).2 r⟩,
      fun ⟨_, _, p, q, r⟩ => (h.iff q).1 r ▸ dehomog_integral_mem t h (m.mem_integral_iff.1 p).2⟩, fun _ _ v L =>
    ⟨fun u => let ⟨j, f, p, q, r⟩ := exists_homogeneous_preimage_B t h v L u; ⟨j, f, p, q, (h.iff q).2 r⟩, fun ⟨_, f, p, q, r⟩ => (h.iff q).1 r ▸ dehomog_mem_B t h v L f p⟩⟩

end PureShimura2.extendLie.DegreeProjectionAndEtale
