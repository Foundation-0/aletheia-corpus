/- Reading edition
Relates coordinate sections of a projective model to theta coordinates, showing points
equal scaled sections, coordinate ratios match theta ratios, and homogeneous polynomials
are realized by finitely many sections.
-/

import P.PureShimura.M.ModelCompatibilityAndReductionHypotheses
import P.PureShimura.S.SubringChartsAndValueCompatibility
import P.PureShimura.V.ValuationEstimatesForHomogeneousFunctions

set_option autoImplicit false
noncomputable section
namespace PureShimura2.extendLie.ThetaModelValuation
open Matrix PureShimura2.normProduct CompatibleTransport PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.MatrixGroup.AuxiliaryBounds.termModel MvPolynomial PureShimura2.AsympMonotone.T
open MatrixGroup (AuxiliaryBounds TorsionExponents Is harm)
variable {D : Datum2} {C : D.ThetaFamilyData} {s : GradedPairingData} {K : TriBits} {T : AuxiliaryBounds} {o : TorsionExponents T D} {m : T.termModel} {ε : m.κ ≃ Fin (C.r 3)} {W : CompatibleTransport D C s K}
  {ψ : W.F ≃+* T.F} {i : Fin (C.r 3)} {j M w p : ℕ} {f : T.R} {a : W.F} {x : T.X} {y : Vec2 D.n ℝ} {B : Subgroup T.G} {v : Place2 p}

theorem pr_mem2 (o : TorsionExponents T D) (x : T.X) : o.pr x ∈ D.X := o.im.1.le ⟨x, rfl⟩
theorem pr_smul (c : ℂˣ) (x : T.X) : o.pr (c • x) = o.pr x := ((o.im.2 x _).2 ⟨c, rfl⟩).symm
theorem exists_scalar_eq_sec_pr (o : TorsionExponents T D) (x : T.X) : ∃ c : ℂˣ, x = c • o.sec (o.pr x) := (o.im.2 _ _).1 (o.sc _ (pr_mem2 o x)).1
theorem pointToModel_eq_pr (x : T.X) : isBoundedMeasurable2.point2 (D' := D) o 1 x = o.pr x := translate_one _
theorem coord_pow_hasDegree (k : m.κ) (j : ℕ) : T.extendedDegree j (m.z k ^ j) := by simpa using extended_degree_pow (m.hOneLeZ2 k) j
theorem ev_smul2 (c : ℂˣ) (x : T.X) (k : m.κ) : T.ev (c • x) (m.z k) = c * T.ev x (m.z k) := (m.hOneLeZ2 k c x).trans (by rw [pow_one])
theorem localChart_of_ratio_mem (h : inSomeLocalChart v C y) (n : C.θ 3 y i ≠ 0) (k : ∀ l, C.θ 3 y l / C.θ 3 y i ∈ v.V) : LocalAlgebraicChart v C i y := by
  obtain ⟨i', a, n', b, E, c, d⟩ := h
  refine ⟨a, n, k, E, c, fun l q => ?_⟩
  rw [← div_mul_div_cancel₀ n', map_mul, d l q, one_mul]
  exact (valuation_eq_one_iff6 _ (k i')).2 fun r => ((valuation_lt_one_iff5 _).1 r).elim (div_ne_zero n' n) fun z => z (by rw [inv_div]; exact b i)
section
variable (L : isBoundedMeasurable2.GradingRep (D' := D) o 1 M B) (M0 : 0 < M) (wt : HasLocalProductExpansion.LaurentPoly D M (C.θ M) w)
include L M0 wt
theorem exists_homogeneous_poly (fx : f ∈ T.fixedPoints B) (d : T.extendedDegree (w * j) f) : ∃ P : MvPolynomial _ ℂ, P.IsHomogeneous (T.k * j) ∧
    ∀ y ∈ D.X, T.ev (o.sec y) f = eval (C.θ M y) P := (wt.2 _ _).1 (by
  rw [mul_left_comm]
  exact (o.coordForm M _ _ M0).2 ⟨1, 1, fun _ => f, fun _ => ⟨d, fun a γ h e => fx a ((L a).2 ⟨γ, h, by simpa using e⟩)⟩, by simp⟩)
theorem exists_sections_realizing_homogeneous {P : MvPolynomial _ ℂ} (h : P.IsHomogeneous T.k) : ∃ (l : ℕ) (c : Fin l → ℂ) (g : Fin l → T.R),
    (∀ e, g e ∈ T.fixedPoints B) ∧ ∀ y ∈ D.X, ∀ u : ℂˣ, ∑ e, c e * T.ev (u • o.sec y) (g e) = u ^ w * eval (C.θ M y) P := by
  obtain ⟨l, c, g, a, b⟩ := (o.coordForm M w _ M0).1 (mul_comm w _ ▸ (wt.2 _ fun y => eval (C.θ M y) P).2 ⟨P, h, fun _ _ => rfl⟩)
  refine ⟨l, c, g, fun e r k => ?_, fun y k u => ?_⟩
  · obtain ⟨γ, q, z⟩ := (L r).1 k
    exact (a e).2 r γ q (by simpa using z)
  · rw [b y k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => (congrArg _ ((a e).1 u _)).trans (mul_left_comm _ _ _)
end
theorem exists_dehomogenized_preimage (ψ : W.F ≃+* T.F) {k : m.κ} (n : m.z k ≠ 0) (d : T.extendedDegree j f) : ∃ a, T.φ (ψ a) * T.ι (m.z k) ^ j = T.ι f := by
  obtain ⟨b, e⟩ := (T.mem_const_range_iff _).2 ⟨j, f, _, d, coord_pow_hasDegree k j, rfl⟩
  exact ⟨ψ.symm b, by rw [ψ.apply_symm_apply, e, map_pow, div_mul_cancel₀ _ (pow_ne_zero _ ((map_ne_zero_iff _ iota_injective).2 n))]⟩
theorem exists_unit_theta_product {l N : ℕ} {H : Transfer4.WeightedLieData s.N l} (A : W.FieldOfDefinition H N) (j : Fin W.n) : ∃ E ∈ C.𝒯 3,
    ∏ l ∈ insert (W.i j) E, W.f (W.i j) l ≠ 0 ∧ (∏ l ∈ insert (W.i j) E, W.f (W.i j) l)⁻¹ ∈ W.S j := by
  obtain ⟨E, hE, hESpec⟩ := A.exists_monomial_divisor j
  have bounds_pull : ∀ l ∈ insert (W.i j) E, W.f (W.i j) l ≠ 0 ∧ (W.f (W.i j) l)⁻¹ ∈ W.S j := fun l h => by
    obtain ⟨P, z⟩ := hESpec l (Finset.mem_insert.1 h)
    have z : W.h (W.i j) j 1 = W.f (W.i j) l * eval₂ W.κ (W.f (W.i j)) P := by rw [CompatibleTransport.h, z, eval₂_mul, eval₂_X]; rfl
    have n := mul_ne_zero_iff.1 (z.symm.trans_ne (A.gen j).2.1)
    have := mul_mem (A.S_le_iff.1 le_rfl).2.2 (eval_mem_of_coeffs_mem A.integer_mem_baseChart (A.ratio_mem_baseChart (j := j)) P)
    rw [z, mul_inv, inv_mul_cancel_right₀ n.2] at this
    exact ⟨n.1, this⟩
  exact ⟨E, hE, Finset.prod_ne_zero_iff.2 fun l h => (bounds_pull l h).1, by
    rw [← Finset.prod_inv_distrib]; exact prod_mem fun l h => (bounds_pull l h).2⟩
variable (t : Compat o m ε W ψ)
include t
theorem ratio_scalar_descends (x : T.X) : ∃ c ≠ 0, ∀ k, T.ev x (m.z k) = c * C.θ 3 (o.pr x) (ε k) := by
  obtain ⟨a, h⟩ := t.is.2.1.2
  obtain ⟨c, e⟩ := exists_scalar_eq_sec_pr o x
  have u : ∀ k, T.ev x (m.z k) = c * a * C.θ 3 (o.pr x) (ε k) := fun k => by rw [mul_assoc, ← h _ (pr_mem2 o x), ← ev_smul2, ← e]
  obtain ⟨q, k, b⟩ := ((m.periodPoints2 _).1 ⟨x, rfl⟩).1
  obtain ⟨l, r⟩ := Finsupp.support_nonempty_iff.2 fun z : q = 0 => m.mapSub.1.ne' (by rw [← m.mapSub.2 q k, z, map_zero])
  exact ⟨_, left_ne_zero_of_mul (u l ▸ b l r), u⟩
theorem ev_ne_zero_iff_theta (x : T.X) : T.ev x (m.z (ε.symm i)) ≠ 0 ↔ C.θ 3 (o.pr x) i ≠ 0 := by
  obtain ⟨c, n, h⟩ := ratio_scalar_descends t x
  simp [h, n]
theorem theta_scale (x : T.X) (k : m.κ) : T.ev x (m.z k) / T.ev x (m.z (ε.symm i)) = C.θ 3 (o.pr x) (ε k) / C.θ 3 (o.pr x) i := by
  obtain ⟨c, n, h⟩ := ratio_scalar_descends t x
  rw [h, h, mul_div_mul_left _ _ n, ε.apply_symm_apply]
theorem zeta_one_maps_to_coord (i : Fin (C.r 3)) : T.φ (ψ (W.ζ 1 i)) * T.ι T.ν = T.ι (m.z (ε.symm i)) := by simpa using t.algRoot 1 i
theorem zeta_ne_zero_iff_coord_ne_zero : W.ζ 1 i ≠ 0 ↔ m.z (ε.symm i) ≠ 0 := by
  rw [← map_ne_zero_iff _ (iota_injective (T := T)), ← zeta_one_maps_to_coord t]
  simp [T.hNeZeroUnit.1]
theorem zeta_ratio_mul (n : W.ζ 1 i ≠ 0) (g : T.G) (l : Fin (C.r 3)) :
    T.φ (ψ (W.ζ (o.mat g) l / W.ζ 1 i)) * T.ι (m.z (ε.symm i)) = T.ι (T.ρ g⁻¹ (m.z (ε.symm l))) := by
  rw [← t.algRoot, ← zeta_one_maps_to_coord t, ← mul_assoc, ← map_mul, ← map_mul, div_mul_cancel₀ _ n]
theorem consistentBlockSum_of_degree {k : m.κ} (d : T.extendedDegree j f) (e : T.φ (ψ a) * T.ι (m.z k) ^ j = T.ι f) (n : T.ev x (m.z k) ≠ 0) :
    W.consistentBlockSum (o.pr x) a (T.ev x f / T.ev x (m.z k) ^ j) :=
  have b : ∀ f, f ∈ T.fixedPoints ⊥ := fun f g h => by rw [Subgroup.mem_bot.1 h, map_one]; rfl
  (t.ev x a _).2 ⟨j, f, b _, _, b _, d, coord_pow_hasDegree k j, by simp [n], by rwa [map_pow], by rw [map_pow, div_mul_cancel₀ _ (pow_ne_zero _ n)]⟩
theorem hVertical (S : Subring T.R) (z : ∀ k, m.z k ∈ S) {E} (h : E ∈ C.𝒯 3) : m.z (ε.symm i) ∈ placeDividesInt S (∏ l ∈ insert i E, m.z (ε.symm l)) ∧
    ∃ c ∈ m.χ, m.generatorMonomial c ∈ placeDividesInt S (∏ l ∈ insert i E, m.z (ε.symm l)) := by
  obtain ⟨n, e, h1, h2, h3⟩ := t.is.1.hVertical
  have u : ∀ l ∈ insert i E, m.z (ε.symm l) ∈ placeDividesInt S (∏ l ∈ insert i E, m.z (ε.symm l)) := fun l q =>
    ⟨1, _, prod_mem fun _ _ => z _, (pow_one _).trans (Finset.mul_prod_erase _ _ q).symm⟩
  have u' : ∀ l ∈ insert i E, ∀ r, m.generatorMonomial (.single (e.symm fun _ => l) r) ∈ placeDividesInt S (∏ l ∈ insert i E, m.z (ε.symm l)) := fun l q r => by
    obtain ⟨N, b, c, d⟩ := mul_mem (u i (E.mem_insert_self i)) (pow_mem (u l q) (n + 1))
    rw [show m.generatorMonomial (.single _ r) = _ ^ r from Finsupp.prod_single_index (h := fun i j => m.z i ^ j) (pow_zero _)]
    refine (placeDividesInt S _).pow_mem ⟨N, (∏ r, m.z (ε.symm (e (ε.symm i) r))) * b, mul_mem (prod_mem fun _ _ => z _) c, ?_⟩ r
    rw [d, ← mul_assoc]
    refine congrArg (· * b) (eq_of_agree_on_eigenvectors fun x => ?_)
    obtain ⟨c, -, k⟩ := ratio_scalar_descends t x
    obtain ⟨c', k'⟩ := h1 x
    rw [map_mul, map_mul, k', k' (e.symm _), map_pow, map_prod]
    simp only [k, translate_one, Equiv.apply_symm_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  have ad : ∀ a b, m.generatorMonomial (a + b) = m.generatorMonomial a * m.generatorMonomial b := fun a b => Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ => pow_add _
  refine ⟨u i (E.mem_insert_self i), ∑ l ∈ E, .single (e.symm fun _ => l) 1 + .single (e.symm fun _ => i) (m.e - E.card),
    (h3 _).2 ⟨by simp [h2 E h, -Finsupp.single_tsub], E, h, fun l q => ⟨e.symm fun _ => l, ?_, 0, by simp⟩⟩, ad _ _ ▸ mul_mem (Finset.sum_induction _
      (m.generatorMonomial · ∈ placeDividesInt S _) (fun a b r r' => ad a b ▸ mul_mem r r') (one_mem _) fun l q => u' l (Finset.mem_insert_of_mem q) 1)
        (u' i (E.mem_insert_self i) _)⟩
  rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.finset_sum_apply, ← Finset.add_sum_erase _ _ q]
  simp
theorem exists_finite_section_generators (lv : IsPositiveMultipleOfThree M) (L : isBoundedMeasurable2.GradingRep (D' := D) o 1 M B) {g} (hg : Control v C M i g) : ∃ (ι : Type) (_ : Finite ι) (u : ι → T.R),
    (∀ a, u a ∈ T.fixedPoints B) ∧ IsLocallyRational2 u (m.z (ε.symm i)) fun x => g (o.pr x) := by
  obtain ⟨w, wt⟩ := (C.base M lv.1 lv.2).1.full
  choose r c u fx ev using fun a : Fin (C.r M) × Fin (C.r M) => exists_sections_realizing_homogeneous (P := X a.2 ^ (T.k - 1) * X a.1) L lv.1 wt (by
    simpa [Nat.sub_add_cancel T.kpos] using ((isHomogeneous_X ℂ a.2).pow (T.k - 1)).mul (isHomogeneous_X ℂ a.1))
  refine ⟨Σ a, Fin (r a), inferInstance, fun a => u a.1 a.2, fun a => fx a.1 a.2, fun x₀ k => ?_⟩
  obtain ⟨d, P, Q, a, a', b, b'⟩ := hg.2 _ (pr_mem2 o x₀) ((ev_ne_zero_iff_theta t _).1 k)
  obtain ⟨l₀, z⟩ := Function.ne_iff.1 ((C.base M lv.1 lv.2).1.model.ne _ (pr_mem2 o x₀))
  obtain ⟨Λ, h⟩ : ∃ Λ : _ → MvPolynomial (Σ a, Fin (r a)) ℂ, ∀ x, ∃ e : ℂˣ, ∀ l, aeval (fun a => T.ev x (u a.1 a.2)) (Λ l) =
      e ^ w * C.θ M (o.pr x) l₀ ^ (T.k - 1) * C.θ M (o.pr x) l := ⟨fun l => ∑ e, .C (c (l, l₀) e) * X ⟨(l, l₀), e⟩, fun x =>
    (exists_scalar_eq_sec_pr o x).imp fun e k l => by simpa [← k, mul_assoc] using ev (l, l₀) _ (pr_mem2 o x) e⟩
  choose e h using h
  refine ⟨aeval Λ P, aeval Λ Q, ?_, fun x k => ?_⟩ <;> simp only [comp_aeval_apply, h]
  · rw [aeval_eq_eval, eval_smul_homogeneous6 a']
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (e _).ne_zero) (pow_ne_zero _ z))) b
  · rw [aeval_eq_eval, eval_smul_homogeneous6 a, eval_smul_homogeneous6 a', ← b' _ (pr_mem2 o x) ((ev_ne_zero_iff_theta t _).1 k), mul_left_comm]
theorem hgIntegrable (monoElt : isBoundedMeasurable2.ModelProjectionProperties) (h : m.CoordinateFamily v.V x) : inSomeLocalChart v C (o.pr x) := by
  simpa only [pointToModel_eq_pr] using (((monoElt T D D o 1 C m ⟨1, absoluteHeight_self⟩ t.is.1).2.1 x).2.2.2 p v).1 ⟨1, by rwa [one_smul]⟩
variable (monoElt : isBoundedMeasurable2.ModelProjectionProperties) (heights_statement_holds : FormCharacterization) {l N : ℕ} {H : Transfer4.WeightedLieData s.N l} (A : W.FieldOfDefinition H N)
include monoElt heights_statement_holds A
theorem zeta_statement (v : Place2 p) : ProjectionConclusion (GoodPrimeData.zeta_statement (W := W) (N := N) (v := v)) := fun M i lv b hb => by
  by_cases n : W.ζ 1 i = 0
  · exact ⟨0, ⟨fun _ _ => zero_mem _, fun y h k => (((A.reg y h i).1 k).1 n).elim⟩, fun y h k => (((A.reg y h i).1 k).1 n).elim⟩
  obtain ⟨B, L, q, -⟩ := (monoElt T D D o 1 C m ⟨1, absoluteHeight_self⟩ t.is.1).2.2.2.2 M lv.1 lv.2
  obtain ⟨j, f, hf, d, e⟩ := ((heights_statement_holds D C s K T o m ε W ψ l H N t v.V i n b).2.2 M B lv L).1 hb
  have z : ∀ y ∈ D.X, C.θ 3 y i ≠ 0 → T.ev (o.sec y) (m.z (ε.symm i)) ≠ 0 := fun y h k => (ev_ne_zero_iff_theta t _).2 (by rwa [(o.sc y h).1])
  refine ⟨fun y => T.ev (o.sec y) f / T.ev (o.sec y) (m.z (ε.symm i)) ^ j, ⟨fun y c => ?_, fun y₀ h k => ?_⟩,
    fun y h k => by simpa only [(o.sc y h).1] using consistentBlockSum_of_degree t d e (z y h k)⟩
  · have := m.mem_of_isIntegral (T.ev ((Units.mk0 _ (z y c.1 c.2.1))⁻¹ • o.sec y) : T.R →+* ℂ) v.V (m.ev_mem_of_coords_mem fun k => by
      rw [ev_smul2, Units.val_inv_eq_inv_val, Units.val_mk0, ← div_eq_inv_mul, theta_scale t, (o.sc y c.1).1]; exact c.2.2.1 _) (m.mem_integral_iff.1 hf).2
    rwa [RingHom.coe_coe, show T.ev _ f = _ * T.ev _ f from d _ _, Units.val_inv_eq_inv_val, inv_pow, ← div_eq_inv_mul] at this
  obtain ⟨w, wt⟩ := (C.base M lv.1 lv.2).1.full
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one.2 wt.1
  have hZMem : m.z (ε.symm i) ∈ IsTrivialOn B := fun g a => m.z_mem_invariants _ g (q.le a)
  obtain ⟨P, a, b⟩ := exists_homogeneous_poly (j := j) L lv.1 wt (mul_mem (pow_mem hZMem (w * j)) (m.mem_integral_iff.1 hf).1) (add_one_mul w j ▸ degree_mul4 (coord_pow_hasDegree _ _) d)
  obtain ⟨Q, a', b'⟩ := exists_homogeneous_poly (j := j) L lv.1 wt (pow_mem hZMem _) (coord_pow_hasDegree _ _)
  refine ⟨_, P, Q, a, a', b' y₀ h ▸ by simp [z y₀ h k], fun y h k => ?_⟩
  have := z y h k
  rw [← b y h, ← b' y h, map_mul, map_pow, map_pow, add_one_mul, pow_add]
  field_simp
theorem witnessRelation (invariant_integrality_holds : FrobeniusNorm.invariantIntegralityAtPrimes) (hRelation3 : ModPFrobenius.TaggedIndex m v.V p) (up : Upper m v.V)
    (intervalProjection2 : ∀ (M : ℕ) B, M.Coprime p → isBoundedMeasurable2.GradingRep (D' := D) o 1 M B → m.logT B → m.EtaleIdentityChart v.V B) :
    ProjectionConclusion (GoodPrimeData.witnessRelation (W := W) (N := N) (v := v)) := fun M j g lv hLv hg => by
  have n := A.exists_ev_ne_zero j
  obtain ⟨B, L, q, -⟩ := (monoElt T D D o 1 C m ⟨1, absoluteHeight_self⟩ t.is.1).2.2.2.2 M lv.1 lv.2
  obtain ⟨ι, _, u, fx, lq⟩ := exists_finite_section_generators t lv L hg
  obtain ⟨E, hE, bounds_pull, hEFinal⟩ := exists_unit_theta_product A j
  obtain ⟨d₀, c, hc, d₁⟩ := hVertical (i := W.i j) t (m.A v.V ⊤) (m.z_mem2 _) hE
  have hProdBound : T.extendedDegree (insert (W.i j) E).card (∏ l ∈ insert (W.i j) E, m.z (ε.symm l)) := fun e x => by
    simp only [map_prod, ev_smul2, Finset.prod_mul_distrib, Finset.prod_const]
  obtain ⟨k, r, a, b, hb, e⟩ := change_support_weight_bound invariant_integrality_holds hRelation3 q.op q.le (intervalProjection2 M B hLv L q) fx lq (fun e x => by simp [pr_smul])
    (up _ ((zeta_ne_zero_iff_coord_ne_zero t).1 n)) (fun x h z => hg.1 _ (localChart_of_ratio_mem (hgIntegrable t monoElt h)
      ((ev_ne_zero_iff_theta t _).1 fun k => by simp [k] at z) fun l => by
        rw [← ε.apply_symm_apply l, ← theta_scale t, div_eq_mul_inv]; exact mul_mem (h.1 _) (inv_mem' _ z.not_lt))) hc hProdBound d₀ d₁
  choose b' e' using fun l => exists_dehomogenized_preimage ψ ((zeta_ne_zero_iff_coord_ne_zero t).1 n) (hb l).2
  refine ⟨r, a, fun l => ⟨b' l * _ ^ k, mul_mem (le_sup_right (a := W.S j) (((heights_statement_holds D C s K T o m ε W ψ _ H N t v.V _ n _).2.2 M B lv L).2
    ⟨_, _, (hb l).1, (hb l).2, e' l⟩)) (pow_mem (le_sup_left (a := W.S j) hEFinal) k)⟩, fun y η h => ?_⟩
  obtain ⟨x, rfl⟩ := o.im.1.ge h.mem_hom_iff_intertwines
  have le : W.S j ≤ W.L (o.pr x) := le_sup_left.trans h.le
  have z := (ev_ne_zero_iff_theta t x).2 (A.theta_zero_ne_zero h.mem_hom_iff_intertwines le)
  have u := consistentBlockSum_of_degree t (a := ∏ l ∈ insert (W.i j) E, W.f (W.i j) l) hProdBound (by
    rw [map_prod, map_prod, map_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun l _ => by simpa [CompatibleTransport.f] using zeta_ratio_mul t n 1 l) z
  have z' := u.discriminant_ne_zero_of_adjoint bounds_pull (le hEFinal)
  have hNe := (div_ne_zero_iff.1 z').1
  refine mul_left_cancel₀ (pow_ne_zero k hNe) ((e x).trans ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [(h _).model_hom_ext_of_projection ((consistentBlockSum_of_degree t (hb l).2 (e' l) z).mul ((A.inv2 u z').pow k)), inv_div, div_pow, pow_mul]
  field_simp

end PureShimura2.extendLie.ThetaModelValuation
