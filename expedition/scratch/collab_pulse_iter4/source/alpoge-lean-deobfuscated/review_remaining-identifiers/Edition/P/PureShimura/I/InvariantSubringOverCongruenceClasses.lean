/- Reading edition
Defines the ring of functions on a set of rational matrices invariant under paired
automorphisms, shows it contains constants, derivatives and generators, and assembles an
étale finite quotient data structure.
-/

import P.PureShimura.R.ReductionSchemeAxiomsAssembly
import P.PureShimura.S.SubringChartsAndValueCompatibility
import P.PureShimura.D.DerivationsEtaleRootProducts
import P.PureShimura.S.SquareZeroLieFrameLifting

set_option autoImplicit false
noncomputable section
namespace PureShimura2.extendLie.ExtendCore
open Matrix MvPolynomial NumberField PureShimura2.normProduct Subring CompatibleTransport DerivationTools
variable {D : Datum2} {C : D.ThetaFamilyData} {s : GradedPairingData} {K : TriBits} (W : CompatibleTransport D C s K) {p : ℕ} (v : Place2 p) (j : Fin W.n) (𝓗 : Set (SquareMatrix D.n ℚ))

def SingleStepContraction (Ψ : W.F ≃+* W.F) (β β' : SquareMatrix D.n ℚ) : Prop := ∃ σ y y' u u', IsProductDecomp v.V σ ∧ C.GaloisCompatibleData σ y y' u ∧ C.GaloisCompatibleData σ (translateWitt β y) (translateWitt β' y') u' ∧
  IsRationallyIntertwined u u' β β' ∧ W.GroupAction2 σ u Ψ
def contractionInvariantSubring : Subring (𝓗 → W.F) where
  carrier := {q | ∀ Ψ (β β' : 𝓗), SingleStepContraction W v Ψ β β' → Ψ (q β) = q β'}
  mul_mem' := fun u w Ψ β β' h => (map_mul Ψ _ _).trans (congrArg₂ _ (u Ψ β β' h) (w Ψ β β' h))
  one_mem' := fun Ψ _ _ _ => map_one Ψ
  add_mem' := fun u w Ψ β β' h => (map_add Ψ _ _).trans (congrArg₂ _ (u Ψ β β' h) (w Ψ β β' h))
  zero_mem' := fun Ψ _ _ _ => map_zero Ψ
  neg_mem' := fun u Ψ β β' h => (map_neg Ψ _).trans (congrArg _ (u Ψ β β' h))
def restrictedInvariantSubring : Subring (𝓗 → W.F) := contractionInvariantSubring W v 𝓗 ⊓ ⨅ β, (W.normalization4 (W.S j ⊔ constantLift W.F ⊤)).comap (Pi.evalRingHom _ β)
variable {W v j 𝓗} {σ : ℂ ≃+* ℂ} {x x' y y' : Vec2 D.n ℝ} {u w : ℕ → SquareMatrix D.n ℤ} {Ψ : W.F ≃+* W.F} {a a' : W.F} {M M' d e : ℕ}
  {α α' : SquareMatrix D.n ℚ} {β β' : 𝓗} {γ : IntGL D.n} {q : 𝓗 → W.F} {j' : Fin W.n} {z : ℂ}
theorem mem_invariantIntegral_iff : q ∈ restrictedInvariantSubring W v j 𝓗 ↔ q ∈ contractionInvariantSubring W v 𝓗 ∧ ∀ β, q β ∈ W.normalization4 (W.S j ⊔ constantLift W.F ⊤) := and_congr_right' mem_iInf
theorem mem_galoisFixedSubring_iff : z ∈ decompositionFixedSubring v ↔ ∀ σ, IsProductDecomp v.V σ → σ z = z := by simp [decompositionFixedSubring, mem_iInf]
variable (W v) in
def bounded_generated_field_properties : Subfield W.F := { constantLift W.F (decompositionFixedSubring v) with
  inv_mem' := fun _ ⟨c, m, e⟩ => ⟨c⁻¹, mem_galoisFixedSubring_iff.2 fun σ h => (map_inv₀ σ _).trans (congrArg _ (mem_galoisFixedSubring_iff.1 m σ h)), e ▸ map_inv₀ _ c⟩ }
theorem sameValue_descend_divisor (h : C.GaloisCompatibleData σ x x' w) (h' : C.GaloisCompatibleData σ y y' u) (c : sameValueAt M (w M) (u M)) (m : 0 < M) (l : M' ∣ M) : sameValueAt M' (w M') (u M') :=
  sameValueAt_trans (galoisLink_compatible_of_dvd h m l) (sameValueAt_trans (sameValueAt_of_dvd l c) (sameValueAt_symm (galoisLink_compatible_of_dvd h' m l)))
theorem isAlgebraic_of_mem_constants {O} (m : a ∈ constantLift W.F O) : IsAlgebraic ℤ a := let ⟨c, _, e⟩ := m; e ▸ (isAlgebraic_int2 c).algHom (algebraMap AlgNumbers W.F).toIntAlgHom
theorem mem_of_singleStep (t : Stab v C e 𝓗) (h : SingleStepContraction W v Ψ β α') : α' ∈ 𝓗 := let ⟨σ, _, _, _, _, a, b, c, d, _⟩ := h; (t _ β.2).2.2 σ _ _ _ _ _ _ a b c d
theorem derivation_coord {r : Vec2 D.n ℚ} (h : D.complexAdjoint y *ᵥ (Rat.cast ∘ r) = 0) : LinearGroup.IsKilledByAd D y r := Complex.ofReal_injective.comp_left (by
  have := matrixSubring2.P.comp_mulVec4 Complex.ofRealHom (ad D.L ℝ y) (countable_algebraicClosure_rat r)
  rw [matrixSubring2.P.ad_map_ringHom] at this
  exact this.trans (h.trans (funext fun _ => rfl)))

variable {l N : ℕ} {H : Transfer4.WeightedLieData s.N l} (A : W.FieldOfDefinition H N)
include A
theorem apply_eq_of_duplicationModel (t : W.GroupAction2 σ u Ψ) (m : C.GaloisCompatibleData σ y y' u) (k : IsPositiveMultipleOfThree M) (h : W.HasBoundedDuplicationModel σ M (u M) a a') : Ψ a = a' := by
  obtain ⟨b, rfl⟩ := Ψ.surjective a'
  obtain ⟨M', k', n⟩ := A.grading_rep b
  refine congrArg Ψ (A.ext' ∅ fun x z z' _ e e' => σ.injective ?_)
  have o := mul_pos k.1 k'.1
  obtain ⟨x', w, g, c⟩ := exists_galoisLink_congruent m o (k.2.mul_right _) e.1
  exact (h _ _ _ _ g (sameValue_descend_divisor g m c o (dvd_mul_right _ _)) e).model_hom_ext_of_projection ((t.lv M' k' b).2 n _ _ _ _ g (sameValue_descend_divisor g m c o (dvd_mul_left _ _)) e')
theorem apply_eq_of_contraction (sigma_equivariant : transferAcrossDomain) (k : IsBoundedIsogeny D D d α) (k' : IsBoundedIsogeny D D d α') (m : SingleStepContraction W v Ψ α α') (h : ∀ σ x x' w w' z, IsProductDecomp v.V σ → C.GaloisCompatibleData σ x x' w →
    C.GaloisCompatibleData σ (translateWitt α x) (translateWitt α' x') w' → IsRationallyIntertwined w w' α α' → W.consistentBlockSum x a z → W.consistentBlockSum x' a' (σ z)) : Ψ a = a' := by
  obtain ⟨σ, y, y', u, u', c, m, m', g, t⟩ := m
  have o : 0 < 3 * d ^ 2 := by have := k.1; positivity
  refine apply_eq_of_duplicationModel A t m ⟨o, dvd_mul_right _ _⟩ fun x x' w z n b => ?_
  obtain ⟨E, e⟩ := (absoluteHeight_iff.1 k).2.2.2.2.1
  obtain ⟨E', e'⟩ := (absoluteHeight_iff.1 k').2.2.2.2.1
  obtain ⟨w', n', g', -⟩ := (sigma_equivariant D C σ d α x x' w k n).2.2 α' E E' (u' _) 3 k' e e' exists_denom (sameValueAt_trans (sameValueAt_symm (galoisLink_compatible_of_dvd m' o (dvd_mul_right _ _)))
    (C.wf _ _ _ _ m').2.2.1) (sameValueAt_trans (((sigma_equivariant D C σ d α y y' u k m).2.1 _ _ _ _ m' g).2.2.2 E E' e e' _ o) (sameValueAt_mul sameValueAt_refl (sameValueAt_symm b)))
  exact h σ x x' w w' z c n n' g'
theorem automorphism_fixes_base_ring (f : Invariant2 K σ) (t : W.GroupAction2 σ u Ψ) : ∀ a ∈ W.S j, Ψ a = a := by
  have k : ∀ a, W.κ a ∈ Ψ.toRingHom.eqLocus (.id _) := fun a => let ⟨c, e, _, u⟩ := A.ackermannBound2 a
    u ▸ t.cs c c (e ▸ (f _ (a : K).2).symm)
  exact (A.S_le_iff (S := Ψ.toRingHom.eqLocus (.id _))).2 ⟨⟨k, t.fx _⟩, by simp, (map_inv₀ Ψ _).trans (congrArg _ (eval_mem_of_coeffs_mem k (t.fx _) _))⟩
theorem exists_identity_step_congruence (k : IsBoundedIsogeny D D d α) (m : γ ∈ D.level2 3) : ∃ Ψ, SingleStepContraction W v Ψ α (queryKey γ.1 * α) ∧ ∀ a, Ψ a = a := by
  obtain ⟨y, n, -⟩ := A.den ∅
  have g := galoisLink_refl_of_congruence (C := C) (one_mem _) n
  obtain ⟨Ψ, t⟩ := A.act _ _ _ _ (fun _ _ => rfl) g
  obtain ⟨E, e⟩ := (absoluteHeight_iff.1 k).2.2.2.2.1
  refine ⟨Ψ, ⟨_, _, _, _, fun _ => γ.1, fun _ _ => Iff.rfl, g, ?_, ⟨d, E, γ.1 * E, k.1, e, (cast_mul3 _ _).trans (by rw [e, mul_smul_comm]),
    fun _ _ => by simpa using sameValueAt_refl⟩, t⟩, fun a => ?_⟩
  · rw [arithmeticAction_one_apply, translate_mul, mulVec_castInt_eq]; exact galoisLink_refl_of_congruence m (translate_mem_domain k n)
  obtain ⟨M, o, i⟩ := A.grading_rep a
  refine apply_eq_of_duplicationModel A t g o fun x x' w z n b h => ?_
  obtain ⟨δ, f, rfl, c⟩ := (C.one x h.1 _ _).1 n
  exact A.hasValue_translate_of_invariant (mem_congruenceSubgroup_iff2.2 ⟨(mem_congruenceSubgroup_iff2.1 f).1, sameValueAt_trans (sameValueAt_symm (c M o.1)) b⟩) i h
theorem exists_base_le_point_ring (m : x ∈ D.X) : ∃ j, W.S j ≤ W.L x := by
  obtain ⟨i, n⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne x m)
  obtain ⟨T, t, n'⟩ := (C.base 3 three_pos dvd_rfl).1.model.ratIndicator x m
  have i0 := ((A.reg x m i).1 n).1
  obtain ⟨a, k, b, e⟩ := A.cast_val_of_dvd T t i i0
  have hNCastNe : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 A.fin.2.2.1.ne'
  have f : ∀ P, eval₂ W.κ (W.f i) P ∈ W.L x := eval_mem_of_coeffs_mem (fun a => (A.consistentBlockSum_kappa m a).mem_hom_iff_intertwines) fun l => (A.hasValue_ratio_theta m n l).mem_hom_iff_intertwines
  by_contra! h
  have z : ∀ j, W.ev x ⟨_, f (W.U j)⟩ = 0 := fun j => by_contra fun o => h j (A.pullSubring_one.ge.trans (A.pullSubring_le_of_inverses absoluteHeight_self i0
    (fun a => (A.consistentBlockSum_kappa m a).mem_hom_iff_intertwines) (A.inv2 (hasValue_natCast m N) hNCastNe).mem_hom_iff_intertwines (fun l => (A.hasValue_ratio_theta m n l).mem_hom_iff_intertwines) (A.inv2 (consistentBlockSum_ev m _) o).mem_hom_iff_intertwines))
  have g : W.consistentBlockSum x (∏ l ∈ T, W.f i l) (∏ l ∈ T, C.θ 3 x l / C.θ 3 x i) :=
    Finset.prod_hom_rel (r := W.consistentBlockSum x) (consistentBlockSum_one m) fun l _ _ h => (A.hasValue_ratio_theta m n l).mul h
  have := (e ▸ ((hasValue_natCast m N).pow a).mul (g.pow k)).model_hom_ext_of_projection (consistentBlockSum_sum m _ fun j _ => eval₂_mul W.κ _ ▸ (consistentBlockSum_ev m ⟨_, f (b j)⟩).mul (consistentBlockSum_ev m ⟨_, f (W.U j)⟩))
  simp only [z, mul_zero, Finset.sum_const_zero, Finset.prod_div_distrib, Finset.prod_const] at this
  exact mul_ne_zero (pow_ne_zero _ hNCastNe) (pow_ne_zero _ (div_ne_zero n' (pow_ne_zero _ n))) this
theorem exists_nonzero_blockSum (k : IsBoundedIsogeny D D d α) (m : y ∈ D.X) (l : W.S j ≤ W.L y) (l' : W.S j' ≤ W.L (translateWitt α y)) : ∃ z ≠ 0, W.consistentBlockSum y (W.h (W.i j) j' α) z := by
  obtain ⟨e, u⟩ := A.generator_action_eq k (W.i j) j'
  obtain ⟨a, b⟩ := (A.val d α k (W.i j) (W.i j')).2 y m
  have n := A.theta_zero_ne_zero m l
  have g := consistentBlockSum_ev (translate_mem_domain k m) ⟨_, l' (A.generator_mem_baseChart j')⟩
  exact ⟨_, mul_ne_zero (pow_ne_zero _ (div_ne_zero (A.theta_zero_ne_zero g.1 l') (mul_ne_zero (pow_ne_zero _ a) n)))
    (g.discriminant_ne_zero_of_adjoint (A.gen j').2.1 (l' (A.S_le_iff.1 le_rfl).2.2)), u ▸ ((b n).1.pow e).mul ((A.pull d α k y m _ _).2 g)⟩
theorem derivation_mem (b) (m : a ∈ W.S j) : W.d j b a ∈ W.S j := (A.intervalProjection2 j).2.2.2.1 b ⟨a, m⟩ ▸ ((W.P j).d b ⟨a, m⟩).2

variable (t : Stab v C e 𝓗)
include t
theorem congruence_mul_mem (β : 𝓗) (m : γ ∈ D.level2 3) : queryKey γ.1 * β.1 ∈ 𝓗 := let ⟨_, h, _⟩ := exists_identity_step_congruence (v := v) A (t _ β.2).1 m; mem_of_singleStep t h
theorem invariant_eq_of_congruent (h : q ∈ contractionInvariantSubring W v 𝓗) (m : γ ∈ D.level2 3) (e : β'.1 = queryKey γ.1 * β.1) : q β' = q β :=
  let ⟨Ψ, k, i⟩ := exists_identity_step_congruence (v := v) A (t _ β.2).1 m; (h Ψ β β' (e ▸ k)).symm.trans (i _)
variable (W v 𝓗) in
abbrev approxClosure : Set (contractionInvariantSubring W v 𝓗 →+* W.F) := Set.range fun β => (Pi.evalRingHom _ β).comp (contractionInvariantSubring W v 𝓗).subtype
theorem finite_approxClosure (hKindsBound : heckeOperatorAxioms) : (approxClosure W v 𝓗).Finite := by
  obtain ⟨E, h⟩ := (hKindsBound D).2.2.1 (p ^ e) 3 exists_denom
  refine ((E.finite_toSet.preimage (f := fun β : 𝓗 => β.1) Subtype.val_injective.injOn).image fun β =>
    (Pi.evalRingHom _ β).comp (contractionInvariantSubring W v 𝓗).subtype).subset (Set.range_subset_iff.2 fun β => ?_)
  obtain ⟨α, m, γ, k, u⟩ := h β (t _ β.2).1
  have : queryKey γ⁻¹.1 * β.1 = α := by rw [u, ← mul_assoc, ← cast_mul_val, inv_mul_cancel, Units.val_one, cast_one2, one_mul]
  exact ⟨⟨α, this ▸ congruence_mul_mem A t β (inv_mem k)⟩, m, RingHom.ext fun q => (invariant_eq_of_congruent A t q.2 k u).symm⟩
theorem zeta_ratio_mem2 (l) : (fun β => W.ζ β.1 l / W.ζ 1 (W.i j)) ∈ restrictedInvariantSubring W v j 𝓗 := mem_invariantIntegral_iff.2 ⟨fun _ β β' ⟨_, _, _, _, _, _, _, m, k, h⟩ =>
  h.hk _ _ _ _ _ _ (t _ β.2).1 (t _ β'.2).1 m k _ _, fun β => intClosure_mono A.chartSubring_le_sup (A.val _ _ (t _ β.2).1 _ _).1⟩
omit t
variable (V : W.GoodPrimeData N v)
include V
theorem fixes_field_of_valuation_fixed2 (h : IsProductDecomp v.V σ) : Invariant2 K σ := by
  have := A.fin.1
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 V.pr.1.ne_zero
  have al : ∀ a ∈ K, IsAlgebraic ℚ a := fun a m => (IsAlgebraic.of_finite ℚ (⟨a, m⟩ : K)).algHom K.val
  have k : ∀ a ∈ K, a ∈ v.V → σ a = a := fun a m m' => sub_eq_zero.1 (congrArg Subtype.val (eq_zero_of_dvd_all_pow (a := ⟨_, sub_mem ((h a (al a m)).2 m') m'⟩)
    V.pr.2.2.1.toIsHausdorff fun k => by
      obtain ⟨z, u⟩ := exists_int_pow_approx V.pr.1.ne_zero V.pr.2.2.2 m m' k
      exact ⟨⟨_, sub_mem ((h _ (al _ (div_mem (sub_mem m (intCast_mem K z)) (pow_mem (natCast_mem K p) k)))).2 u) u⟩,
        Subtype.ext (by simp; field_simp; ring)⟩))
  exact fun a m => (v.V.mem_or_inv_mem a).elim (k a m) fun u => inv_injective ((map_inv₀ σ a).symm.trans (k _ (inv_mem m) u))
theorem const_mem_invariantIntegral (m : a ∈ W.S j ⊔ constantLift W.F (decompositionFixedSubring v)) : (fun _ => a) ∈ restrictedInvariantSubring W v j 𝓗 := mem_invariantIntegral_iff.2 ⟨fun Ψ _ _ ⟨σ, _, _, _, _, c, _, _, _, h⟩ =>
  sup_le (c := Ψ.toRingHom.eqLocus (.id _)) (automorphism_fixes_base_ring A (fixes_field_of_valuation_fixed2 A V c) h) (lift_le2 fun z k => h.cs z z (mem_galoisFixedSubring_iff.1 k σ c).symm) m,
  fun _ => le_intClosure (sup_le_sup_left (constantLift_mono le_top) _ m)⟩
theorem derivation_mem_invariantIntegral (reg : GramDeterminantAndGenerationBounds) (b) (m : q ∈ restrictedInvariantSubring W v j 𝓗) : (fun β => W.d j b (q β)) ∈ restrictedInvariantSubring W v j 𝓗 := by
  refine mem_invariantIntegral_iff.2 ⟨fun Ψ β β' h => ?_, fun β => (reg _ _ _ _ W _ H N A j j).1 b _ ((mem_invariantIntegral_iff.1 m).2 β)⟩
  have k : IsDerivationAlong2 Ψ.toRingHom fun a => Ψ (W.d j b a) - W.d j b (Ψ a) := ⟨fun _ _ => by simp; ring, fun _ _ => by simp; ring⟩
  obtain ⟨σ, _, _, _, _, c, _, _, _, g⟩ := id h
  have f := automorphism_fixes_base_ring (j := j) A (fixes_field_of_valuation_fixed2 A V c) g
  have l : W.S j ⊔ constantLift W.F ⊤ ≤ tensor2 k := sup_le (fun a u => sub_eq_zero.2 (by rw [f a u, f _ (derivation_mem A b u)])) fun a u => isDerivation_vanishes_algebraic k (isAlgebraic_of_mem_constants u)
  exact (sub_eq_zero.1 (k.curve_valuation_ratio_cases (A := ↥(W.S j ⊔ constantLift W.F ⊤)) Ψ.injective (fun a => l a.2) (IsIntegral.isAlgebraic ((mem_invariantIntegral_iff.1 m).2 β)))).trans
    (congrArg _ (m.1 Ψ β β' h))
theorem dual_apply_sum_mul_eval (reg : GramDeterminantAndGenerationBounds) (m : a ∈ W.normalization4 (W.S j ⊔ constantLift W.F ⊤)) (h : ∀ σ y y' u Ψ, IsProductDecomp v.V σ → C.GaloisCompatibleData σ y y' u → W.GroupAction2 σ u Ψ → Ψ a = a) :
    a ∈ W.S j ⊔ constantLift W.F (decompositionFixedSubring v) := by
  have hMemSub : a ∈ W.logT 3 := mem_invariantSubring_iff.2 fun γ k => (A.ext fun y z e => (A.hasValue_action_iff k e.1).2 (by
    have g := galoisLink_refl_of_congruence (C := C) k e.1
    obtain ⟨Ψ, t⟩ := A.act _ _ _ _ (fun _ _ => rfl) g
    obtain ⟨M, o, i⟩ := A.grading_rep a
    exact h _ _ _ _ Ψ (fun _ _ => Iff.rfl) g t ▸ (t.lv M o a).2 i _ _ _ _ g sameValueAt_refl e)).symm
  obtain ⟨r, r'⟩ := (reg _ _ _ _ W _ H N A j j).2.2 1 1 absoluteHeight_self
  obtain ⟨n, k⟩ := (r' ⊤ r).2.2.2.2 a ⟨hMemSub, intClosure_mono (sup_le_sup_right le_sup_left _) m⟩
  refine left_common_of_level_four_rigidity (G := IsProductDecomp v.V) (fun _ _ => Iff.rfl) (fun σ τ b c x g => (c _ (g.algHom σ.toRingHom.toRatAlgHom)).trans (b x g))
    (fun _ => mem_galoisFixedSubring_iff.2) (awaySubring_le (le_sup_left (a := W.S j) (A.generator_mem_baseChart j)) (A.gen j).2.1 le_rfl (le_sup_left (a := W.S j) (A.S_le_iff.1 le_rfl).2.2)
      ⟨_, sup_le le_sup_left ((A.norm2 _).trans A.chartSubring_le_sup) k⟩) fun σ c => ?_
  obtain ⟨y, o, -⟩ := A.den ∅
  have f := fixes_field_of_valuation_fixed2 A V c
  obtain ⟨y', u, g, -⟩ := (C.ex 3 σ three_pos dvd_rfl (f _ A.fin.2.1)).1 y o
  obtain ⟨Ψ, t⟩ := A.act _ _ _ _ f g
  exact ⟨Ψ.toRingHom, automorphism_fixes_base_ring A f t, fun z => t.cs z _ rfl, h _ _ _ _ _ c g t⟩
include t
theorem generator_mem_invariantIntegral (j') : (fun β => W.h (W.i j) j' β.1) ∈ restrictedInvariantSubring W v j 𝓗 := by
  convert eval₂_mem (f := (Pi.constRingHom 𝓗 W.F).comp W.κ) (p := W.U j') (fun _ _ => const_mem_invariantIntegral A V (le_sup_left (a := W.S j) (A.integer_mem_baseChart _)))
    (zeta_ratio_mem2 A t) using 1
  exact _root_.funext fun β => (eval₂_comp_left (Pi.evalRingHom (fun _ => W.F) β) ((Pi.constRingHom 𝓗 W.F).comp W.κ)
    (fun l β => W.ζ β.1 l / W.ζ 1 (W.i j)) (W.U j')).symm
variable (hKindsBound : heckeOperatorAxioms) (sigma_equivariant : transferAcrossDomain) (reg : GramDeterminantAndGenerationBounds) (commute_conj_iff : galoisConjugationCompatibility)
include hKindsBound sigma_equivariant reg commute_conj_iff
theorem transition_mem_localized (j') : (∀ a b, (fun β => W.c j j' β.1 a b) ∈ saturationSubring (generator_mem_invariantIntegral (j := j) A t V j') ∧ (fun β => (W.c j j' β.1)⁻¹ a b) ∈
    saturationSubring (generator_mem_invariantIntegral (j := j) A t V j')) ∧ ∀ a ∈ W.S j', (fun β => W.π β.1 a) ∈ saturationSubring (generator_mem_invariantIntegral (j := j) A t V j') := by
  have r := fun β : 𝓗 => let ⟨r, r'⟩ := (reg _ _ _ _ W _ H N A j j').2.2 _ _ (t _ β.2).1; r' ⊤ r
  have h := mem_invariantIntegral_iff.1 (generator_mem_invariantIntegral (j := j) A t V j')
  have k : ∀ q ∈ contractionInvariantSubring W v 𝓗, (∀ β, q β ∈ W.logT (3 * (p ^ e) ^ 2) ⊓ W.normalization4 (W.S j ⊔ W.pS β.1 (W.S j') ⊔ constantLift W.F ⊤)) →
      q ∈ saturationSubring (generator_mem_invariantIntegral (j := j) A t V j') := fun q m i => by
    have := (finite_approxClosure A t hKindsBound).to_subtype
    obtain ⟨n, o⟩ := exists_common_power_clearing (L := W.normalization4 (W.S j ⊔ constantLift W.F ⊤)) (h := fun b : approxClosure W v 𝓗 => b.1 ⟨_, h.1⟩) (a := fun b => b.1 ⟨q, m⟩)
      (by rintro ⟨_, β, rfl⟩; exact h.2 β) (by
        rintro ⟨_, β, rfl⟩
        obtain ⟨n, o⟩ := (r β).2.2.2.2 _ (i β)
        exact ⟨_, sup_le (le_sup_left.trans le_intClosure) (inf_le_right.trans (intClosure_mono A.chartSubring_le_sup)) o⟩)
    exact ⟨n, mem_invariantIntegral_iff.2 ⟨mul_mem (pow_mem h.1 n) m, fun β => o ⟨_, β, rfl⟩⟩⟩
  have c : ∀ a b, (fun β => W.c j j' β.1 a b) ∈ contractionInvariantSubring W v 𝓗 := fun a b Ψ β β' m => apply_eq_of_contraction A sigma_equivariant (t _ β.2).1 (t _ β'.2).1 m
    fun σ x x' w w' z c n n' g => (commute_conj_iff _ _ _ _ W _ H N A j j' σ _ _ _ x x' w w' (fixes_field_of_valuation_fixed2 A V c) (t _ β.2).1 n n' g).2.1 a b z
  refine ⟨fun a b => ⟨k _ (c a b) fun β => ((r β).1 a b).2, k _ (fun Ψ β β' m => ?_) fun β => ((r β).1 a b).1⟩,
    fun a m => k _ (fun Ψ β β' o => apply_eq_of_contraction A sigma_equivariant (t _ β.2).1 (t _ β'.2).1 o fun σ x x' w w' z c n n' g f => ?_) fun β => (r β).2.2.2.1 ⟨a, m, rfl⟩⟩
  · exact congrFun₂ ((map_inv_of_isUnit Ψ.toRingHom (A.hk j j' _ _ (t _ β.2).1).1.lie.1).trans (congrArg _ (Matrix.ext fun a b => c a b Ψ β β' m))) a b
  obtain ⟨Φ, o⟩ := A.act _ _ _ _ (fixes_field_of_valuation_fixed2 A V c) n'
  exact (A.pull _ _ (t _ β'.2).1 _ (C.wf _ _ _ _ n).2.1 _ _).2 (automorphism_fixes_base_ring A (fixes_field_of_valuation_fixed2 A V c) o a m ▸
    (o.lv 3 exists_denom a).2 (A.baseChart_le_invariantSubring dvd_rfl m) _ _ _ _ n' sameValueAt_refl ((A.pull _ _ (t _ β.2).1 _ f.1 _ _).1 f))
theorem sameValue_of_restricted_mem (m : y ∈ D.X) (l : W.S j ≤ W.L y) (h : ∀ q ∈ restrictedInvariantSubring W v j 𝓗, ∀ z, W.consistentBlockSum y (q β) z → W.consistentBlockSum y (q β') z)
    (e : translateWitt (D' := D) β.1 y = translateWitt β'.1 y) : β'.1 = β.1 := by
  have k := (t _ β.2).1
  have k' := (t _ β'.2).1
  obtain ⟨j', l'⟩ := exists_base_le_point_ring A (translate_mem_domain k m)
  obtain ⟨c, c1, c2⟩ := (A.hk j j' _ _ k).2 y m l l'
  obtain ⟨c', hcMem, hcSpec⟩ := (A.hk j j' _ _ k').2 y m l (e ▸ l')
  obtain ⟨w, hwMem, hwSpec⟩ := exists_nonzero_blockSum A k m l l'
  have u := (transition_mem_localized (j := j) A t V hKindsBound sigma_equivariant reg commute_conj_iff j').1
  obtain rfl : c = c' := Matrix.ext fun a b => let ⟨n, o⟩ := (u a b).1; mul_left_cancel₀ (pow_ne_zero n hwMem)
    ((h _ o _ ((hwSpec.pow n).mul (c1 a b))).model_hom_ext_of_projection (((h _ (generator_mem_invariantIntegral A t V j') _ hwSpec).pow n).mul (hcMem a b)))
  have i : ∀ a b, (W.c j j' β.1)⁻¹ a b ∈ W.L y := fun a b => let ⟨n, o⟩ := (u a b).2
    awaySubring_le hwSpec.mem_hom_iff_intertwines (A.generator_action_ne_zero k (A.exists_ev_ne_zero j)) le_rfl (A.inv2 hwSpec hwMem).mem_hom_iff_intertwines ⟨n, A.intClosure_le_domain_of_baseChart m l ((mem_invariantIntegral_iff.1 o).2 β)⟩
  have i' : (of fun a b => W.ev y ⟨_, i a b⟩) * c = 1 := Matrix.ext fun a b => mul_apply.trans <| consistentBlockSum.model_hom_ext_of_projection
    (consistentBlockSum_sum m Finset.univ fun r _ => (consistentBlockSum_ev m ⟨_, i a r⟩).mul (c1 r b)) (by
    rw [← mul_apply, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (A.hk j j' _ _ k).1.lie.1), one_apply, one_apply]
    split_ifs; exacts [consistentBlockSum_one m, consistentBlockSum_zero m])
  have E : W.E j y * ratMatrixToComplex (β.1⁻¹ * β'.1) = W.E j y := by
    rw [← Matrix.one_mul (W.E j y), ← i', Matrix.mul_assoc _ c, Matrix.mul_assoc, ← c2, Matrix.mul_assoc, ← complexCast_mul, ← mul_assoc, rationalAut_mul_inv k,
      one_mul, c2, e, hcSpec]
  obtain ⟨⟨g, o⟩, f, -⟩ := A.fr j y _ (exists_point4 m l)
  have := (hKindsBound D).2.2.2 _ _ (rationalAut_mul (rationalAut_inv k) k') (fun r x n => derivation_coord (((f g o).1.2.2.1 _).1 ?_ x n)) fun r n => ?_
  · rw [← one_mul β'.1, ← rationalAut_mul_inv k, mul_assoc, this, mul_one]
  · rw [show Rat.cast ∘ (_ *ᵥ r) = _ from matrixSubring2.P.comp_mulVec4 (Rat.castHom ℂ) _ r, mulVec_mulVec, Matrix.map_sub _ (map_sub _), Matrix.mul_assoc, Matrix.mul_sub]
    exact (congrArg (fun x => (g * (x - _)) *ᵥ _) E).trans (by simp)
  have c : ∀ r : ℚ, W.consistentBlockSum y r r := fun r => by simpa using A.eval_apply2 m r
  rw [← mulVec_mulVec, show β'.1 *ᵥ r = β.1 *ᵥ r from funext fun i => Rat.cast_injective ((c _).model_hom_ext_of_projection (h (fun β => ((β.1 *ᵥ r) i : ℚ))
    (mem_invariantIntegral_iff.2 ⟨fun Ψ β β' ⟨_, _, _, _, _, _, a, b, c, _⟩ => (map_ratCast Ψ _).trans
      (congrArg (fun x : Vec2 D.n ℚ => (x i : W.F)) (((sigma_equivariant D C _ _ _ _ _ _ (t _ β.2).1 a).2.1 _ _ _ _ b c).2.1 r n).symm), fun β => le_intClosure (le_sup_right (a := W.S j)
        ⟨_, trivial, map_ratCast _ _⟩)⟩) _ (c _))), mulVec_mulVec, rationalAut_inv_mul k, one_mulVec]
theorem sector_and_auxiliary_inputs (m : y ∈ D.X) (l : W.S j ≤ W.L y) (h : ∀ q ∈ restrictedInvariantSubring W v j 𝓗, ∀ z, W.consistentBlockSum y (q β) z → W.consistentBlockSum y (q β') z) :
    ∃ γ ∈ D.level2 3, β'.1 = queryKey γ.1 * β.1 := by
  have n := A.theta_zero_ne_zero m l
  have k := fun (β : 𝓗) l => (A.val _ _ (t _ β.2).1 (W.i j) l).2 y m
  have a := (k β (W.i j)).1
  have b := (k β' (W.i j)).1
  obtain ⟨γ, g, e⟩ := ((C.base 3 three_pos dvd_rfl).1.sep _ (translate_mem_domain (t _ β.2).1 m) _ (translate_mem_domain (t _ β'.2).1 m)).1
    ⟨_, div_ne_zero (pow_ne_zero W.k b) (pow_ne_zero W.k a), funext fun i => by
      have := (h _ (zeta_ratio_mem2 A t i) _ ((k β i).2 n).1).model_hom_ext_of_projection ((k β' i).2 n).1
      rw [Pi.smul_apply, smul_eq_mul]; field_simp at this ⊢; linear_combination -this⟩
  exact ⟨γ, g, sameValue_of_restricted_mem (β := ⟨_, congruence_mul_mem A t β g⟩) A t V hKindsBound sigma_equivariant reg commute_conj_iff m l (fun q o z =>
    (invariant_eq_of_congruent (β' := ⟨_, congruence_mul_mem A t β g⟩) A t o.1 g rfl).symm ▸ h q o z)
    (by rw [e, ← mulVec_castInt_eq, ← translate_mul])⟩
omit A t V hKindsBound sigma_equivariant reg commute_conj_iff in
structure IsChartData (Q : Subring (𝓗 → W.F)) (μ : ↥(W.S j ⊔ constantLift W.F (decompositionFixedSubring v)) →+* Q) (G : Fin (C.r 3) → Q) : Prop where
  mu : ∀ a β, (μ a).1 β = a
  intervalProjection2 : μ.Etale ∧ μ.Finite
  g : ∀ l β, (G l).1 β = W.ζ β l / W.ζ 1 (W.i j)
  sp : Ideal.span (Set.range G) = ⊤
  d : ∀ b, ∀ q ∈ Q, (fun β => W.d j b (q β)) ∈ Q
  h : ∀ j', ∃ m : (fun β => W.h (W.i j) j' β.1) ∈ Q, (∀ a b, (fun β => W.c j j' β.1 a b) ∈ saturationSubring m ∧ (fun β => (W.c j j' β.1)⁻¹ a b) ∈ saturationSubring m) ∧
    ∀ a ∈ W.S j', (fun β => W.π β.1 a) ∈ saturationSubring m
  pr : ∀ I : Ideal Q, I.IsPrime → ∃ β, ∀ q : Q, q.1 β = 0 → q ∈ I
  pt : ∀ y ∈ D.X, W.S j ≤ W.L y → (∀ (q : Q) β, q.1 β ∈ W.L y) ∧ ∀ z : Q →+* ℂ, W.CoordinateFamily y (z.comp μ) →
    ∃ β : 𝓗, ∀ β' : 𝓗, (∀ q : Q, W.consistentBlockSum y (q.1 β') (z q)) ↔ ∃ γ ∈ D.level2 3, β'.1 = queryKey γ.1 * β
theorem exists_chartData (pushout_with_derivations_exists : PushoutProperties) (etale_finite_of_bounded_derivations : FiniteEtaleFromDerivations) (pt : MixedArithmeticStatement) : ∃ Q μ G, IsChartData (W := W) (v := v) (j := j) (𝓗 := 𝓗) Q μ G := by
  have := (finite_approxClosure A t hKindsBound).fintype
  let μ : ↥(W.S j ⊔ constantLift W.F (decompositionFixedSubring v)) →+* restrictedInvariantSubring W v j 𝓗 := ((Pi.constRingHom 𝓗 W.F).comp (Subring.subtype _)).codRestrict _ fun a => const_mem_invariantIntegral A V a.2
  let pr : approxClosure W v 𝓗 → restrictedInvariantSubring W v j 𝓗 →+* W.F := fun b => b.1.comp (inclusion inf_le_left)
  have e : ∀ b, (pr b).comp μ = Subring.subtype _ := by rintro ⟨_, β, rfl⟩; rfl
  have i : ∀ q, (∀ b, pr b q = 0) → q = 0 := fun q h => Subtype.ext (_root_.funext fun β => h ⟨_, β, rfl⟩)
  have hPrMem : ∀ b q, pr b q ∈ W.normalization4 (W.S j ⊔ constantLift W.F ⊤) := by rintro ⟨_, β, rfl⟩ q; exact (mem_invariantIntegral_iff.1 q.2).2 β
  have c : ∀ q n, (productPolynomial (pr · q)).coeff n ∈ W.S j ⊔ constantLift W.F (decompositionFixedSubring v) := fun q n => dual_apply_sum_mul_eval A V reg (liftToGenericFiber_coeff_mem (hPrMem · q) n) fun σ y y' u Ψ a b g => by
    suffices h : ∀ b : approxClosure W v 𝓗, Ψ.toRingHom.comp b.1 ∈ approxClosure W v 𝓗 from rootProduct_coeff_fixed (f := Ψ.toRingHom) (φ := fun b => ⟨_, h b⟩)
      (fun _ _ e => Subtype.ext (RingHom.ext fun q => Ψ.injective (RingHom.congr_fun (congrArg Subtype.val e) q))) (fun _ => by rfl) n
    rintro ⟨_, β, rfl⟩
    obtain ⟨x, w, m, -⟩ := exists_galoisLink_congruent b three_pos dvd_rfl (translate_mem_domain (t _ β.2).1 (C.wf _ _ _ _ b).1)
    obtain ⟨β', -, k, rfl⟩ := (sigma_equivariant D C _ _ _ _ _ _ (t _ β.2).1 b).1 _ _ m
    have o : SingleStepContraction W v Ψ β β' := ⟨_, _, _, _, _, a, b, m, k, g⟩
    exact ⟨⟨β', mem_of_singleStep t o⟩, RingHom.ext fun q => (q.2 Ψ β ⟨β', _⟩ o).symm⟩
  have dt : ∀ a b, W.d j a ((W.P j).t b) = if a = b then 1 else 0 := fun a b => by
    rw [← (A.intervalProjection2 j).2.2.2.1, ((A.intervalProjection2 j).2.1.dt a b).1]; split_ifs <;> rfl
  have hDZero : ∀ b, ∀ a ∈ bounded_generated_field_properties W v, W.d j b a = 0 := fun b a m => isDerivation_vanishes_algebraic (isDerivation_of_derivation _) (isAlgebraic_of_mem_constants m)
  have e0 := etale_eval_polynomial_adjoin pushout_with_derivations_exists (bounded_generated_field_properties W v) (A.intervalProjection2 j).1 dt hDZero
  have intervalProjection2 := etale_finite_of_bounded_derivations _ _ _ _ μ pr _ _ _ _ (bounded_generated_field_properties W v) _ e0 dt hDZero e i (fun b q => ⟨⟨_, derivation_mem_invariantIntegral A V reg b q.2⟩, by rintro ⟨_, β, rfl⟩; rfl⟩)
    fun q => (exists_monic_charpoly e i c q).imp fun _ h => h.1
  have hExistsBeta : ∀ y (z : restrictedInvariantSubring W v j 𝓗 →+* ℂ), W.CoordinateFamily y (z.comp μ) → ∃ β, ∀ q, W.consistentBlockSum y (q.1 β) (z q) := fun y z h => by
    obtain ⟨⟨_, β, rfl⟩, k⟩ := exists_root_of_pow_eq e i c h.le (fun b q => A.intClosure_le_domain_of_baseChart h.mem_hom_iff_intertwines (le_sup_left.trans h.le) (hPrMem b q)) (W.ev y) z (h.model_hom_ext_of_projection (exists_point4 h.mem_hom_iff_intertwines _))
    exact ⟨β, fun q => ⟨h.mem_hom_iff_intertwines, _, (k q).symm⟩⟩
  refine ⟨_, μ, fun l => ⟨_, zeta_ratio_mem2 A t l⟩, fun _ _ => rfl, intervalProjection2, fun _ _ => rfl, by_contra fun n => ?_, fun b _ => derivation_mem_invariantIntegral A V reg b,
    fun j' => ⟨_, transition_mem_localized A t V hKindsBound sigma_equivariant reg commute_conj_iff j'⟩, fun I h => let ⟨⟨_, β, rfl⟩, k⟩ := exists_scalar_mul_integral_poly i I h; ⟨β, k⟩,
    fun y m l => ⟨fun q β => A.intClosure_le_domain_of_baseChart m l ((mem_invariantIntegral_iff.1 q.2).2 β), fun z h => let ⟨β, k⟩ := hExistsBeta y z h; ⟨β, fun β' => ⟨fun k' =>
      sector_and_auxiliary_inputs A t V hKindsBound sigma_equivariant reg commute_conj_iff m l fun q o w f => (k ⟨q, o⟩).model_hom_ext_of_projection f ▸ k' ⟨q, o⟩, fun ⟨γ, g, f⟩ q => (invariant_eq_of_congruent A t q.2.1 g f).symm ▸ k q⟩⟩⟩⟩
  have hSupLe : ∀ y ∈ D.X, constantLift W.F (decompositionFixedSubring v) ≤ W.L y := fun y m => lift_le2 fun c _ => (A.eval_apply2 m c).mem_hom_iff_intertwines
  obtain ⟨x, m, -⟩ := A.den ∅
  obtain ⟨z, a, b⟩ := null (k := bounded_generated_field_properties W v) (f := μ.comp (inclusion le_sup_right)) (intervalProjection2.2.finiteType.comp (by
    have := (finiteType_of_etale2 e0).comp (RingHom.finiteType_algebraMap.2 (inferInstance : Algebra.FiniteType (bounded_generated_field_properties W v).toSubring _))
    rwa [algebraMap_eq, eval₂Hom_comp_C] at this)) ((W.ev x).comp (inclusion (hSupLe x m))) n
  have a' : ∀ y ∈ D.X, W.CoordinateFamily y ((z.comp μ).comp (inclusion le_sup_right)) := by
    rintro y o ⟨_, c, r, rfl⟩
    exact ((A.eval_apply2 m c).2.2.symm.trans (RingHom.congr_fun a ⟨_, c, r, rfl⟩).symm) ▸ A.eval_apply2 o c
  obtain ⟨y, o⟩ := ((pt _ _ _ _ W _ H N A j).2.1 ((z.comp μ).comp (inclusion le_sup_left))).1.2 fun ⟨_, _⟩ r f => by
    obtain ⟨c, g, -, g'⟩ := A.ackermannBound2 r
    subst f
    exact (a' x m ⟨_, c, mem_galoisFixedSubring_iff.2 fun σ h => fixes_field_of_valuation_fixed2 A V h c.1 (g ▸ (r : K).2), g'.symm⟩).model_hom_ext_of_projection (A.consistentBlockSum_kappa m r)
  obtain ⟨β, k⟩ := hExistsBeta y z (o.wittFamily_sup (a' y o.mem_hom_iff_intertwines))
  refine (C.base 3 three_pos dvd_rfl).1.model.ne _ (translate_mem_domain (t _ β.2).1 o.mem_hom_iff_intertwines) (_root_.funext fun l => ?_)
  obtain ⟨f, g⟩ := (A.val _ _ (t _ β.2).1 (W.i j) l).2 y o.mem_hom_iff_intertwines
  have n := A.theta_zero_ne_zero o.mem_hom_iff_intertwines o.le
  exact (div_eq_zero_iff.1 (((g n).1.model_hom_ext_of_projection (k ⟨_, zeta_ratio_mem2 A t l⟩)).trans (b _ (Ideal.subset_span ⟨l, rfl⟩)))).resolve_right
    (mul_ne_zero (pow_ne_zero _ f) n)
omit A t V
theorem holds_of_chartData (pushout_with_derivations_exists : PushoutProperties) (etale_finite_of_bounded_derivations : FiniteEtaleFromDerivations) (pt : MixedArithmeticStatement) : stabilizerEtaleCover := fun _ _ _ _ W _ _ _ A _ _ _ V j _ 𝓗 t => by
  obtain ⟨Q, μ, G, h⟩ := exists_chartData (j := j) A t V hKindsBound sigma_equivariant reg commute_conj_iff pushout_with_derivations_exists etale_finite_of_bounded_derivations pt
  refine ⟨Q, μ, G, h.mu, h.intervalProjection2.1, h.intervalProjection2.2, h.g, h.sp, fun j' => ?_, h.pr, h.pt⟩
  obtain ⟨m, k, -⟩ := h.h j'
  obtain ⟨n, o⟩ := exists_common_power_clearing (a := fun x : Bool × _ × _ => fun β : 𝓗 => (bif x.1 then W.c j j' β else (W.c j j' β)⁻¹) x.2.1 x.2.2) (fun _ => m)
    fun | (true, a, b) => (k a b).1 | (false, a, b) => (k a b).2
  exact ⟨n, of fun a b => ⟨_, o (true, a, b)⟩, of fun a b => ⟨_, o (false, a, b)⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩

end PureShimura2.extendLie.ExtendCore
