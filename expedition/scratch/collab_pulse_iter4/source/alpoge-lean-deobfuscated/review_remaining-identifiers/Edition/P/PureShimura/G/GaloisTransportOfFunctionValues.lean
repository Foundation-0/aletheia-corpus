/- Reading edition
Studies saturation of subrings by nonzero integers and Galois transport of period data.
Shows transport relations on function values are reflexive, symmetric, transitive, unique,
and realized by field automorphisms fixing a base field.
-/

import P.PureShimura.R.ReductionSchemeAxiomsAssembly
import P.PureShimura.S.SubringChartsAndValueCompatibility
import P.AdditionalResults.C.ComplexEmbeddingsAndIndependentTuples

set_option autoImplicit false
noncomputable section
namespace PureShimura2.extendLie
open Matrix MvPolynomial NumberField PureShimura2.normProduct Subring

theorem exists_complex_aut_extending3 (τ : AlgNumbers →+* ℂ) : ∃ σ : ℂ ≃+* ℂ, ∀ c : AlgNumbers, σ c = τ c :=
  (Siegel2.F.complex_extensions_and_independence AlgNumbers.toSubfield ((Algebraic.countable ℚ ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h)).1 τ
theorem eq_of_forall_zmod {S R k : Type} [CommRing S] [CommRing R] [Field k] [IsAlgClosed k] {φ : S →+* R} (i : φ.IsIntegral)
    (j : Function.Injective φ) (ε : S →+* k) : ∃ ε' : R →+* k, ε'.comp φ = ε := by
  algebraize [φ]
  haveI := RingHom.ker_isPrime ε
  obtain ⟨q, -, _, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := R) (RingHom.ker ε) ⊥
    ((RingHom.injective_iff_ker_eq_bot φ).1 j ▸ bot_le :)
  haveI : q.LiesOver (RingHom.ker ε) := ⟨e.symm⟩
  letI := ε.kerLift.toAlgebra
  haveI : FaithfulSMul (S ⧸ RingHom.ker ε) k := (faithfulSMul_iff_algebraMap_injective _ _).2 ε.kerLift_injective
  haveI : Module.IsTorsionFree (S ⧸ RingHom.ker ε) (R ⧸ q) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (FaithfulSMul.algebraMap_injective _ _)
  let ψ : (R ⧸ q) →ₐ[S ⧸ RingHom.ker ε] k := IsAlgClosed.lift
  exact ⟨ψ.toRingHom.comp (Ideal.Quotient.mk q), RingHom.ext fun a => ψ.commutes (Ideal.Quotient.mk _ a)⟩
section
variable {F : Type} [Field F] [CharZero F] {S : Subring F} {a : F}
def natSaturation (S : Subring F) : Subring F where
  carrier := {a | ∃ n : ℕ, n ≠ 0 ∧ n * a ∈ S}
  mul_mem' := fun ⟨n, n0, u⟩ ⟨k, hK6, w⟩ => ⟨n * k, mul_ne_zero n0 hK6, by convert mul_mem u w using 1; push_cast; ring⟩
  one_mem' := ⟨1, by simp⟩
  add_mem' := fun ⟨n, n0, u⟩ ⟨k, hK6, w⟩ => ⟨n * k, mul_ne_zero n0 hK6, by
    convert add_mem (mul_mem (natCast_mem S k) u) (mul_mem (natCast_mem S n) w) using 1; push_cast; ring⟩
  zero_mem' := ⟨1, by simp⟩
  neg_mem' := fun ⟨n, n0, u⟩ => ⟨n, n0, by simpa using u⟩
theorem le_natSaturation : S ≤ natSaturation S := fun a u => ⟨1, one_ne_zero, by simpa using u⟩
theorem natSaturation_isLocalization : letI := (inclusion (le_natSaturation (S := S))).toAlgebra; IsLocalization ((nonZeroDivisors ℕ).map (Nat.castRingHom S)) (natSaturation S) := by
  letI := (inclusion (le_natSaturation (S := S))).toAlgebra
  refine ⟨?_, fun ⟨a, n, n0, u⟩ => ⟨⟨⟨_, u⟩, _, n, mem_nonZeroDivisors_of_ne_zero n0, rfl⟩, Subtype.ext (mul_comm _ _)⟩,
    fun e => ⟨1, congrArg _ (inclusion_injective _ e)⟩⟩
  rintro ⟨_, n, m, rfl⟩
  have : (n : F) ≠ 0 := Nat.cast_ne_zero.2 (nonZeroDivisors.ne_zero m)
  exact .of_mul_eq_one ⟨(n : F)⁻¹, n, nonZeroDivisors.ne_zero m, by simp [this]⟩ (Subtype.ext (mul_inv_cancel₀ this))
theorem exists_nat_mul_isIntegral3 (i : IsIntegral (natSaturation S) a) : ∃ n : ℕ, n ≠ 0 ∧ IsIntegral S (n * a) := by
  letI := (inclusion (le_natSaturation (S := S))).toAlgebra
  haveI := natSaturation_isLocalization (S := S)
  haveI : IsScalarTower S (natSaturation S) F := .of_algebraMap_eq fun _ => rfl
  obtain ⟨⟨_, n, m, rfl⟩, u⟩ := i.exists_multiple_integral_of_isLocalization ((nonZeroDivisors ℕ).map (Nat.castRingHom S)) a
  exact ⟨n, nonZeroDivisors.ne_zero m, u⟩
theorem exists_extension_to_saturation {k : Type} [Field k] [CharZero k] (ε : S →+* k) : ∃ ε' : natSaturation S →+* k, ε'.comp (inclusion le_natSaturation) = ε := by
  letI := (inclusion (le_natSaturation (S := S))).toAlgebra
  haveI := natSaturation_isLocalization (S := S)
  exact ⟨_, IsLocalization.lift_comp (M := (nonZeroDivisors ℕ).map (Nat.castRingHom S)) (by
    rintro ⟨_, n, m, rfl⟩; simpa using nonZeroDivisors.ne_zero m)⟩
end
theorem valuation_top_eq_one {a : ℂ} (n : a ≠ 0) : (⊤ : ValuationSubring ℂ).valuation a = 1 :=
  ((⊤ : ValuationSubring ℂ).valuation_eq_one_iff ⟨a, trivial⟩).1 (.of_mul_eq_one ⟨a⁻¹, trivial⟩ (Subtype.ext (mul_inv_cancel₀ n)))
section
variable {D : Datum2} {C : D.ThetaFamilyData} {σ τ : ℂ ≃+* ℂ} {y y' y'' : Vec2 D.n ℝ} {u u' : ℕ → SquareMatrix D.n ℤ} {M : ℕ} {K : TriBits}
theorem exists_inverse2 (h : C.GaloisCompatibleData σ y y' u) : ∃ w, C.GaloisCompatibleData σ.symm y' y w ∧ ∀ N, 0 < N → sameValueAt N (w N * u N) 1 ∧ sameValueAt N (u N * w N) 1 := by
  obtain ⟨w, a, b⟩ := C.inv _ _ _ _ h
  obtain ⟨w', -, c⟩ := C.inv _ _ _ _ a
  refine ⟨w, a, fun N n => ⟨b N n, sameValueAt_trans (sameValueAt_mul (sameValueAt_trans (B := w' N * w N * u N) ?_ ?_) sameValueAt_refl) (c N n)⟩⟩
  · simpa using sameValueAt_mul (sameValueAt_symm (c N n)) (sameValueAt_refl (A := u N))
  · simpa [mul_assoc] using sameValueAt_mul (sameValueAt_refl (A := w' N)) (b N n)
theorem transport_unique_mod_congruence (h : C.GaloisCompatibleData σ y y' u) (h' : C.GaloisCompatibleData σ y y'' u') (m : 0 < M) (e : sameValueAt M (u M) (u' M)) : ∃ γ ∈ D.level2 M, y'' = act2 γ y' := by
  obtain ⟨γ, k, a, b⟩ := exists_congr_relating_targets h h'
  obtain ⟨w, -, c⟩ := exists_inverse2 h
  refine ⟨γ, mem_congruenceSubgroup_iff2.2 ⟨(mem_congruenceSubgroup_iff2.1 k).1, sameValueAt_trans ?_ (sameValueAt_trans (sameValueAt_mul (sameValueAt_symm (sameValueAt_trans e (b M m))) sameValueAt_refl) (c M m).2)⟩, a⟩
  simpa [mul_assoc] using sameValueAt_mul (sameValueAt_refl (A := γ.1)) (sameValueAt_symm (c M m).2)
theorem CombinedMaskIndex.at (h : CombinedMaskIndex C σ M) (l : IsPositiveMultipleOfThree M) (m : y ∈ D.X) : ∃ y' u, C.GaloisCompatibleData σ y y' u ∧ sameValueAt M (u M) 1 :=
  let ⟨_, _, _, a, b⟩ := h; let ⟨y', w, c, d⟩ := exists_galoisLink_congruent a l.1 l.2 m; ⟨y', w, c, sameValueAt_trans d b⟩
theorem transport_refl3 (m : y ∈ D.X) : C.GaloisCompatibleData (.refl ℂ) y y fun _ => 1 := by simpa [arithmeticAction_one_apply] using galoisLink_refl_of_congruence (C := C) (one_mem _) m
theorem CombinedMaskIndex.refl_identity : CombinedMaskIndex C (.refl ℂ) M := ⟨_, _, _, transport_refl3 (mem_connectedComponentIn D.mem), sameValueAt_refl⟩
theorem CombinedMaskIndex.symm (h : CombinedMaskIndex C σ M) (l : IsPositiveMultipleOfThree M) : CombinedMaskIndex C σ.symm M :=
  let ⟨_, _, _, a, b⟩ := h; let ⟨w, c, d⟩ := exists_inverse2 a
  ⟨_, _, w, c, sameValueAt_trans (by simpa using sameValueAt_mul (sameValueAt_refl (A := w M)) (sameValueAt_symm b)) (d M l.1).1⟩
theorem CombinedMaskIndex.trans (h : CombinedMaskIndex C σ M) (h' : CombinedMaskIndex C τ M) (l : IsPositiveMultipleOfThree M) : CombinedMaskIndex C (σ.trans τ) M :=
  let ⟨_, _, _, a, b⟩ := h; let ⟨_, _, c, d⟩ := h'.at l (C.wf _ _ _ _ a).2.1
  ⟨_, _, _, C.mul _ _ _ _ _ _ _ a c, by simpa using sameValueAt_mul d b⟩
theorem CombinedMaskIndex.of_level_dvd (h : CombinedMaskIndex C σ M) (m : 0 < M) {M' : ℕ} (l : M' ∣ M) : CombinedMaskIndex C σ M' :=
  let ⟨_, _, _, a, b⟩ := h; ⟨_, _, _, a, sameValueAt_trans (galoisLink_compatible_of_dvd a m l) (sameValueAt_of_dvd l b)⟩
theorem Invariant2.symm (h : Invariant2 K σ) : Invariant2 K σ.symm := fun a m => σ.symm_apply_eq.2 (h a m).symm
theorem Invariant2.trans (h : Invariant2 K σ) (h' : Invariant2 K τ) : Invariant2 K (σ.trans τ) := fun a m => (congrArg τ (h a m)).trans (h' a m)
theorem galois_fixes_sqrt [FiniteDimensional ℚ K] (h : ∀ a : 𝓞 K, σ (a : K) = (a : K)) : Invariant2 K σ := fun a m => by
  haveI : NumberField K := ⟨⟩
  obtain ⟨b, c, -, e⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (⟨a, m⟩ : K)
  rw [show a = (b : K) / (c : K) from (congrArg Subtype.val e).symm, map_div₀, h, h]
variable {V : ValuationSubring ℂ}
theorem IsProductDecomp.symm (h : IsProductDecomp V σ) : IsProductDecomp V σ.symm := fun x a => by
  simpa using (h _ (a.algHom σ.symm.toRingHom.toRatAlgHom)).symm
theorem IsProductDecomp.trans (h : IsProductDecomp V σ) (h' : IsProductDecomp V τ) : IsProductDecomp V (σ.trans τ) := fun x a => (h' _ (a.algHom σ.toRingHom.toRatAlgHom)).trans (h x a)
end

namespace CompatibleTransport
variable {D : Datum2} {C : D.ThetaFamilyData} {s : GradedPairingData} {K : TriBits} {W : CompatibleTransport D C s K} {y y' : Vec2 D.n ℝ} {a a' a'' : W.F} {z z' : ℂ} {S S' : Subring W.F}
  {O : Subring ℂ} {M M' : ℕ} {i : Fin (C.r 3)} {j : Fin W.n} {σ τ : ℂ ≃+* ℂ} {u : ℕ → SquareMatrix D.n ℤ} {u₀ : SquareMatrix D.n ℤ} {Ψ : W.F ≃+* W.F}
  {V : ValuationSubring ℂ}
theorem closure_sup_le_saturation : W.normalization4 (S ⊔ constantLift W.F ⊤) ≤ natSaturation (W.normalization4 S) := fun a h => by
  have : S ⊔ constantLift W.F ⊤ ≤ W.normalization4 (natSaturation S) := sup_le (le_natSaturation.trans le_intClosure) (lift_le2 fun c _ =>
    (Algebra.IsIntegral.isIntegral (R := ℚ) c).map_of_comp_eq ((Rat.castHom W.F).codRestrict (natSaturation S) fun q =>
      ⟨q.den, q.den_ne_zero, (congrArg (· ∈ S) (by rw [← map_natCast (Rat.castHom W.F), ← map_mul, q.den_mul_eq_num, map_intCast])).mpr
        (intCast_mem S q.num)⟩) _ (Subsingleton.elim _ _))
  exact exists_nat_mul_isIntegral3 (intClosure_le_of_le_intClosure this h)
theorem exists_extension_to_closure_sup (ε : S →+* ℂ) : ∃ ε' : W.normalization4 (S ⊔ constantLift W.F ⊤) →+* ℂ, ε'.comp (inclusion (le_sup_left.trans le_intClosure)) = ε := by
  obtain ⟨ε₁, rfl⟩ := eq_of_forall_zmod (φ := inclusion (le_intClosure (S := S))) (fun a => integralClosure.isIntegral a) (inclusion_injective _) ε
  obtain ⟨ε₂, rfl⟩ := exists_extension_to_saturation ε₁
  exact ⟨ε₂.comp (inclusion closure_sup_le_saturation), rfl⟩
theorem block_top_le_saturation : W.B ⊤ M i ≤ natSaturation (W.B O M i) := fun _ h =>
  let ⟨n, a, b⟩ := closure_sup_le_saturation (S := W.Z O i) (intClosure_mono (chartSubring_le le_sup_right fun l => le_sup_left (a := W.Z O i) (ratio_mem_chartSubring l)) h.2)
  ⟨n, a, mul_mem (natCast_mem _ n) h.1, b⟩
theorem saturation_le_sup_top (l : S ≤ S' ⊔ constantLift W.F O) : natSaturation S ≤ S' ⊔ constantLift W.F ⊤ := fun a ⟨n, n0, h⟩ => by
  simpa [n0] using mul_mem (le_sup_right (a := S') (algebraMap_mem5 (O := ⊤) (c := (n : AlgNumbers)⁻¹) trivial)) (sup_le_sup_left (constantLift_mono le_top) _ (l h))
theorem GroupAction2.c (h : W.GroupAction2 σ u Ψ) (c : AlgNumbers) : Ψ (algebraMap _ _ c) = algebraMap _ _ (mapAlgebraic σ c) := h.cs c _ rfl
theorem GroupAction2.c' (h : W.GroupAction2 σ u Ψ) (c : AlgNumbers) : Ψ.symm (algebraMap _ _ c) = algebraMap _ _ (mapAlgebraic σ.symm c) :=
  Ψ.symm_apply_eq.2 (h.cs _ c (σ.apply_symm_apply _).symm).symm
theorem GroupAction2.normalization4 (h : W.GroupAction2 σ u Ψ) (d : IsProductDecomp V σ) : Ψ a ∈ W.normalization4 (W.Z V.toSubring i) ↔ a ∈ W.normalization4 (W.Z V.toSubring i) := by
  have k : ∀ (σ : ℂ ≃+* ℂ) (Ψ : W.F ≃+* W.F), IsProductDecomp V σ → (∀ c, Ψ (algebraMap _ _ c) = algebraMap _ _ (mapAlgebraic σ c)) →
      (∀ l, Ψ (W.f i l) = W.f i l) → ∀ a ∈ W.normalization4 (W.Z V.toSubring i), Ψ a ∈ W.normalization4 (W.Z V.toSubring i) := fun σ Ψ d c f a =>
    map_mem_intClosure Ψ.toRingHom fun s m => le_intClosure (chartSubring_le (S := (W.Z V.toSubring i).comap Ψ.toRingHom) (lift_le2 fun x u =>
      (congrArg (· ∈ W.Z V.toSubring i) (c x)).mpr (le_sup_left (a := constantLift _ _) (algebraMap_mem5 ((d _ (mem_algebraicClosure_iff.1 x.2)).2 u))))
      (fun l => (congrArg (· ∈ W.Z V.toSubring i) (f l)).mpr (ratio_mem_chartSubring l)) m)
  exact ⟨fun m => Ψ.symm_apply_apply a ▸ k _ _ d.symm h.c' (fun l => Ψ.symm_apply_eq.2 (h.fx i l).symm) _ m, k _ _ d h.c (h.fx i) a⟩
theorem GroupAction2.B (h : W.GroupAction2 σ u Ψ) (d : IsProductDecomp V σ) (l : IsPositiveMultipleOfThree M) : Ψ a ∈ W.B V.toSubring M i ↔ a ∈ W.B V.toSubring M i :=
  and_congr (h.lv M l a).1 (h.normalization4 d)
theorem HasBoundedDuplicationModel.of_sameValueAt {u₁ : SquareMatrix D.n ℤ} (h : W.HasBoundedDuplicationModel σ M u₀ a a') (e : sameValueAt M u₁ u₀) : W.HasBoundedDuplicationModel σ M u₁ a a' := fun y y' w z m c => h y y' w z m (sameValueAt_trans c e)
theorem HasBoundedDuplicationModel.of_level_dvd (h : W.HasBoundedDuplicationModel σ M u₀ a a') (m : 0 < M') (l : M ∣ M') : W.HasBoundedDuplicationModel σ M' u₀ a a' := fun y y' w z k c =>
  h y y' w z k (sameValueAt_trans (galoisLink_compatible_of_dvd k m l) (sameValueAt_of_dvd l c))
theorem GoodPrimeData.perm_apply_eq_of_fixes_torsion {N p : ℕ} {v : Place2 p} (P : W.GoodPrimeData N v) [FiniteDimensional ℚ K] (d : IsProductDecomp v.V σ) : Invariant2 K σ := by
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 P.pr.1.ne_zero
  have k : ∀ n : ℕ, ∀ a ∈ K, a ∈ v.V → ∃ w : v.V, σ a - a = p ^ n * w := fun n => by
    induction n with
    | zero => exact fun a m u => ⟨⟨_, sub_mem ((d a ((Algebra.IsAlgebraic.isAlgebraic (⟨a, m⟩ : K)).algHom K.val)).2 u) u⟩, by simp⟩
    | succ n ih =>
      intro a m u
      obtain ⟨z, e⟩ := P.pr.2.2.2 a m u
      refine (ih _ (div_mem (sub_mem m (intCast_mem K z)) (natCast_mem K p)) e).imp fun w hw => ?_
      rw [pow_succ', mul_assoc, ← hw, map_div₀, map_sub, map_intCast, map_natCast]; field_simp; ring
  have e : ∀ a ∈ K, a ∈ v.V → σ a = a := fun a m u => by
    obtain ⟨w, hw⟩ := k 0 a m u
    have := P.pr.2.2.1.toIsHausdorff.haus w fun n => by
      obtain ⟨x, hx⟩ := k n a m u
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact ⟨x, Subtype.ext (by simpa using hw.symm.trans hx)⟩
    simpa [this, sub_eq_zero] using hw
  exact fun a m => (v.V.mem_or_inv_mem a).elim (e a m) fun u => inv_injective ((map_inv₀ σ a).symm.trans (e _ (inv_mem m) u))
theorem GoodPrimeData.nu2 {N p : ℕ} {v : Place2 p} (P : W.GoodPrimeData N v) : v.V.valuation N = 1 := by
  obtain ⟨a, b, e⟩ := ((P.pr.1.coprime_iff_not_dvd.2 fun d => P.pr.2.1 (d.mul_left 3)).cast : IsCoprime (p : v.V) N)
  refine (v.V.valuation_eq_one_iff N).1 (isUnit_of_mul_isUnit_right ((IsLocalRing.isUnit_or_isUnit_of_add_one e).resolve_left fun u => ?_))
  exact v.lt.ne ((v.V.valuation_eq_one_iff p).1 (isUnit_of_mul_isUnit_right u))

variable {l N : ℕ} {H : Transfer4.WeightedLieData s.N l} (A : W.FieldOfDefinition H N)
include A
namespace FieldOfDefinition
theorem automorph_fixes_of_fixes_field (h : W.GroupAction2 σ u Ψ) (k : Invariant2 K σ) (m : a ∈ W.S j) : Ψ a = a := by
  have c : ∀ b, Ψ (W.κ b) = W.κ b := fun b => let ⟨c, e, _, w⟩ := A.ackermannBound2 b; w ▸ h.cs c c (e ▸ k _ (b : K).2).symm
  refine (A.S_le_iff (S := Ψ.toRingHom.eqLocus (.id _))).2 ⟨⟨c, h.fx _⟩, by simp, (map_inv₀ Ψ _).trans (congrArg _ ?_)⟩ m
  exact eval_mem_of_coeffs_mem (S := Ψ.toRingHom.eqLocus (.id _)) c (h.fx _) _
theorem compatible_level_three_of_fixes (k : Invariant2 K σ) : CombinedMaskIndex C σ 3 :=
  ⟨_, (C.ex 3 σ three_pos dvd_rfl (k _ A.fin.2.1)).1 _ (mem_connectedComponentIn D.mem)⟩
theorem fixes_field_of_compatible (l : W.S j ≤ S) (h : W.subringFilter S σ) : Invariant2 K σ :=
  haveI := A.fin.1; galois_fixes_sqrt fun a => let ⟨c, e, _, w⟩ := A.ackermannBound2 a; e ▸ h c (w ▸ l (A.integer_mem_baseChart a))
theorem transport_algebraic_constant (c : AlgNumbers) : W.HasBoundedDuplicationModel σ M u₀ (algebraMap _ _ c) (algebraMap _ _ (mapAlgebraic σ c)) := fun _ _ _ _ m _ e =>
  (A.eval_apply2 e.1 c).model_hom_ext_of_projection e ▸ A.eval_apply2 (C.wf _ _ _ _ m).2.1 _
theorem transport_of_value_condition (l : 0 < M) (m : a' ∈ W.logT M)
    (h : ∀ y z, W.consistentBlockSum y a z → ∃ y' u, C.GaloisCompatibleData σ y y' u ∧ sameValueAt M (u M) u₀ ∧ W.consistentBlockSum y' a' (σ z)) : W.HasBoundedDuplicationModel σ M u₀ a a' := fun y _ _ z k c e => by
  obtain ⟨_, _, k', c', e'⟩ := h y z e
  obtain ⟨γ, g, rfl⟩ := transport_unique_mod_congruence k' k l (sameValueAt_trans c' (sameValueAt_symm c))
  exact A.hasValue_translate_of_invariant g m e'
theorem transport_refl_of_mem (l : 0 < M) (m : a ∈ W.logT M) : W.HasBoundedDuplicationModel (.refl ℂ) M 1 a a := A.transport_of_value_condition l m fun _ _ e => ⟨_, _, transport_refl3 e.1, sameValueAt_refl, e⟩
theorem transport_value_unique (k : Invariant2 K σ) (m : C.GaloisCompatibleData σ y y' u) (l : 0 < M) (h : W.HasBoundedDuplicationModel σ M (u M) a a') (h' : W.HasBoundedDuplicationModel σ M (u M) a a'') : a' = a'' := by
  classical
  obtain ⟨Ψ, c⟩ := A.act σ _ _ _ k m
  obtain ⟨L, q, e⟩ := A.grading_rep (Ψ.symm (a' - a''))
  obtain ⟨x, r, t⟩ := A.den {a, Ψ.symm (a' - a'')}
  obtain ⟨z, e1, -⟩ := t a (by simp)
  obtain ⟨z', e2, hEq⟩ := t (Ψ.symm (a' - a'')) (by simp)
  obtain ⟨x', w, n, g⟩ := exists_galoisLink_congruent m (mul_pos l q.1) (q.2.mul_left M) r
  have cg : ∀ Q, Q ∣ M * L → sameValueAt Q (w Q) (u Q) := fun Q d =>
    sameValueAt_trans (galoisLink_compatible_of_dvd n (mul_pos l q.1) d) (sameValueAt_trans (sameValueAt_of_dvd d g) (sameValueAt_symm (galoisLink_compatible_of_dvd m (mul_pos l q.1) d)))
  have := (c.lv L q _).2 e x x' w z' n (cg _ (dvd_mul_left _ _)) e2
  rw [Ψ.apply_symm_apply] at this
  have := this.model_hom_ext_of_projection ((h x x' w z n (cg _ (dvd_mul_right _ _)) e1).sub2 (h' x x' w z n (cg _ (dvd_mul_right _ _)) e1))
  exact sub_eq_zero.1 ((map_eq_zero Ψ.symm).1 (hEq (by simpa using this)))
theorem exists_automorph_realizing_transport (k : Invariant2 K σ) (l : IsPositiveMultipleOfThree M) (m : CombinedMaskIndex C σ M) : ∃ u Ψ, W.GroupAction2 σ u Ψ ∧ ∀ a ∈ W.logT M, ∀ a', W.HasBoundedDuplicationModel σ M 1 a a' ↔ Ψ a = a' := by
  obtain ⟨_, _, u, m, g⟩ := m
  obtain ⟨Ψ, c⟩ := A.act σ _ _ _ k m
  exact ⟨u, Ψ, c, fun a e a' => ⟨fun h => A.transport_value_unique k m l.1 ((c.lv M l a).2 e) (h.of_sameValueAt g), fun h => h ▸ ((c.lv M l a).2 e).of_sameValueAt (sameValueAt_symm g)⟩⟩
theorem exists_subring_of_fixed_values (k : Invariant2 K σ) (l : IsPositiveMultipleOfThree M) : ∃ T : Subring W.F, ∀ a ∈ W.logT M, a ∈ T ↔ W.HasBoundedDuplicationModel σ M 1 a a := by
  by_cases m : CombinedMaskIndex C σ M
  · obtain ⟨_, Ψ, -, h⟩ := A.exists_automorph_realizing_transport k l m
    exact ⟨Ψ.toRingHom.eqLocus (.id _), fun a e => (h a e a).symm⟩
  · exact ⟨⊤, fun a _ => ⟨fun _ y y' u _ q c => (m ⟨y, y', u, q, c⟩).elim, fun _ => trivial⟩⟩
theorem transport_fixes_base (k : Invariant2 K σ) (l : IsPositiveMultipleOfThree M) (m : a ∈ W.S j) : W.HasBoundedDuplicationModel σ M u₀ a a := fun y y' u z q _ e => by
  obtain ⟨Ψ, c⟩ := A.act σ _ _ _ k q
  exact A.automorph_fixes_of_fixes_field c k m ▸ (c.lv M l a).2 (A.baseChart_le_invariantSubring l.2 m) y y' u z q sameValueAt_refl e
theorem transport_trans2 (l : IsPositiveMultipleOfThree M) (m : CombinedMaskIndex C σ M) (m' : CombinedMaskIndex C τ M) (e : a'' ∈ W.logT M) (h : W.HasBoundedDuplicationModel σ M 1 a a') (h' : W.HasBoundedDuplicationModel τ M 1 a' a'') :
    W.HasBoundedDuplicationModel (σ.trans τ) M 1 a a'' := A.transport_of_value_condition l.1 e fun y z q =>
  let ⟨_, _, b, c⟩ := m.at l q.1; let ⟨_, _, b', c'⟩ := m'.at l (C.wf _ _ _ _ b).2.1
  ⟨_, _, C.mul _ _ _ _ _ _ _ b b', by simpa using sameValueAt_mul c' c, h' _ _ _ _ b' c' (h _ _ _ _ b c q)⟩
theorem symm_of_fixed (k : Invariant2 K σ) (l : IsPositiveMultipleOfThree M) (m : CombinedMaskIndex C σ M) (e : a' ∈ W.logT M) (h : W.HasBoundedDuplicationModel σ M 1 a a') : W.HasBoundedDuplicationModel σ.symm M 1 a' a := by
  obtain ⟨_, Ψ, c, w⟩ := A.exists_automorph_realizing_transport k.symm l (m.symm l)
  have := A.transport_trans2 l m (m.symm l) ((c.lv M l _).1.2 e) h ((w _ e _).2 rfl)
  rw [RingEquiv.self_trans_symm] at this
  exact (w _ e _).2 (A.ext fun y z q => this _ _ _ _ (transport_refl3 q.1) sameValueAt_refl q).symm
theorem polynomialAction_of_between (n : V.valuation N = 1) (l : IsPositiveMultipleOfThree M) (h : W.S j ≤ S) (h' : S ≤ W.S j ⊔ W.B V.toSubring M (W.i j)) :
    W.PolynomialAction V.toSubring M (W.i j) S := by
  refine ⟨l, h'.trans (sup_le (A.baseChart_le_invariantSubring l.2) inf_le_left), _, A.baseChart_le_invariantSubring l.2 (A.generator_mem_baseChart j), (A.gen j).2.1,
    le_intClosure (le_sup_left (a := S) (h (A.S_le_iff.1 le_rfl).2.2)), fun a m => ?_⟩
  obtain ⟨n, u⟩ := (sup_le ((le_sup_left.trans (A.baseChart_sup_eq_away V n).le).trans fun _ ⟨n, u⟩ => ⟨n, le_intClosure u⟩) (inf_le_right.trans (le_awaySubring _)) :
    W.S j ⊔ W.B V.toSubring M (W.i j) ≤ awaySubring _ _ (le_intClosure (A.generator_mem_chartSubring V))) (h' m)
  exact ⟨n, by rw [pow_succ', mul_assoc]; exact mul_mem (le_intClosure (A.generator_mem_chartSubring V)) u⟩
theorem exists_unit_generators (j : Fin W.n) : ∃ T ∈ C.𝒯 3, ∀ l ∈ T, IsUnit (⟨_, A.ratio_mem_baseChart l⟩ : W.S j) := by
  obtain ⟨T, m, q⟩ := A.exists_monomial_divisor j
  refine ⟨T, m, fun l k => ?_⟩
  obtain ⟨P, q⟩ := q l (.inr k)
  refine .of_mul_eq_one (⟨_, eval_mem_of_coeffs_mem A.integer_mem_baseChart A.ratio_mem_baseChart P⟩ * ⟨_, (A.S_le_iff.1 le_rfl).2.2⟩) (Subtype.ext ?_)
  exact (mul_assoc _ _ _).symm.trans ((congrArg (· * _) (by simp [CompatibleTransport.h, q, f]; exact .inl rfl)).trans (mul_inv_cancel₀ (A.gen j).2.1))
theorem exists_galois_wittFamily (ε : S →+* ℂ) (l : W.S j ≤ S) (o : W.PolynomialAction O M (W.i j) S) : ∃ (σ : ℂ ≃+* ℂ) (y : _), W.CoordinateFamily y (σ.symm.toRingHom.comp ε) := by
  obtain ⟨lv, sl, h, hl, h0, hi, k⟩ := o
  obtain ⟨ε, rfl⟩ := exists_extension_to_closure_sup ε
  have b : W.B ⊤ M (W.i j) ≤ W.normalization4 (S ⊔ constantLift W.F ⊤) := inf_le_right.trans (intClosure_mono (A.chartSubring_le_sup.trans (sup_le_sup_right l _)))
  obtain ⟨σ, e⟩ := exists_complex_aut_extending3 (ε.comp ((algebraMap AlgNumbers W.F).codRestrict _ fun c => le_intClosure (le_sup_right (a := S) (algebraMap_mem5 trivial))))
  obtain ⟨T, m, q⟩ := A.exists_unit_generators j
  obtain ⟨y, u⟩ := A.periodPoints2 M _ (σ.symm.toRingHom.comp (ε.comp (inclusion b))) lv (fun a c w => σ.symm_apply_eq.2
    ((congrArg ε (Subtype.ext w)).trans (e c).symm)) (A.exists_ev_ne_zero j) ⟨T, m, fun r t a w => (congrArg (fun x => σ.symm (ε x)) (Subtype.ext w)).trans_ne
      ((q r t).map (σ.symm.toRingHom.comp (ε.comp (inclusion (l.trans (le_sup_left.trans le_intClosure)))))).ne_zero⟩
  have hb : h ∈ W.B ⊤ M (W.i j) := let ⟨n, w⟩ := k 1 (one_mem _)
    ⟨hl, intClosure_mono (chartSubring_mono le_top) (IsIntegral.of_pow n.succ_pos (mul_one (h ^ (n + 1)) ▸ w))⟩
  have n : σ.symm (ε ⟨h, b hb⟩) ≠ 0 := ((IsUnit.of_mul_eq_one ⟨h⁻¹, intClosure_mono (sup_le_sup_left (constantLift_mono le_top) _) hi⟩
    (Subtype.ext (mul_inv_cancel₀ h0))).map (σ.symm.toRingHom.comp ε)).ne_zero
  refine ⟨σ, y, fun a => ?_⟩
  obtain ⟨r, w⟩ := k a a.2
  convert A.isBetweenAt_of_affine (u ⟨_, mul_mem (pow_mem hl _) (sl a.2), intClosure_mono (chartSubring_mono le_top) w⟩) ((u ⟨h, hb⟩).pow (r + 1)) (pow_ne_zero _ n) using 1
  · simp [h0]
  · refine eq_div_of_mul_eq (pow_ne_zero _ n) ?_
    rw [mul_comm, ← map_pow]
    exact (map_mul (σ.symm.toRingHom.comp ε) _ _).symm
theorem exists_wittFamily_of_galois (ε : S →+* ℂ) (l : W.S j ≤ S) (o : W.PolynomialAction O M (W.i j) S) (h : ∀ (σ : ℂ ≃+* ℂ) y, W.CoordinateFamily y (σ.symm.toRingHom.comp ε) →
    CombinedMaskIndex C σ M ∧ ∀ a ∈ S, W.HasBoundedDuplicationModel σ M 1 a a) : ∃ y, W.CoordinateFamily y ε := by
  obtain ⟨σ, y, u⟩ := A.exists_galois_wittFamily ε l o
  obtain ⟨y', w, m, c⟩ := (h σ y u).1.at o.1 u.mem_hom_iff_intertwines
  exact ⟨y', fun a => σ.apply_symm_apply (ε a) ▸ (h σ y u).2 a a.2 y y' w _ m c (u a)⟩
theorem exists_extension_to_sup {ε : S →+* ℂ} (h : W.CoordinateFamily y ε) : ∃ ε' : ↥(S ⊔ constantLift W.F O) →+* ℂ, ∀ y', W.CoordinateFamily y' ε → W.CoordinateFamily y' ε' := by
  have k := exists_point4 h.mem_hom_iff_intertwines (sup_le h.le (lift_le2 (O := O) fun c _ => (A.eval_apply2 h.mem_hom_iff_intertwines c).mem_hom_iff_intertwines))
  refine ⟨_, fun y' h' => .wittFamily_sup (((k.upper_companion _).model_hom_ext_of_projection h).symm ▸ h') fun ⟨_, c, m, rfl⟩ => ?_⟩
  exact (A.eval_apply2 h.mem_hom_iff_intertwines c).model_hom_ext_of_projection (k.upper_companion le_sup_right ⟨_, c, m, rfl⟩) ▸ A.eval_apply2 h'.mem_hom_iff_intertwines c
theorem points_differ_by_congruence_iff {ε : S →+* ℂ} (lv : IsPositiveMultipleOfThree M) (l : S ≤ W.logT M) (f : W.B O M (W.i j) ≤ S ⊔ constantLift W.F O) (h : W.CoordinateFamily y ε) :
    W.CoordinateFamily y' ε ↔ ∃ γ ∈ D.level2 M, y' = PureShimura2.act2 γ y := by
  obtain ⟨ε', k⟩ := A.exists_extension_to_sup (O := ⊤) h
  exact ⟨fun h' => A.sep M _ _ y y' lv (A.exists_ev_ne_zero j) ((k y h).upper_companion (block_top_le_saturation.trans (saturation_le_sup_top f))) ((k y' h').upper_companion _),
    fun ⟨γ, m, e⟩ a => e ▸ A.hasValue_translate_of_invariant m (l a.2) (h a)⟩
end FieldOfDefinition
end CompatibleTransport

theorem point2 : MixedArithmeticStatement := fun D C s K W l H N A j => by
  haveI := A.fin.1
  refine ⟨fun O M S ε => A.exists_galois_wittFamily ε, fun ε => ⟨⟨fun ⟨y, h⟩ b a e => (h b).model_hom_ext_of_projection (e ▸ A.consistentBlockSum_kappa h.mem_hom_iff_intertwines a), fun h => A.exists_wittFamily_of_galois ε le_rfl
    (A.polynomialAction_of_between (valuation_top_eq_one (Nat.cast_ne_zero.2 A.fin.2.2.1.ne')) exists_denom le_rfl le_sup_left) fun σ y u => ?_⟩, fun y y' =>
      A.points_differ_by_congruence_iff exists_denom (A.baseChart_le_invariantSubring dvd_rfl) ((A.norm2 _).trans A.chartSubring_le_sup)⟩, fun V M S ε r => ⟨fun h => A.exists_wittFamily_of_galois ε r.le r.exists_finite_valuation_conditions fun σ y u => ?_,
    fun y y' => A.points_differ_by_congruence_iff r.exists_finite_valuation_conditions.1 r.exists_finite_valuation_conditions.2.1 r.full⟩⟩
  · have k : Invariant2 K σ := galois_fixes_sqrt fun a => (σ.symm_apply_eq.1 ((u ⟨_, A.integer_mem_baseChart a⟩).model_hom_ext_of_projection (A.consistentBlockSum_kappa u.mem_hom_iff_intertwines a))).symm.trans (h _ a rfl)
    exact ⟨A.compatible_level_three_of_fixes k, fun a => A.transport_fixes_base k exists_denom⟩
  · have k : W.subringFilter S σ := fun c m => (σ.symm_apply_eq.1 ((u ⟨_, m⟩).model_hom_ext_of_projection (A.eval_apply2 u.mem_hom_iff_intertwines c))).symm.trans (h _ c rfl)
    exact ⟨(r.preserves_pairing_of_additivity σ).1 k, (r.preserves_pairing_of_additivity σ).2 (.inl k)⟩

end PureShimura2.extendLie
