/- Reading edition
Studies rings étale modulo p over complete rings with algebraically closed residue field,
proving Noetherianity, reducedness modulo p, idempotent decompositions, and that maximal
ideals come from sections.
-/

import P.PureShimura.P.PAdicIdealAndEtaleModP

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.E
open Ideal (span)
open Ideal.Quotient (mk mk_surjective eq_zero_iff_mem)
open scoped TensorProduct
open MvPolynomial (eval₂Hom eval₂Hom_C eval₂Hom_X')

variable {p : ℕ} {S T A B W σ : Type} [CommRing S] [CommRing T] [CommRing A] [CommRing B] [CommRing W]
def IsPadicHenselRing2 (p : ℕ) (W : Type) [CommRing W] : Prop := p.Prime ∧ isChartPlace p W ∧ (I p W).IsMaximal ∧
  ∀ f : Polynomial W, f.Monic → 0 < f.degree → ∃ a, (p : W) ∣ f.eval a

theorem tensorEval {z : S} (c : IsAdicComplete (span {z}) S) (u : ℕ → S) : ∃ L, ∀ n, z ^ n ∣ ∑ l ∈ Finset.range n, z ^ l * u l - L := by
  have e : ∀ n (x y : S), x ≡ y [SMOD (span {z} ^ n • ⊤ : Submodule S S)] ↔ z ^ n ∣ x - y := fun n x y => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  simpa only [e] using c.toIsPrecomplete.prec (f := fun n => ∑ l ∈ Finset.range n, z ^ l * u l) fun l => (e _ _ _).2 (by
    rw [dvd_sub_comm, ← Finset.sum_Ico_eq_sub _ l]
    exact Finset.dvd_sum fun i h => (pow_dvd_pow _ (Finset.mem_Ico.1 h).1).mul_right _)
theorem isNoetherian_of_quotient (c : IsAdicComplete (I p S) S) [IsNoetherianRing (S ⧸ I p S)] : IsNoetherianRing S := .of_prime fun P hP => by
  have fg : (P.map (mk (I p S))).FG := IsNoetherian.noetherian _
  by_cases m : (p : S) ∈ P
  · refine Ideal.fg_of_fg_map_of_fg_inf_ker_of_surjective fg ?_ mk_surjective
    rw [Ideal.mk_ker, inf_eq_right.2 ((Ideal.span_singleton_le_iff_mem _).2 m)]
    exact Submodule.fg_span_singleton _
  obtain ⟨n, a, ha⟩ := Submodule.fg_iff_exists_fin_generating_family.1 fg
  choose b hb hb' using fun i => (Ideal.mem_map_iff_of_surjective _ mk_surjective).1 (ha.le (Submodule.subset_span ⟨i, rfl⟩))
  have st : ∀ x : P, ∃ (c : Fin n → S) (y : P), x.1 - ∑ i, c i * b i = p * y := fun x => by
    obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (ha.ge (Ideal.mem_map_of_mem _ x.2))
    choose c' hc using fun i => mk_surjective (c i)
    obtain ⟨y, e⟩ : (p : S) ∣ x.1 - ∑ i, c' i * b i := mk_eq_mk_iff_dvd_sub.1 (by simp [← e, hc, hb'])
    exact ⟨c', ⟨y, (hP.mem_or_mem (e ▸ sub_mem x.2 (sum_mem fun i _ => P.mul_mem_left _ (hb i)))).resolve_left m⟩, e⟩
  choose u y e using st
  refine Submodule.fg_iff_exists_fin_generating_family.2 ⟨n, b, le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 hb)) fun x hx => ?_⟩
  choose L hL using fun i => tensorEval c fun l => u (y^[l] ⟨x, hx⟩) i
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨L, (sub_eq_zero.1 (eq_zero_of_forall_pow_dvd c.toIsHausdorff pm fun k => ?_)).symm⟩
  have : x - ∑ i, (∑ l ∈ Finset.range k, p ^ l * u (y^[l] ⟨x, hx⟩) i) * b i = p ^ k * (y^[k] ⟨x, hx⟩).1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [Finset.sum_range_succ, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, Function.iterate_succ_apply']
      rw [pow_succ, mul_assoc, ← e]
      linear_combination ih
  rw [eq_add_of_sub_eq this, add_sub_assoc, ← Finset.sum_sub_distrib]
  exact dvd_add (dvd_mul_right _ _) (Finset.dvd_sum fun i _ => by rw [smul_eq_mul, ← sub_mul]; exact (hL i k).mul_right _)

theorem isReduced_and_idempotents_of_etale [IsDomain A] [IsIntegrallyClosed A] {f : A →+* B} (h : f.Etale) : IsReduced B ∧
    ∃ (n : ℕ) (e : Fin n → B), CompleteOrthogonalIdempotents e ∧ ∀ i, (span {1 - e i}).IsPrime := by
  classical
  algebraize [f]
  let K := FractionRing A
  obtain ⟨ι, _, F, _, _, ρ, -⟩ := (Algebra.Etale.iff_exists_algEquiv_prod K (K ⊗[A] B)).1 inferInstance
  cases nonempty_fintype ι
  let r : B ⊗[A] K ≃+* ∀ i, F i := (Algebra.TensorProduct.comm A B K).toRingEquiv.trans ρ.toRingEquiv
  let g := r.toRingHom.comp (algebraMap B (B ⊗[A] K))
  have i : Function.Injective g := r.injective.comp (Algebra.TensorProduct.includeLeft_injective (S := A) (IsFractionRing.injective A K))
  have c := CompleteOrthogonalIdempotents.single F
  have : ∀ i, ∃ b, g b = Pi.single i 1 := fun i => by
    obtain ⟨x, e⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth (R := A) (S := B) (B := K)).2 ⟨r.symm (Pi.single i 1),
      Polynomial.X ^ 2 - Polynomial.X, by monicity!, by simp [sq, ← map_mul, (c.idem i).eq]⟩
    have : (TensorProduct.toIntegralClosure A B K x).1 ∈ (algebraMap B (B ⊗[A] K)).range := by
      clear e
      induction x with
      | add x y a b => rw [map_add]; exact add_mem a b
      | tmul b a =>
        obtain ⟨a', e⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral a.2
        refine ⟨a' • b, ?_⟩
        show (a' • b) ⊗ₜ 1 = b ⊗ₜ a.1
        rw [TensorProduct.smul_tmul, ← e, Algebra.algebraMap_eq_smul_one]
    rw [e] at this
    obtain ⟨b, e⟩ := this
    exact ⟨b, (congrArg r e).trans (r.apply_symm_apply _)⟩
  choose e he using this
  refine ⟨isReduced_of_injective g i, _, e ∘ (Fintype.equivFin ι).symm, (CompleteOrthogonalIdempotents.equiv _).2
    ((CompleteOrthogonalIdempotents.map_injective_iff g i).1 ((funext he : g ∘ e = _) ▸ c)), fun l => ?_⟩
  rw [Function.comp_apply]
  generalize (Fintype.equivFin ι).symm l = l
  convert RingHom.ker_isPrime ((Pi.evalRingHom F l).comp g)
  refine le_antisymm ((Ideal.span_singleton_le_iff_mem _).2 (by simp [he])) fun b q => Ideal.mem_span_singleton.2 ⟨b, i ?_⟩
  rw [map_mul, map_sub, map_one, he, sub_mul, ← Pi.single_mul_left, one_mul, one_mul, show g b l = 0 from q, Pi.single_zero, sub_zero]
theorem lift_completeOrthogonalIdempotents {n : ℕ} (c : IsAdicComplete (I p S) S) {e : Fin n → S ⧸ I p S} (h : CompleteOrthogonalIdempotents e) :
    ∃ ε : Fin n → S, CompleteOrthogonalIdempotents ε ∧ ∀ i, mk _ (ε i) = e i := by
  let f : (Fin n → ℤ) →+* S ⧸ I p S :=
    { toFun v := ∑ i, v i * e i, map_one' := by simpa using h.complete, map_zero' := by simp
      map_add' v w := by simp [add_mul, Finset.sum_add_distrib]
      map_mul' v w := by
        simp only [Finset.sum_mul_sum, mul_mul_mul_comm _ (e _), h.mul_eq]
        simp }
  obtain ⟨g, a⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (⟨f, fun r => by simp only [algebraMap_int_eq, eq_intCast]; exact map_intCast f r⟩ : (Fin n → ℤ) →ₐ[ℤ] S ⧸ I p S)
  exact ⟨_, (CompleteOrthogonalIdempotents.single fun _ => ℤ).map (g : (Fin n → ℤ) →+* S), fun i =>
    (DFunLike.congr_fun a _).trans (by simp [f, Pi.single_apply])⟩

theorem exists_etaleModP_adic_localization_away (reg : IsRegular (p : S)) (h : S) : ∃ (V : Type) (_ : CommRing V) (π : S →+* V), isChartPlace p V ∧ IsEtaleModP p π ∧ IsUnit (π h) ∧
    (∀ b, ∃ a k, (p : V) ∣ π h ^ k * b - π a) ∧ (∀ a, (p : V) ∣ π a → ∃ k, (p : S) ∣ h ^ k * a) ∧
    ∀ (T : Type) [CommRing T] (u : S →+* T), IsAdicComplete (I p T) T → IsUnit (u h) → ∃! w : V →+* T, w.comp π = u := by
  let L := Localization.Away h
  obtain ⟨V, _, i, b, d⟩ := torsion_bound_of_projection_inputs (map_natCast (algebraMap S L) p ▸ isRegular_algebraMap_of_flat reg)
  refine ⟨V, _, i.comp (algebraMap S L), b, etaleModP_algebraMap.comp d.intervalProjection2, (IsLocalization.Away.algebraMap_isUnit h).map i, fun x => ?_,
    fun a q => ?_, fun T _ u t q => ?_⟩
  · obtain ⟨z, w, rfl⟩ := d.1 x
    obtain ⟨k, a, e⟩ := IsLocalization.Away.surj h z
    exact ⟨a, k, i (algebraMap S L h) ^ k * w, by simp only [RingHom.comp_apply, ← e, map_mul, map_pow]; ring⟩
  · obtain ⟨z, e⟩ := d.2 _ q
    obtain ⟨k, a', e'⟩ := IsLocalization.Away.surj h z
    obtain ⟨n, e⟩ := IsLocalization.Away.exists_of_eq (S := L) h (a := h ^ k * a) (b := p * a')
      (by simp only [map_mul, map_pow, map_natCast, e, ← e']; ring)
    exact ⟨n + k, h ^ n * a', by linear_combination e⟩
  obtain ⟨w, e, u'⟩ := existsUnique_lift3 b.1 d t pm (IsLocalization.Away.lift h q)
  exact ⟨w, (congrArg (RingHom.comp · (algebraMap S L)) e).trans (IsLocalization.Away.lift_comp h q), fun w' e' => u' w'
    (IsLocalization.ringHom_ext (.powers h) (e'.trans (IsLocalization.Away.lift_comp h q).symm))⟩

abbrev fourPermutations (p : ℕ) (j : W →+* S) (t : σ → S) : MvPolynomial σ (W ⧸ I p W) →+* S ⧸ I p S := eval₂Hom (reduce2 p j) fun i => mk _ (t i)
variable {j : W →+* S} {t : σ → S}
theorem eval_map_mk (f : MvPolynomial σ W) : fourPermutations p j t (f.map (mk _)) = mk _ (eval₂Hom j t f) :=
  DFunLike.congr_fun (MvPolynomial.ringHom_ext (f := (fourPermutations p j t).comp (MvPolynomial.map (mk _))) (g := (mk _).comp (eval₂Hom j t))
    (by simp; intro; rfl) (by simp)) f
theorem etaleModP_evalHom_iff : IsEtaleModP p (eval₂Hom j t) ↔ (fourPermutations p j t).Etale := by
  let e : MvPolynomial σ W ⧸ I p _ →+* MvPolynomial σ (W ⧸ I p W) := Ideal.Quotient.lift _ (MvPolynomial.map (mk _)) fun a h => by
    obtain ⟨b, rfl⟩ := scaleFactorAux.1 h
    rw [map_mul, map_natCast, ← map_natCast MvPolynomial.C, natCast_eq_zero_of_mem pm, map_zero, zero_mul]
  have b : e.Etale := .of_bijective ⟨Function.LeftInverse.injective (g := fourPermutations p MvPolynomial.C MvPolynomial.X) fun a => by
    obtain ⟨a, rfl⟩ := mk_surjective a
    exact (eval_map_mk a).trans (by simp), Ideal.Quotient.lift_surjective_of_surjective _ _ (MvPolynomial.map_surjective _ mk_surjective)⟩
  rw [etaleModP_iff_quotMap_etale, show reduce2 p (eval₂Hom j t) = (fourPermutations p j t).comp e from Ideal.Quotient.ringHom_ext (RingHom.ext fun f => (eval_map_mk f).symm)]
  exact ⟨etale_of_comp b, RingHom.Etale.stableUnderComposition _ _ b⟩
theorem exists_pow_periodic [Finite σ] (h : IsEtaleModP p (eval₂Hom j t)) : (reduce2 p j).FiniteType := by
  rw [← MvPolynomial.eval₂Hom_comp_C (reduce2 p j) fun i => mk _ (t i)]
  exact (RingHom.FiniteType.of_finitePresentation (RingHom.Etale.iff_flat_and_formallyUnramified.1 (etaleModP_evalHom_iff.1 h)).2.2).comp
    (RingHom.finiteType_algebraMap.2 inferInstance)

theorem IsPadicHenselRing2.ac (w : IsPadicHenselRing2 p W) : @IsAlgClosed (W ⧸ I p W) (@Ideal.Quotient.field _ _ _ w.2.2.1) := by
  have := w.2.2.1
  let := Ideal.Quotient.field (I p W)
  refine .of_exists_root _ fun f m i => ?_
  obtain ⟨g, rfl, d, m'⟩ := Polynomial.lifts_and_degree_eq_and_monic (Polynomial.map_surjective _ mk_surjective f) m
  obtain ⟨a, e⟩ := w.2.2.2 g m' (d ▸ Polynomial.degree_pos_of_irreducible i)
  exact ⟨mk _ a, by rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, mk_eq_zero_iff_dvd.2 e]⟩
theorem isUnit_iff_not_dvd (c : IsAdicComplete (I p W) W) (m : (I p W).IsMaximal) {a : W} : IsUnit a ↔ ¬ (p : W) ∣ a :=
  let := Ideal.Quotient.field (I p W)
  ⟨fun u d => m.ne_top (Ideal.eq_top_of_isUnit_mem _ (scaleFactorAux.2 d) u), fun d => isUnit_of_residue_isUnit c (Ne.isUnit (mt mk_eq_zero_iff_dvd.1 d))⟩
theorem IsPadicHenselRing2.isUnit_of_residue_isUnit (w : IsPadicHenselRing2 p W) {a : W} : IsUnit a ↔ ¬ (p : W) ∣ a := isUnit_iff_not_dvd w.2.1.2 w.2.2.1
theorem natCast_mem_maximal_of_adicComplete (c : IsAdicComplete (I p S) S) {𝔪 : Ideal S} (m : 𝔪.IsMaximal) : (p : S) ∈ 𝔪 :=
  (Ideal.mem_sInf.1 (IsAdicComplete.le_jacobson_bot (I p S) pm)) ⟨bot_le, m⟩

variable [Finite σ] (w : IsPadicHenselRing2 p W) (c : isChartPlace p S) (h : IsEtaleModP p (eval₂Hom j t))
include w h
theorem quotient_noetherian_and_jacobson : IsNoetherianRing (S ⧸ I p S) ∧ IsJacobsonRing (S ⧸ I p S) := by
  have := w.2.2.1
  let := Ideal.Quotient.field (I p W)
  have f := exists_pow_periodic h
  refine ⟨?_, f.isJacobsonRing⟩
  algebraize [reduce2 p j]
  exact Algebra.FiniteType.isNoetherianRing (W ⧸ I p W) _
theorem quotient_reduced_with_idempotents : IsReduced (S ⧸ I p S) ∧
    ∃ (n : ℕ) (e : Fin n → S ⧸ I p S), CompleteOrthogonalIdempotents e ∧ ∀ i, (span {1 - e i}).IsPrime :=
  have := w.2.2.1
  let := Ideal.Quotient.field (I p W)
  isReduced_and_idempotents_of_etale (etaleModP_evalHom_iff.1 h)
theorem radius2 : (I p S).IsRadical := (Ideal.isRadical_iff_quotient_reduced _).2 (quotient_reduced_with_idempotents w h).1
include c
theorem isNoetherianRing_of_etale_chart : IsNoetherianRing S := have := (quotient_noetherian_and_jacobson w h).1; isNoetherian_of_quotient c.2
theorem exists_idempotents_prime_components : ∃ (n : ℕ) (ε : Fin n → S), CompleteOrthogonalIdempotents ε ∧ ∀ i, (span {(p : S), 1 - ε i}).IsPrime := by
  obtain ⟨n, e, a, b⟩ := (quotient_reduced_with_idempotents w h).2
  obtain ⟨ε, d, f⟩ := lift_completeOrthogonalIdempotents c.2 a
  refine ⟨n, ε, d, fun i => ?_⟩
  convert (b i).comap (mk (I p S))
  rw [← f, ← map_one (mk (I p S)), ← map_sub, ← Set.image_singleton (f := mk (I p S)), ← Ideal.map_span, Ideal.comap_map_of_surjective _ mk_surjective,
    ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, Ideal.span_insert, sup_comm]
variable [EtaleLiftsAlongSurjections]
theorem point2 {𝔪 : Ideal S} (m : 𝔪.IsMaximal) : ∃ z : S →+* W, z.comp j = .id W ∧ 𝔪 = (I p W).comap z := by
  have := w.2.2.1
  let := Ideal.Quotient.field (I p W)
  let := Ideal.Quotient.field 𝔪
  have := w.ac
  have l := (Ideal.span_singleton_le_iff_mem _).2 (natCast_mem_maximal_of_adicComplete c.2 m)
  let a := RingEquiv.ofBijective _ (IsAlgClosed.ringHom_bijective_of_isIntegral _ (RingHom.finite_iff_finiteType_of_isJacobsonRing.2
    ((exists_pow_periodic h).comp_surjective (Ideal.Quotient.factor_surjective l))).to_isIntegral)
  choose τ e using fun i => mk_surjective (a.symm (mk 𝔪 (t i)))
  obtain ⟨z, ⟨hZCondition, hZRelation⟩, -⟩ := toSubmodule2 c h w.2.1.2 pm (eval₂Hom (.id W) τ) (a.symm.toRingHom.comp (mk 𝔪))
    (MvPolynomial.ringHom_ext (fun r => by simp; exact a.symm_apply_eq.2 rfl) (by simp [e]))
  refine ⟨z, RingHom.ext fun r => by simpa using DFunLike.congr_fun hZRelation (.C r), Ideal.ext fun s => ?_⟩
  rw [Ideal.mem_comap, ← eq_zero_iff_mem, ← eq_zero_iff_mem, ← map_eq_zero_iff _ a.symm.injective]
  exact Eq.congr_left (DFunLike.congr_fun hZCondition s).symm
theorem exists_section_separating {Q : Ideal (S ⧸ I p S)} (q : Q.IsRadical) {f : S} (n : mk _ f ∉ Q) :
    ∃ z : S →+* W, z.comp j = .id W ∧ (∀ s, mk _ s ∈ Q → (p : W) ∣ z s) ∧ ¬ (p : W) ∣ z f := by
  rw [← isJacobsonRing_iff.1 (quotient_noetherian_and_jacobson w h).2 Q q, Ideal.jacobson, Ideal.mem_sInf] at n
  push Not at n
  obtain ⟨M, ⟨l, m⟩, n⟩ := n
  obtain ⟨z, a, b⟩ := point2 w c h (Ideal.comap_isMaximal_of_surjective (mk (I p S)) mk_surjective (K := M))
  exact ⟨z, a, fun s d => scaleFactorAux.1 (b.le (l d)), fun d => n (b.ge (scaleFactorAux.2 d))⟩
theorem down2 (f : S) (d : ∀ z : S →+* W, z.comp j = .id W → (p : W) ∣ z f) : (p : S) ∣ f := by_contra fun n =>
  have := (quotient_reduced_with_idempotents w h).1
  let ⟨z, a, _, b⟩ := exists_section_separating w c h Ideal.isRadical_bot (mt mk_eq_zero_iff_dvd.1 n)
  b (d z a)

end PureShimura2.FrobeniusChartsAndTransfer.E
