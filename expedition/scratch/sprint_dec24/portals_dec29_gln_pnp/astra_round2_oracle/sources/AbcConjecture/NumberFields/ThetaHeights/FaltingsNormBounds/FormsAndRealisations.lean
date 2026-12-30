module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsNormBounds.RealisationAlmostEverywhere
public import AbcConjecture.NumberFields.ThetaHeights.Cartier.KaehlerBasis
public import AbcConjecture.NumberFields.ThetaHeights.Cartier.KaehlerBasisTranscendental
public import AbcConjecture.NumberFields.ThetaHeights.Cartier.KaehlerBasisSeparable

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial MeasureTheory Filter Topology ThetaRealize

private theorem alternatingMap_apply_matrix {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {n : ℕ} (f : M [⋀^Fin n]→ₗ[R] N)
    (A : Matrix (Fin n) (Fin n) R) (w : Fin n → M) :
    f (fun j => ∑ k, A j k • w k) = A.det • f w := by
  classical
  have h1 : f (fun j => ∑ k, A j k • w k) =
      ∑ p : Fin n → Fin n, (∏ j, A j (p j)) • f (fun j => w (p j)) := by
    have := (f : MultilinearMap R (fun _ : Fin n => M) N).map_sum (fun j k => A j k • w k)
    rw [AlternatingMap.coe_multilinearMap] at this
    rw [this]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact (f : MultilinearMap R (fun _ : Fin n => M) N).map_smul_univ (fun j => A j (p j))
      (fun j => w (p j))
  have h2 : ∑ p : Fin n → Fin n, (∏ j, A j (p j)) • f (fun j => w (p j)) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n → Fin n => Function.Bijective p),
        (∏ j, A j (p j)) • f (fun j => w (p j)) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp => ?_).symm
    have hnb : ¬ Function.Injective p := fun hi =>
      hp (Finset.mem_filter.2 ⟨Finset.mem_univ _, Finite.injective_iff_bijective.1 hi⟩)
    rw [f.map_eq_zero_of_not_injective (fun j => w (p j))
      (fun hi => hnb (Function.Injective.of_comp (f := w) hi)), smul_zero]
  have h3 : ∑ p ∈ Finset.univ.filter (fun p : Fin n → Fin n => Function.Bijective p),
        (∏ j, A j (p j)) • f (fun j => w (p j)) =
      ∑ σ : Equiv.Perm (Fin n), (∏ j, A j (σ j)) • f (fun j => w (σ j)) :=
    Finset.sum_bij (fun p h => Equiv.ofBijective p (Finset.mem_filter.1 h).2)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => by injection h)
      (fun b _ => ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, b.bijective⟩,
        Equiv.coe_fn_injective rfl⟩) fun _ _ => rfl
  rw [h1, h2, h3, ← Matrix.det_transpose, Matrix.det_apply', Finset.sum_smul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hp : f (fun j => w (σ j)) = Equiv.Perm.sign σ • f w := f.map_perm w σ
  rw [hp]
  simp only [Matrix.transpose_apply, Units.smul_def]
  rw [← Int.cast_smul_eq_zsmul R, smul_smul, mul_comm]

private theorem kaehler_basis_of_transcendence {L K : Type} [Field L] [Field K] [Algebra L K]
    [CharZero L] {g : ℕ} (x : Fin g → K) (hx : IsTranscendenceBasis L x) :
    LinearIndependent K (fun j => KaehlerDifferential.D L K (x j)) ∧
      Submodule.span K (Set.range fun j => KaehlerDifferential.D L K (x j)) = ⊤ := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap L K).injective
  have := hx.isAlgebraic_field
  have : Algebra.IsSeparable (IntermediateField.adjoin L (Set.range x)) K :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact kaehlerBasisOf_holds kaehlerBasisTranscendental_holds kaehlerBasisSeparable_holds L K g x
    ⟨hx, inferInstance⟩

private theorem exists_partials {L K : Type} [Field L] [Field K] [Algebra L K] [CharZero L]
    {g : ℕ} (x : Fin g → K) (hx : IsTranscendenceBasis L x) :
    ∃ δ : Fin g → Derivation L K K, (∀ k l, δ k (x l) = if l = k then 1 else 0) ∧
      ∀ a, KaehlerDifferential.D L K a = ∑ k, δ k a • KaehlerDifferential.D L K (x k) := by
  classical
  obtain ⟨hli, hsp⟩ := kaehler_basis_of_transcendence x hx
  let b := Module.Basis.mk hli hsp.ge
  have hb : ∀ k, b k = KaehlerDifferential.D L K (x k) := fun k => by
    simp [b, Module.Basis.mk_apply]
  refine ⟨fun k => (b.coord k).compDer (KaehlerDifferential.D L K), fun k l => ?_, fun a => ?_⟩
  · change b.coord k (KaehlerDifferential.D L K (x l)) = _
    rw [← hb, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  · change _ = ∑ k, b.coord k (KaehlerDifferential.D L K a) • _
    conv_lhs => rw [← b.sum_repr (KaehlerDifferential.D L K a)]
    simp only [Module.Basis.coord_apply, hb]

private theorem wedge_eq {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}
    (m : TopFormModel L K g) (δ : Fin g → Derivation L K K)
    (hδ : ∀ a, KaehlerDifferential.D L K a =
      ∑ k, δ k a • KaehlerDifferential.D L K (m.coord k : K)) (r : Fin g → K) :
    exteriorPower.ιMulti K g (fun j => KaehlerDifferential.D L K (r j)) =
      ((Matrix.of fun j k => δ k (r j)).det / (m.coeff : K)) • m.formIn L K := by
  have hc : (m.coeff : K) ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  have hrow : (fun j => KaehlerDifferential.D L K (r j)) = fun j =>
      ∑ k, (Matrix.of fun j k => δ k (r j)) j k • KaehlerDifferential.D L K (m.coord k : K) := by
    funext j
    rw [hδ (r j)]
    simp only [Matrix.of_apply]
  rw [hrow, alternatingMap_apply_matrix, TopFormModel.formIn, smul_smul, Algebra.algebraMap_self,
    RingHom.id_apply, div_mul_cancel₀ _ hc]
  simp only [RingHom.id_apply]

section Analytic

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L] {i : L →+* ℂ}
  {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F}
  {hM : 0 < M}

private def Tracks (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (δ : Fin g → Derivation L (thetaFunctionField hM ρ) (thetaFunctionField hM ρ))
    (x : Fin g → thetaFunctionField hM ρ) (a : thetaFunctionField hM ρ) : Prop :=
  ∀ᶠ z in openFull g, HasFDerivAt (realizeK i τ a)
    (∑ k, realizeK i τ (δ k a) z • fderiv ℂ (realizeK i τ (x k)) z) z

private theorem tracks_coord (hS : Setting i τ ρ)
    {δ : Fin g → Derivation L (thetaFunctionField hM ρ) (thetaFunctionField hM ρ)}
    {x : Fin g → thetaFunctionField hM ρ}
    (hδx : ∀ k l, δ k (x l) = if l = k then 1 else 0) (l : Fin g) : Tracks i τ δ x (x l) := by
  filter_upwards [realizeK_algebraMap (hM := hM) hS (1 : L),
    realizeK_algebraMap (hM := hM) hS (0 : L), realizeK_differentiableAt hS (x l)]
    with z hz1 hz0 hd
  simp only [map_one, map_zero] at hz1 hz0
  have hterm : ∀ k, realizeK i τ (δ k (x l)) z • fderiv ℂ (realizeK i τ (x k)) z =
      if l = k then fderiv ℂ (realizeK i τ (x k)) z else 0 := by
    intro k
    rw [hδx k l]
    split_ifs <;> simp [hz1, hz0]
  simp_rw [hterm]
  simpa using hd.hasFDerivAt

private theorem tracks_algebraMap (hS : Setting i τ ρ)
    {δ : Fin g → Derivation L (thetaFunctionField hM ρ) (thetaFunctionField hM ρ)}
    {x : Fin g → thetaFunctionField hM ρ} (l : L) :
    Tracks i τ δ x (algebraMap L (thetaFunctionField hM ρ) l) := by
  filter_upwards [realizeK_algebraMap (hM := hM) hS (0 : L),
    openFull_nhds (realizeK_algebraMap (hM := hM) hS l)] with z hz0 hn
  simp only [map_zero] at hz0
  simp only [Derivation.map_algebraMap, hz0, zero_smul, Finset.sum_const_zero]
  exact (hasFDerivAt_const (i l) z).congr_of_eventuallyEq hn

private theorem tracks_add (hS : Setting i τ ρ)
    {δ : Fin g → Derivation L (thetaFunctionField hM ρ) (thetaFunctionField hM ρ)}
    {x : Fin g → thetaFunctionField hM ρ} {a b : thetaFunctionField hM ρ}
    (ha : Tracks i τ δ x a) (hb : Tracks i τ δ x b) : Tracks i τ δ x (a + b) := by
  filter_upwards [ha, hb, openFull_nhds (realizeK_add hS a b),
    Filter.eventually_all.2 fun k => realizeK_add hS (δ k a) (δ k b)] with z hza hzb hn hk
  have h := (hza.add hzb).congr_of_eventuallyEq hn
  convert h using 1
  simp only [map_add, hk, add_smul, Finset.sum_add_distrib]

private theorem tracks_mul (hS : Setting i τ ρ)
    {δ : Fin g → Derivation L (thetaFunctionField hM ρ) (thetaFunctionField hM ρ)}
    {x : Fin g → thetaFunctionField hM ρ} {a b : thetaFunctionField hM ρ}
    (ha : Tracks i τ δ x a) (hb : Tracks i τ δ x b) : Tracks i τ δ x (a * b) := by
  have hk : ∀ᶠ z in openFull g, ∀ k, realizeK i τ (δ k (a * b)) z =
      realizeK i τ a z * realizeK i τ (δ k b) z + realizeK i τ b z * realizeK i τ (δ k a) z := by
    refine Filter.eventually_all.2 fun k => ?_
    filter_upwards [realizeK_add hS (a * δ k b) (b * δ k a), realizeK_mul hS a (δ k b),
      realizeK_mul hS b (δ k a)] with z h1 h2 h3
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, h1, h2, h3]
  filter_upwards [ha, hb, openFull_nhds (realizeK_mul hS a b), hk] with z hza hzb hn hk
  have h := (hza.mul hzb).congr_of_eventuallyEq hn
  convert h using 1
  simp only [hk, add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]

private theorem tracks_inv (hS : Setting i τ ρ)
    {δ : Fin g → Derivation L (thetaFunctionField hM ρ) (thetaFunctionField hM ρ)}
    {x : Fin g → thetaFunctionField hM ρ} {a : thetaFunctionField hM ρ}
    (ha : Tracks i τ δ x a) : Tracks i τ δ x a⁻¹ := by
  by_cases ha0 : a = 0
  · subst ha0
    have h := tracks_algebraMap (δ := δ) (x := x) hS (0 : L)
    rw [map_zero] at h
    rwa [inv_zero]
  have hk : ∀ᶠ z in openFull g, ∀ k, realizeK i τ (δ k a⁻¹) z =
      -((realizeK i τ a z)⁻¹ ^ 2 * realizeK i τ (δ k a) z) := by
    refine Filter.eventually_all.2 fun k => ?_
    filter_upwards [realizeK_neg hS (a⁻¹ ^ 2 * δ k a), realizeK_mul hS (a⁻¹ ^ 2) (δ k a),
      realizeK_pow hS a⁻¹ 2, realizeK_inv hS a] with z h1 h2 h3 h4
    rw [Derivation.leibniz_inv, smul_eq_mul, neg_mul, h1, h2, h3, h4]
  filter_upwards [ha, realizeK_ne_zero hS ha0, openFull_nhds (realizeK_inv hS a), hk]
    with z hza hne hn hk
  have h := ((hasFDerivAt_inv hne).comp z hza).congr_of_eventuallyEq hn
  convert h using 1
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, hk, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem tracks_of_root (hS : Setting i τ ρ)
    {δ : Fin g → Derivation L (thetaFunctionField hM ρ) (thetaFunctionField hM ρ)}
    {x : Fin g → thetaFunctionField hM ρ} {a : thetaFunctionField hM ρ}
    (q : Polynomial (thetaFunctionField hM ρ)) (hq : ∀ n, Tracks i τ δ x (q.coeff n))
    (h0 : q.eval a = 0) (h1 : q.derivative.eval a ≠ 0) : Tracks i τ δ x a := by
  classical
  set s := Finset.range (q.natDegree + 1) with hs
  have hev : q.eval a = ∑ n ∈ s, q.coeff n * a ^ n := Polynomial.eval_eq_sum_range a
  have hder : q.derivative.eval a =
      ∑ n ∈ s, q.coeff n * (n : thetaFunctionField hM ρ) * a ^ (n - 1) := by
    rw [Polynomial.derivative_eval, Polynomial.sum_over_range]
    intro n
    simp
  set D := ∑ n ∈ s, q.coeff n * (n : thetaFunctionField hM ρ) * a ^ (n - 1) with hDdef
  have hD : D ≠ 0 := by rwa [hder] at h1
  set u : Fin g → thetaFunctionField hM ρ := fun k => ∑ n ∈ s, a ^ n * δ k (q.coeff n)
    with hudef
  have hδa : ∀ k, δ k a = -u k * D⁻¹ := by
    intro k
    have h := congrArg (δ k) h0
    rw [hev, map_sum, map_zero] at h
    have hterm : ∀ n ∈ s, δ k (q.coeff n * a ^ n) = a ^ n * δ k (q.coeff n) +
        q.coeff n * (n : thetaFunctionField hM ρ) * a ^ (n - 1) * δ k a := by
      intro n _
      rw [Derivation.leibniz, Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul] at h
    rw [← div_eq_mul_inv, eq_div_iff hD]
    simp only [hudef]
    linear_combination h
  have e1 : ∀ᶠ w in openFull g,
      (∑ n ∈ s, realizeK i τ (q.coeff n) w * realizeK i τ a w ^ n) = 0 := by
    filter_upwards [realizeK_algebraMap (hM := hM) hS 0, realizeK_sum hS s (fun n => q.coeff n * a ^ n),
      (eventually_all_finset s).2 fun n _ => realizeK_mul hS (q.coeff n) (a ^ n),
      (eventually_all_finset s).2 fun n _ => realizeK_pow hS a n] with w hw0 hwsum hwmul hwpow
    simp only [map_zero] at hw0
    rw [← h0, hev, hwsum] at hw0
    rw [← hw0]
    exact Finset.sum_congr rfl fun n hn => by rw [hwmul n hn, hwpow n hn]
  have e1' := openFull_nhds e1
  have eD : ∀ᶠ w in openFull g, realizeK i τ D w =
      ∑ n ∈ s, realizeK i τ (q.coeff n) w * (n : ℂ) * realizeK i τ a w ^ (n - 1) := by
    filter_upwards [realizeK_sum hS s (fun n => q.coeff n * (n : thetaFunctionField hM ρ) * a ^ (n - 1)),
      (eventually_all_finset s).2 fun n _ => realizeK_mul hS (q.coeff n * (n : thetaFunctionField hM ρ)) (a ^ (n - 1)),
      (eventually_all_finset s).2 fun n _ => realizeK_mul hS (q.coeff n) (n : thetaFunctionField hM ρ),
      (eventually_all_finset s).2 fun n _ => realizeK_algebraMap (hM := hM) hS (n : L),
      (eventually_all_finset s).2 fun n _ => realizeK_pow hS a (n - 1)] with w hsum hm1 hm2 hc hp
    rw [hDdef, hsum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' := hc n hn
    rw [map_natCast, map_natCast] at hn'
    rw [hm1 n hn, hm2 n hn, hn', hp n hn]
  have eu : ∀ᶠ w in openFull g, ∀ k, realizeK i τ (u k) w =
      ∑ n ∈ s, realizeK i τ a w ^ n * realizeK i τ (δ k (q.coeff n)) w := by
    refine eventually_all.2 fun k => ?_
    filter_upwards [realizeK_sum hS s (fun n => a ^ n * δ k (q.coeff n)),
      (eventually_all_finset s).2 fun n _ => realizeK_mul hS (a ^ n) (δ k (q.coeff n)),
      (eventually_all_finset s).2 fun n _ => realizeK_pow hS a n] with w hsum hm hp
    rw [hudef]
    simp only
    rw [hsum]
    exact Finset.sum_congr rfl fun n hn => by rw [hm n hn, hp n hn]
  have eδ : ∀ᶠ w in openFull g, ∀ k,
      realizeK i τ (δ k a) w = -realizeK i τ (u k) w * (realizeK i τ D w)⁻¹ := by
    refine eventually_all.2 fun k => ?_
    filter_upwards [realizeK_mul hS (-u k) D⁻¹, realizeK_neg hS (u k), realizeK_inv hS D]
      with w hm hn hi
    rw [hδa k, hm, hn, hi]
  filter_upwards [e1', eD, eu, eδ, realizeK_ne_zero hS hD, realizeK_differentiableAt hS a,
    (eventually_all_finset s).2 fun n _ => hq n] with z hz0 hzD hzu hzδ hzne hzd hzq
  set dX : Fin g → (Fin g → ℂ) →L[ℂ] ℂ := fun k => fderiv ℂ (realizeK i τ (x k)) z with hdX
  set da := fderiv ℂ (realizeK i τ a) z with hda
  have hderiv : HasFDerivAt (fun w => ∑ n ∈ s, realizeK i τ (q.coeff n) w * realizeK i τ a w ^ n)
      (∑ n ∈ s, (realizeK i τ (q.coeff n) z • ((n • realizeK i τ a z ^ (n - 1)) • da) +
        realizeK i τ a z ^ n • ∑ k, realizeK i τ (δ k (q.coeff n)) z • dX k)) z := by
    refine HasFDerivAt.fun_sum fun n hn => ?_
    exact (hzq n hn).mul (hzd.hasFDerivAt.pow n)
  have hzero : HasFDerivAt (fun w => ∑ n ∈ s, realizeK i τ (q.coeff n) w * realizeK i τ a w ^ n)
      (0 : (Fin g → ℂ) →L[ℂ] ℂ) z :=
    (hasFDerivAt_const (0 : ℂ) z).congr_of_eventuallyEq hz0
  have hf' := hderiv.unique hzero
  have hgoal : (∑ k, realizeK i τ (δ k a) z • dX k) = da := by
    ext v
    have hv := congrArg (fun f : (Fin g → ℂ) →L[ℂ] ℂ => f v) hf'
    simp only [FunLike.coe_sum, FunLike.coe_add,
      FunLike.coe_smul, FunLike.coe_zero, Finset.sum_apply,
      Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, nsmul_eq_mul] at hv
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, hzδ, hzu, hzD]
    rw [hzD] at hzne
    set D' := ∑ n ∈ s, realizeK i τ (q.coeff n) z * (n : ℂ) * realizeK i τ a z ^ (n - 1)
    have hW : (∑ k, -(∑ n ∈ s, realizeK i τ a z ^ n * realizeK i τ (δ k (q.coeff n)) z) * D'⁻¹ *
        dX k v) = -(∑ n ∈ s, realizeK i τ a z ^ n *
          ∑ k, realizeK i τ (δ k (q.coeff n)) z * dX k v) * D'⁻¹ := by
      simp only [Finset.mul_sum, Finset.sum_mul, neg_mul, Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      refine congrArg _ (Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => ?_)
      ring
    have hV : D' * da v + ∑ n ∈ s, realizeK i τ a z ^ n *
        ∑ k, realizeK i τ (δ k (q.coeff n)) z * dX k v = 0 := by
      rw [← hv, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      ring
    rw [hW]
    field_simp
    linear_combination -hV
  rw [hgoal]
  exact hzd.hasFDerivAt

private theorem tracks_all [CharZero L] (hS : Setting i τ ρ)
    {δ : Fin g → Derivation L (thetaFunctionField hM ρ) (thetaFunctionField hM ρ)}
    {x : Fin g → thetaFunctionField hM ρ}
    (hδx : ∀ k l, δ k (x l) = if l = k then 1 else 0) (hx : IsTranscendenceBasis L x)
    (a : thetaFunctionField hM ρ) : Tracks i τ δ x a := by
  set E := IntermediateField.adjoin L (Set.range x)
  have hE : ∀ e ∈ E, Tracks i τ δ x e := by
    intro e he
    induction he using IntermediateField.adjoin_induction with
    | mem y hy =>
      obtain ⟨l, rfl⟩ := hy
      exact tracks_coord hS hδx l
    | algebraMap l => exact tracks_algebraMap hS l
    | add y z _ _ hy hz => exact tracks_add hS hy hz
    | inv y _ hy => exact tracks_inv hS hy
    | mul y z _ _ hy hz => exact tracks_mul hS hy hz
  have : Algebra.IsAlgebraic E (thetaFunctionField hM ρ) := hx.isAlgebraic_field
  have : CharZero (thetaFunctionField hM ρ) :=
    charZero_of_injective_algebraMap (algebraMap L (thetaFunctionField hM ρ)).injective
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  have : Algebra.IsSeparable E (thetaFunctionField hM ρ) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have hsep : (minpoly E a).Separable := Algebra.IsSeparable.isSeparable E a
  refine tracks_of_root hS ((minpoly E a).map (algebraMap E _)) (fun n => ?_) ?_ ?_
  · rw [Polynomial.coeff_map]
    exact hE _ (minpoly E a |>.coeff n).2
  · rw [Polynomial.eval_map, ← Polynomial.aeval_def]
    exact minpoly.aeval E a
  · rw [Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hsep.aeval_derivative_ne_zero (minpoly.aeval E a)

end Analytic

theorem realizeWedgeOf_holds : RealizeWedgeOf := by
  intro hAn hDen g M hM τ hτ L _ i F _ _ ρ hρ m r
  have hS : Setting i τ ρ := ⟨hρ, fun c => differentiableOn_univ.1 (hAn g M τ hτ c).differentiableOn,
    fun Q hQ => hDen g M τ hτ L i Q hQ⟩
  have : CharZero L := RingHom.charZero i
  obtain ⟨δ, hδx, hδ⟩ := exists_partials (fun j => (m.coord j : thetaFunctionField hM ρ))
    m.isTranscendenceBasis
  set A : Matrix (Fin g) (Fin g) (thetaFunctionField hM ρ) := Matrix.of fun j k => δ k (r j) with hA
  have hc : (m.coeff : thetaFunctionField hM ρ) ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  refine ⟨A.det / (m.coeff : thetaFunctionField hM ρ), wedge_eq m δ hδ r, ?_⟩
  apply ae_of_openFull
  have hT : ∀ᶠ z in openFull g, ∀ j, HasFDerivAt (realizeK i τ (r j))
      (∑ k, realizeK i τ (δ k (r j)) z •
        fderiv ℂ (realizeK i τ (m.coord k : thetaFunctionField hM ρ)) z) z :=
    eventually_all.2 fun j => tracks_all hS hδx m.isTranscendenceBasis (r j)
  filter_upwards [hT, realizeK_det hS A,
    realizeK_mul hS (A.det / (m.coeff : thetaFunctionField hM ρ)) (m.coeff : _)]
    with z hz hdet hmul
  rw [div_mul_cancel₀ _ hc] at hmul
  have hmat : (Matrix.of fun j k : Fin g => fderiv ℂ (realizeK i τ (r j)) z (Pi.single k 1)) =
      (Matrix.of fun j k => realizeK i τ (A j k) z) *
        (Matrix.of fun j k : Fin g =>
          fderiv ℂ (realizeK i τ (m.coord j : thetaFunctionField hM ρ)) z (Pi.single k 1)) := by
    ext j k
    simp only [Matrix.of_apply]
    rw [(hz j).fderiv]
    simp [Matrix.mul_apply, hA]
  change realizeK i τ (A.det / (m.coeff : thetaFunctionField hM ρ)) z *
      (realizeK i τ (m.coeff : thetaFunctionField hM ρ) z *
        (Matrix.of fun j k : Fin g =>
          fderiv ℂ (realizeK i τ (m.coord j : thetaFunctionField hM ρ)) z (Pi.single k 1)).det) =
      (Matrix.of fun j k : Fin g => fderiv ℂ (realizeK i τ (r j)) z (Pi.single k 1)).det
  rw [hmat, Matrix.det_mul, ← mul_assoc, ← hmul, hdet]

end AbcNumberFields.ThetaHeights
