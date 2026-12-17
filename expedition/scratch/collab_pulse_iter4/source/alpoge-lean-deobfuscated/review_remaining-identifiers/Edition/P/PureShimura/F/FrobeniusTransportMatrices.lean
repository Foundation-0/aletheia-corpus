/- Reading edition
Packages flat connection data on a chart and proves existence, uniqueness, composition and
first-order expansion of transport matrices between congruent ring maps, together with
their weight support and congruence to the identity.
-/

import P.PureShimura.F.FirstOrderTaylorEstimates
import P.PureShimura.F.FrobeniusChartTransportStatements
import P.PureShimura.W.WeightProjectorAndShiftMatrixAlgebra

set_option autoImplicit false
noncomputable section
namespace PureShimura2.IsPrimrecBoundedIndex
open Matrix Filter PureShimura2.LatticeModel PureShimura2.LatticeModel.TriBits
open Transfer4 (WeightedLieData)
variable {n l m m' m'' p : ℕ} {H : WeightedLieData n l} {μ : Fin l → ℤ} {Λ Λ' : FiniteGrowthAlgebra.AuxVar2 l} {R R' R'' A A' : Type} [CommRing R] [CommRing R']
  [CommRing R''] [CommRing A] [CommRing A'] {a : LocalAlgebraicChart n m R} {b : LocalAlgebraicChart n m' R'} {I : Ideal A} {π : A} {x x' x'' : R →+* A}
  {Y Y' : SquareMatrix n A} {u : Fin m → A}

variable (p H Λ a) in
structure FlatConnectionData : Prop where
  pad : TorsionApproximation p R
  intervalProjection2 : EtaleIdentityChart p a.t
  dt : ∀ i j, a.d i (a.t j) = if i = j then 1 else 0
  sub : ∀ i c, a.A i c ≠ 0 → H.wt c ∈ Λ
  hgIntegrable : ∀ i j c, a.d i (a.A j c) - a.d j (a.A i c) = (ad H.L R (a.A i) *ᵥ a.A j) c
theorem withinBounds_zero (h : a.withinBounds p H μ Λ) : FlatConnectionData p H Λ a := ⟨h.pad.1, h.intervalProjection2, h.dt, h.sub, h.hgIntegrable⟩
theorem ad_sum_smul_map (c : Fin m → A) : ad H.L A (∑ j, c j • fun r => x (a.A j r)) = ∑ j, c j • (ad H.L R (a.A j)).map x := by
  simp only [L.ad_sum, L.ad_smul, ← ad_map_ringHom]; rfl
theorem transport_map (f : A →+* A') {I' : Ideal A'} (l : I ≤ I'.comap f) (h : IsPrimrecBoundedIndex H a I x x' Y) :
    IsPrimrecBoundedIndex H a I' (f.comp x) (f.comp x') (Y.map f) := ⟨fun r => by simpa using l (h.1 r), h.2.elim fun q h =>
  ⟨f ∘ q, fun J => by simpa using congrArg f (h.1 J), fun k => (h.2 k).mono fun N t i j => by
    simpa [Matrix.sum_apply] using Ideal.le_comap_pow f k (Ideal.pow_right_mono l k (t i j))⟩⟩
theorem connection_trans {c : LocalAlgebraicChart n m'' R''} {d : right2 A} {y z} (h : isGaugeCompatible H a b d x y Y) (k : isGaugeCompatible H b c d y z Y') :
    isGaugeCompatible H a c d x z (Y' * Y) := by
  rw [isGaugeCompatible, natSmulCancels.map_mul_leibniz, ← mul_assoc, ← k, add_mul, mul_assoc Y' _ Y, ← h, mul_add, add_assoc, mul_assoc]
theorem frobenius_congr_mod_p {φ : A →+* A} {ψ : R →+* R} (h : Lift p φ) (k : Lift p ψ) : AsympMonotone (.span {(p : A)}) (x.comp ψ) (φ.comp x) :=
  fun f => by simpa using sub_mem (h (x f)) (Ideal.mem_span_singleton.2
    (by simpa using map_dvd x (Ideal.mem_span_singleton.1 (k f))) : x (ψ f) - x f ^ p ∈ _)
theorem span_le_comap (f : A →+* A') : Ideal.span {(p : A)} ≤ (Ideal.span {(p : A')}).comap f :=
  (Ideal.span_singleton_le_iff_mem _).2 (by simp)
theorem isChartPlace_span_p (hp : p.Prime) (o : p ≠ 2) (h : TorsionApproximation p A) : isChartPlace p (.span {(p : A)}) (p : A) := by
  have := h.2
  obtain ⟨q, hq⟩ := posDef_succ_smul_sub_of_form_le hp (Ideal.mem_span_singleton_self (p : A)) o
  exact ⟨h.1, h.1, h.2, Ideal.mem_span_singleton_self _, Ideal.mem_span_singleton_self _, q, fun j => (hq j).1,
    fun j => Ideal.mem_span_singleton.2 ((dvd_pow_self _ (by omega)).trans (hq _).2), fun k =>
      (eventually_ge_atTop (2 * k)).mono fun j l => by
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact (pow_dvd_pow _ (by omega)).trans (hq j).2⟩
def orbitPoint (hp : p.Prime) (h : isChartPlace p I π) : AdicSummationData A :=
  have := h.2.2.1
  toAdicSetup hp h.2.2.2.1 h.1 h.2.1 h.2.2.2.2.2.choose_spec.1 h.2.2.2.2.2.choose_spec.2.2
namespace FlatConnectionData
variable (o : FlatConnectionData p H Λ a)
include o
theorem chain_of_normal [IsHausdorff I A] (pIdeal : (p : A) ∈ I) (δ : right2 A) (f : R) : δ (x f) = ∑ j, δ (x (a.t j)) * x (a.d j f) :=
  o.intervalProjection2.chain_of_normal pIdeal (δ := δ.toLinearMap.toAddMonoidHom.comp x) (fun f g => (congrArg δ (map_mul x f g)).trans (δ.leibniz _ _)) o.dt f
def adjointConnection : natSmulCancels R (Fin n) m where
  d := a.d
  B i := ad H.L R (a.A i)
  stabilizer_proj_eq_of_cond_indep i j f := have := o.pad.2
    sub_eq_zero.1 ((o.chain_of_normal (x := .id R) (Ideal.mem_span_singleton_self _) ⁅a.d i, a.d j⁆ f).trans (by
      simp [Derivation.commutator_apply, o.dt, apply_ite (a.d _)]))
  hgIntegrable i j := by
    have e : ∀ i j, (ad H.L R (a.A j)).map (a.d i) = ad H.L R (a.d i ∘ a.A j) := fun i j => by
      ext; simp [ad_apply_eq_sum, mul_comm]
    rw [e, e, add_comm _ (ad H.L R (a.A i) * _), ← sub_eq_sub_iff_add_eq_add, ← L.ad_sub, ← L.ad_bracket_eq_commutator]
    exact congrArg _ (funext (o.hgIntegrable i j))
theorem jets_eq : ∀ w, LatticeModel.jets H a w = o.adjointConnection.jets w
  | [] => rfl
  | i :: w => by rw [LatticeModel.jets, jets_eq w]; rfl
theorem map_derivation_compat [IsHausdorff I A] (pIdeal : (p : A) ∈ I) {η : R' →+* R} {Γ : SquareMatrix n R}
    (h : ∀ i, isGaugeCompatible H a b (a.d i) (.id R) η Γ) (d : right2 A) : isGaugeCompatible H a b d x (x.comp η) (Γ.map x) := by
  simp only [isGaugeCompatible, ad_sum_smul_map, RingHom.id_apply, o.dt, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, RingHom.coe_id, Matrix.map_id] at h ⊢
  rw [show (Γ.map x).map d = ∑ j, d (x (a.t j)) • (Γ.map (a.d j)).map x by
    ext i j; simpa [Matrix.sum_apply] using o.chain_of_normal pIdeal d _, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [mul_smul_comm, ← smul_add, ← Matrix.map_mul, ← Matrix.map_add _ (map_add x), h, RingHom.comp_apply,
    o.chain_of_normal pIdeal d (η _), Finset.sum_smul]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.map_mul, ← smul_mul_assoc]
  congr 1; ext i j; simp [Matrix.sum_apply, Finset.mul_sum, mul_assoc]
theorem isAut_unipotent_real (F : AdicSummationData A) : isLatticeAutomorphism H Λ (o.adjointConnection.Y F x u) := by
  have j : ∀ w, SubFamily H Λ (o.adjointConnection.jets w) := fun w => by
    induction w with
    | nil => exact isLatticeAutomorphism_one.2
    | cons i w ih => exact SubFamily.add (fun r s e => ih r s fun z => e ((congrArg (a.d i) z).trans (map_zero _)))
                      (ih.mul (IsIrreducibleClosed.ad (o.sub i)) fun _ s _ t => add_mem s t)
  have s : ∀ (B : Type) [CommRing B] (M : SquareMatrix n B) k, ∑ l, M l k • intMatrixCast3 (H.L.c l) = ad H.L B (M *ᵥ Pi.single k 1) :=
    fun B _ M k => by simp [ad]
  refine ⟨⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse ((o.adjointConnection.spliceComm o.dt (-u)).2.symm.trans
    (by rw [add_neg_cancel, natSmulCancels.zero_eq_cell]))), fun v => ?_⟩, fun r c e =>
    by_contra fun z => e ((o.adjointConnection.Y_apply F x u r c).trans ((congrArg (F.S u) (funext fun J => (congrArg x
      (by_contra fun t => z (j _ r c t))).trans (map_zero x))).trans (map_zero _)))⟩
  have := o.adjointConnection.taylorMatrix_conj_basis F x u H.L.c fun i k => by
    rw [s, ← show ad H.L R (Pi.single k 1) = intMatrixCast3 (H.L.c k) by simp [ad, Pi.single_apply]]; exact (L.ad_bracket_eq_commutator _ _).symm
  simp only [s] at this
  conv_rhs => rw [pi_eq_sum_univ' v, mulVec_sum, L.ad_sum, Finset.sum_mul]
  simp only [mulVec_smul, L.ad_smul, smul_mul_assoc, ← this]
  simp only [ad, Finset.mul_sum, mul_smul_comm]
variable (hp : p.Prime) (h : isChartPlace p I π)
include hp h
theorem change_support_weight_bound (hFinMod : AsympMonotone I x x') (hu : ∀ i, x' (a.t i) = x (a.t i) + π * u i) :
    o.adjointConnection.hasActiveRole (orbitPoint hp h) x u = x' ∧ ∀ Y, IsPrimrecBoundedIndex H a I x x' Y ↔ Y = o.adjointConnection.Y (orbitPoint hp h) x u := by
  have := h.2.2.1
  have q : ∀ J, (∏ i, (J i).factorial) • ((orbitPoint hp h).co J * AdicSummationData.normExponent u J) = ∏ i, (x' (a.t i) - x (a.t i)) ^ J i := fun J => by
    rw [← smul_mul_assoc, AdicSummationData.factorial_smul_dividedCoeff, ← Finset.prod_pow_eq_pow_sum, AdicSummationData.normExponent, ← Finset.prod_mul_distrib]
    simp only [hu, add_sub_cancel_left, mul_pow]; rfl
  have t : ∀ k, ∀ᶠ N in atTop, FiniteGrowthAlgebra.EntrywiseCongrMod (I ^ k) (o.adjointConnection.Y (orbitPoint hp h) x u) (∑ J ∈ Fintype.piFinset fun _ => Finset.range N,
      ((orbitPoint hp h).co J * AdicSummationData.normExponent u J) • (LatticeModel.jets H a (generated_app J)).map x) := fun k => eventually_all.2 fun i => eventually_all.2 fun j =>
    ((tendsto_atTop_finset_of_monotone (fun _ _ l => Fintype.piFinset_subset _ _ fun _ => Finset.range_mono l) fun J =>
      ⟨∑ i, J i + 1, Fintype.mem_piFinset.2 fun i => Finset.mem_range_succ_iff.2
        (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i))⟩).eventually
      ((orbitPoint hp h).sum_converges u (fun J => x (o.adjointConnection.jets (generated_app J) i j)) k)).mono fun N e => by
        simpa only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply, natSmulCancels.Y_apply, o.jets_eq, smul_eq_mul,
          mul_assoc] using! e
  refine ⟨o.intervalProjection2.ext h.2.2.2.1 (fun f => by
    simpa using sub_mem (I.mem_of_dvd ((o.adjointConnection.pi_dvd_taylor_sub (orbitPoint hp h) x u).1 f) h.2.2.2.2.1) (hFinMod f))
    fun i => (o.adjointConnection.taylorHom_coordinate _ x u o.dt i).trans (hu i).symm, fun Y => ⟨fun ⟨_, q', e, s⟩ => ?_, fun e => e ▸ ⟨hFinMod, _, q, t⟩⟩⟩
  obtain rfl : q' = _ := funext fun J => (orbitPoint hp h).nsmul_cancel (Finset.prod_ne_zero_iff.2 fun i _ => (J i).factorial_ne_zero)
    ((e J).trans (q J).symm)
  exact Matrix.ext fun i j => sub_eq_zero.1 (eq_zero_of_mem_all_pow (I := I) fun k => ((s k).and (t k)).exists.elim fun N c =>
    (congrArg (· ∈ I ^ k) (sub_sub_sub_cancel_right _ _ _)).mp (sub_mem (c.1 i j) (c.2 i j)))
theorem exists_unique_coords (hFinMod : AsympMonotone (.span {π}) x x') : ∃ u, (∀ i, x' (a.t i) = x (a.t i) + π * u i) ∧
    o.adjointConnection.hasActiveRole (orbitPoint hp h) x u = x' ∧ ∀ Y, IsPrimrecBoundedIndex H a I x x' Y ↔ Y = o.adjointConnection.Y (orbitPoint hp h) x u := by
  choose u hu using fun i => Ideal.mem_span_singleton.1 (hFinMod (a.t i))
  exact ⟨u, fun i => eq_add_of_sub_eq' (hu i), o.change_support_weight_bound hp h (fun f => (Ideal.span_singleton_le_iff_mem _).2 h.2.2.2.2.1 (hFinMod f))
    fun i => eq_add_of_sub_eq' (hu i)⟩
variable (hFinMod : AsympMonotone (.span {π}) x x')
include hFinMod
theorem exists_unique_transport : ∃! Y, IsPrimrecBoundedIndex H a I x x' Y := (o.exists_unique_coords hp h hFinMod).elim fun _ k => ⟨_, (k.2.2 _).2 rfl, fun _ => (k.2.2 _).1⟩
variable (t : IsPrimrecBoundedIndex H a I x x' Y)
include t
theorem transport_weight_and_congr : isLatticeAutomorphism H Λ Y ∧ ∀ i j, π ∣ (Y - 1) i j := (o.exists_unique_coords hp h hFinMod).elim fun u k => (k.2.2 _).1 t ▸
  ⟨o.isAut_unipotent_real _, (o.adjointConnection.pi_dvd_taylor_sub (orbitPoint hp h) x u).2⟩
theorem transport_trans (md' : AsympMonotone (.span {π}) x' x'') (t' : IsPrimrecBoundedIndex H a I x' x'' Y') : IsPrimrecBoundedIndex H a I x x'' (Y' * Y) := by
  obtain ⟨u, a1, rfl, a2⟩ := o.exists_unique_coords hp h hFinMod
  obtain ⟨v, b1, -, b2⟩ := o.exists_unique_coords hp h md'
  refine ((o.change_support_weight_bound hp h (u := u + v) (fun f => by simpa using add_mem (t'.1 f) (t.1 f)) fun i => ?_).2 _).2 ?_
  · rw [b1, a1, Pi.add_apply, mul_add, add_assoc]
  · rw [(a2 _).1 t, (b2 _).1 t', (o.adjointConnection.spliceComm o.dt v).2]
theorem transport_comm_gauge (o' : FlatConnectionData p H Λ' b) {η : R' →+* R} {Γ : SquareMatrix n R} (fl : ∀ i, isGaugeCompatible H a b (a.d i) (.id R) η Γ)
    (t' : IsPrimrecBoundedIndex H b I (x.comp η) (x'.comp η) Y') : Y' * Γ.map x = Γ.map x' * Y := by
  obtain ⟨v, b1, -, b2⟩ := o'.exists_unique_coords hp h (x := x.comp η) (x' := x'.comp η) fun f => hFinMod (η f)
  obtain ⟨u, -, rfl, a2⟩ := o.exists_unique_coords hp h hFinMod
  have := o.pad.2
  rw [(a2 _).1 t, (b2 _).1 t']
  exact (o.adjointConnection.exists_aux_bound_of_ack_estimates o'.adjointConnection η (fun k => η (b.t k)) (fun i => o'.chain_of_normal (Ideal.mem_span_singleton_self _) (a.d i))
    (fun i => by simpa [isGaugeCompatible, ad_sum_smul_map, o.dt] using! fl i) b1).2
theorem connection_of_derivation_kills {d : right2 A} (c : d π = 0) (l : ∀ k, ∀ z ∈ I ^ k, d z ∈ I ^ k) : isGaugeCompatible H a a d x x' Y := by
  obtain ⟨u, a1, rfl, a2⟩ := o.exists_unique_coords hp h hFinMod
  have := h.2.2.1
  rw [isGaugeCompatible, (a2 _).1 t, (o.adjointConnection.derivation_taylorHom_and_matrix ⟨c, l⟩ (o.chain_of_normal h.2.2.2.1 d)).2, ad_sum_smul_map, ad_sum_smul_map]
  simp only [a1, map_add, d.leibniz, c, smul_zero, add_zero]
  exact sub_add_cancel _ _
theorem transport_first_order {𝔟 : Ideal A} {k : ℕ} (l : I ^ k ≤ 𝔟) (hu : ∀ i, x' (a.t i) = x (a.t i) + π * u i)
    (s : ∀ i j, ∀ r ∈ I, r * (u i * u j) ∈ 𝔟) : (∀ f, ∃ e ∈ 𝔟, x' f = x f + π * (∑ j, u j * x (a.d j f) + e)) ∧
      ∃ e : SquareMatrix n A, (∀ i j, e i j ∈ 𝔟) ∧ Y = 1 + π • (ad H.L A (∑ j, u j • fun r => x (a.A j r)) + e) := by
  obtain ⟨rfl, a2⟩ := o.change_support_weight_bound hp h t.1 hu
  rw [(a2 _).1 t, ad_sum_smul_map]
  exact o.adjointConnection.taylor_first_order (orbitPoint hp h) x u l fun i j K r e =>
    s i j r ((orbitPoint hp h).coefficient_mem_of_pi_mem h.2.2.2.2.1 h.2.2.2.2.2.choose_spec.2.1 i j K r e)
end FlatConnectionData
theorem derivation_preserves_pow_span (d : right2 A) (k : ℕ) : ∀ z ∈ Ideal.span {(p : A)} ^ k, d z ∈ Ideal.span {(p : A)} ^ k := by
  simp only [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  rintro _ ⟨z, rfl⟩
  exact ⟨d z, by rw [← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]⟩
theorem low (h : ∀ i j, π ∣ (Y - 1) i j) (i j : Fin n) (l : H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ) : π ∣ Y i j := by
  simpa [one_apply_ne (ne_of_apply_ne (H.wt · ⬝ᵥ μ) l.ne)] using h i j

theorem hasActiveRole : UniqueFrobeniusLift := fun _ _ H s => (curve_point_gives_solution s).imp fun c g => ⟨g.1, fun Λ p μ hp l w m R _ a ok A _ I π x x' h hFinMod => by
  have o := withinBounds_zero ok
  refine ⟨o.exists_unique_transport hp h hFinMod, fun Y t => ?_⟩
  obtain ⟨b1, b2⟩ := o.transport_weight_and_congr hp h hFinMod t
  have := h.2.2.1
  exact ⟨b1, fun i j => Ideal.mem_span_singleton.2 (b2 i j), fun e => ((g.2 p μ hp l w).2 A I this h.2.2.2.1).exists_twisted_conjugate2 h.1
    (IsAdicComplete.le_jacobson_bot I h.2.2.2.1) b1 (low (e ▸ b2)), fun _ _ => o.transport_trans hp h hFinMod t⟩⟩
theorem exists_aux_bound_of_ack_estimates : TransportNaturalUnderChartMaps := fun _ _ _ _ => ⟨1, one_pos, fun _ _ _ hp _ _ _ _ _ _ ok _ _ _ _ _ _ _ _ _ hFlagData fl _ _ _ _ _ _ h hFinMod t =>
  (withinBounds_zero ok).transport_comm_gauge hp h hFinMod t (withinBounds_zero hFlagData) fl⟩
theorem flat_connection_self (h : a.withinBounds p H μ Λ) (i : Fin m) : isGaugeCompatible H a a (a.d i) (.id R) a.φ a.G := by
  simpa [isGaugeCompatible, h.dt] using h.flat i
theorem parameterFiber : factorization3 := fun _ _ H s => (curve_point_gives_solution s).imp fun c g => ⟨g.1, fun Λ p μ hp l w m R _ a ok A _ φ x pa hPaSpec => by
  have o := withinBounds_zero ok
  have h := isChartPlace_span_p hp (by have := (g.2 p μ hp l w).1; omega) pa
  have hFinMod := fun x : R →+* A => frobenius_congr_mod_p (x := x) hPaSpec ok.pad.2
  have := pa.2
  obtain ⟨Y, t, un⟩ := o.exists_unique_transport hp h (hFinMod x)
  refine ⟨⟨_, ⟨Y, t, rfl⟩, fun _ ⟨Y', t', e⟩ => un Y' t' ▸ e⟩, ?_⟩
  rintro _ ⟨Y, t, rfl⟩
  obtain ⟨b1, b2⟩ := o.transport_weight_and_congr hp h (hFinMod x) t
  obtain ⟨Y', c1, c2⟩ := ((g.2 p μ hp l w).2 A _ this h.2.2.2.1).exists_twisted_conjugate2 h.1 (IsAdicComplete.le_jacobson_bot _ h.2.2.2.1) b1 (low b2)
  obtain ⟨k, hKSpec, hMatrixFactor⟩ := ok.wn
  refine ⟨⟨_, bounded_mul4 c1 (map_ringHom2 hKSpec x), by rw [hMatrixFactor, Matrix.map_mul, pScaling_map, ← mul_assoc, c2, mul_assoc]⟩, fun d => connection_trans
    (o.map_derivation_compat h.2.2.2.1 (flat_connection_self ok) d) (o.connection_of_derivation_kills hp h (hFinMod x) t (d.map_natCast p) (derivation_preserves_pow_span d)), ?_⟩
  rintro x' _ Z ⟨Y₁, t₁, rfl⟩ z
  have hCompRelation : AsympMonotone _ (x.comp a.φ) (x'.comp a.φ) := fun f => z.1 (a.φ f)
  obtain ⟨Y₂, t₂, -⟩ := o.exists_unique_transport hp h hCompRelation
  have z' := transport_map φ (span_le_comap φ) z
  have t₃ := o.transport_trans hp h hCompRelation t₂ (hFinMod x') t₁
  rw [Intertwining2, mul_assoc, ← o.transport_comm_gauge hp h z.1 z o (flat_connection_self ok) t₂, ← mul_assoc, ← mul_assoc,
    (o.exists_unique_transport hp h t₃.1).unique t₃ (o.transport_trans hp h (hFinMod x) t z'.1 z')]⟩
theorem FlatConnectionData.existsUnique_lift4 (o : FlatConnectionData p H Λ a) (hp : p.Prime) (h : isChartPlace p I π) (G : TaggedIndex H μ A) (e : Fin m ≃ {c // H.wt c ⬝ᵥ μ = -1 ∧ H.wt c ∈ Λ})
    (he : IsUnit (of fun i j => a.A i (e j).1).det) (x : R →+* A) (Z : Vec2 n A) (lo : ActiveKeysBounded H μ Λ Z) :
    ∃! x', AsympMonotone (Ideal.span {π}) x x' ∧ ∃ Y, IsPrimrecBoundedIndex H a I x x' Y ∧ isWeightTriangular H μ (Y * ex H (π • Z)) := by
  have := h.2.2.1
  have j := IsAdicComplete.le_jacobson_bot I
  have hMemOfDvd : ∀ {r}, π ∣ r → r ∈ I := fun t => I.mem_of_dvd t h.2.2.2.2.1
  have mv : ∀ (J : Ideal A) (M : SquareMatrix n A) v i, (∀ r, M i r * v r ∈ J) → (M *ᵥ v) i ∈ J := fun J M v i t => by
    rw [mulVec, dotProduct]; exact sum_mem fun r _ => t r
  have hScaledZ : ActiveKeysBounded H μ Λ (π • Z) := fun i t => lo i (right_ne_zero_of_mul t)
  have h0 : ∀ i, G.h (e i).1 = 0 := fun i => by_contra fun t => by simpa [show H.wt _ = 0 from G.gradingElement_weight_zero _ t] using (e i).2.1
  have hFinMod : ∀ x u, AsympMonotone (.span {π}) x (o.adjointConnection.hasActiveRole (orbitPoint hp h) x u) := fun x u f =>
    Ideal.mem_span_singleton.2 ((o.adjointConnection.pi_dvd_taylor_sub (orbitPoint hp h) x u).1 f)
  have k := fun x u => ((o.change_support_weight_bound hp h (fun f => hMemOfDvd (Ideal.mem_span_singleton.1 (hFinMod x u f))) (o.adjointConnection.taylorHom_coordinate _ x u o.dt)).2 _).2 rfl
  have d : ∀ u i, π ∣ (o.adjointConnection.Y (orbitPoint hp h) x u *ᵥ (G.h + π • Z) - G.h) i := fun u i => by
    rw [show o.adjointConnection.Y (orbitPoint hp h) x u *ᵥ (G.h + π • Z) - G.h = (o.adjointConnection.Y (orbitPoint hp h) x u - 1) *ᵥ (G.h + π • Z) + π • Z by
      rw [sub_mulVec, one_mulVec]; abel]
    refine dvd_add ?_ ⟨Z i, rfl⟩
    rw [mulVec, dotProduct]
    refine Finset.dvd_sum fun r _ => Dvd.dvd.mul_right ?_ _
    exact (o.adjointConnection.pi_dvd_taylor_sub (orbitPoint hp h) x u).2 i r
  choose F hF using fun u i => d u (e i).1
  simp only [Pi.sub_apply, h0, sub_zero] at hF
  have q : ∀ u, isWeightTriangular H μ (o.adjointConnection.Y (orbitPoint hp h) x u * ex H (π • Z)) ↔ F u = 0 := fun u => by
    have b := bounded_mul4 (o.isAut_unipotent_real (x := x) (u := u) (orbitPoint hp h)) (G.exp_isLatticeAutomorphism hScaledZ)
    have v := fun i => (congrFun ((mulVec_mulVec _ _ _).symm.trans (congrArg _ (G.exp_mulVec_gradingElement hScaledZ))) _).trans (hF u i)
    refine ⟨fun t => funext fun i => h.2.1.1 ((v i).symm.trans ?_), fun t => G.isWeightTriangular_of_projector_kills b (G.isUnit_lift_of_isUnit_mod_jacobson j ?_) (funext fun i => ?_)⟩
    · simpa only [adjointProjector, mulVec_diagonal, (e i).2.1, if_true, one_mul, Pi.zero_apply, mul_zero] using congrFun (G.projector_mulVec_mulVec_h_eq_zero t) (e i).1
    · rw [Matrix.map_mul, G.map_ex, show Ideal.Quotient.mk I ∘ (π • Z) = 0 from funext fun i =>
        Ideal.Quotient.eq_zero_iff_mem.2 (hMemOfDvd ⟨_, rfl⟩), show (o.adjointConnection.Y (orbitPoint hp h) x u).map (Ideal.Quotient.mk I) =
          (1 : SquareMatrix _ A).map (Ideal.Quotient.mk I) from Matrix.ext fun r c => Ideal.Quotient.eq.2
            (hMemOfDvd ((o.adjointConnection.pi_dvd_taylor_sub (orbitPoint hp h) x u).2 r c))]
      simp [ex, L.ad_zero, liftToGenericFiber, SubmoduleModel]
    · rw [adjointProjector, mulVec_diagonal, Pi.zero_apply]
      split_ifs with c
      · refine mul_eq_zero_of_right _ (by_contra fun z => z ?_)
        obtain ⟨r, rfl⟩ : ∃ r, (e r).1 = i := ⟨e.symm ⟨i, c, SubFamily.modularAction (U := Λ) b.2 G.gradingElement_weight_zero (fun _ s _ t => by
          rwa [Set.mem_singleton_iff.1 t, add_zero]) i z⟩, by simp⟩
        rw [v, t, Pi.zero_apply, mul_zero]
      · exact zero_mul _
  obtain ⟨u, u1, hUSpec⟩ := existsUnique_root_of_unit_jacobian (I := I) F (L := ((of fun i j => a.A i (e j).1).map x)ᵀ)
    (by rw [det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact he.map x) fun N u z t i => by
      obtain ⟨-, E, e1, e2⟩ := o.transport_first_order hp h (hFinMod _ z) (k (o.adjointConnection.hasActiveRole (orbitPoint hp h) x u) z) (𝔟 := I ^ (N + 1)) le_rfl
        (o.adjointConnection.taylorHom_coordinate _ _ z o.dt) fun i j r s => by
          rw [pow_succ']; exact Ideal.mul_mem_mul s (Ideal.mul_mem_right _ _ (t i))
      have := hF (u + z) i
      rw [(o.adjointConnection.spliceComm o.dt z).2, ← mulVec_mulVec, e2, add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply, hF, Pi.smul_apply,
        smul_eq_mul, ← mul_add] at this
      rw [Pi.sub_apply, Pi.sub_apply, ← h.2.1.1 this, add_sub_cancel_left, add_mulVec, Pi.add_apply, add_sub_right_comm,
        ad_sum_smul_map, sum_mulVec, Finset.sum_apply, show (((of fun i j => a.A i (e j).1).map x)ᵀ *ᵥ z) i = ∑ r, x (a.A r (e i).1) * z r from rfl,
        ← Finset.sum_sub_distrib]
      refine add_mem (sum_mem fun r _ => ?_) (mv _ _ _ _ fun r => Ideal.mul_mem_right _ _ (e1 _ r))
      rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_comm _ (z r), ← mul_sub, pow_succ]
      refine Ideal.mul_mem_mul (t r) ?_
      rw [← ad_map_ringHom, eq_add_of_sub_eq (rfl : o.adjointConnection.Y (orbitPoint hp h) x u *ᵥ (G.h + π • Z) - G.h = _), mulVec_add, L.ad_mul_vec_antisymm _ G.h,
        G.ad_gradingElement, weightDiagonal2, Pi.add_apply, Pi.neg_apply, mulVec_diagonal, (e i).2.1, add_sub_assoc]
      exact add_mem (mv _ _ _ _ fun s => I.mul_mem_left _ (hMemOfDvd (d u s)))
        (by simpa using hMemOfDvd (Ideal.mem_span_singleton.1 (hFinMod x u (a.A r (e i).1))))
  refine ⟨_, ⟨hFinMod x u, _, k x u, (q u).2 u1⟩, fun x' ⟨b1, Y, b2, hMemIff⟩ => ?_⟩
  obtain ⟨v, -, rfl, hMemIff2⟩ := o.exists_unique_coords hp h b1
  rw [hUSpec v ((q v).1 ((hMemIff2 _).1 b2 ▸ hMemIff))]
theorem hgZero2 : HasInvariantPlacementSize := fun _ _ H s => (curve_point_gives_solution s).imp fun c g => ⟨g.1, fun Λ p μ hp l w m R _ a ok A _ I π x h =>
  have := h.2.2.1
  have G := (g.2 p μ hp l w).2 A I this h.2.2.2.1
  ⟨ok.hsCompat.elim fun e he => (withinBounds_zero ok).existsUnique_lift4 hp h G e he x, fun _ => G.exists_unique_exp_normal_form h.2.1 (IsAdicComplete.le_jacobson_bot I h.2.2.2.2.1)⟩⟩

end PureShimura2.IsPrimrecBoundedIndex
