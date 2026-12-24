/- Reading edition
Collects elementary lemmas about p-adic units, divisibility, saturated maps, mod-p étale
maps, chart morphisms, gauge relations, weight-lower-triangular matrices and rational
translations used throughout the reduction.
-/

import P.PureShimura.R.ReductionDataForFrobeniusAdmissibleGauges
import P.PureShimura.C.CoherentCongruenceAndChartCloseness
import P.PureShimura.F.FrobeniusTransportMatrices
import P.PureShimura.U.UnipotentGroupFromNilpotentExponentials

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer
open Matrix LatticeModel LatticeModel.K LatticeModel.A LatticeModel.TriBits Datum2
open Lie (isAutomorphismMatrix)
open Transfer4 (WeightedLieData)
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex Over PreservesIntegralityOnKernel)
open Ideal (mem_span_singleton)

section
variable {P : ∀ {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime], Environment D C p → ℕ → Prop}
  {Q : ∀ {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime], Environment D C p → Prop}
theorem of_forall_large_prime (h : ∀ D C p [Fact p.Prime] (e : Environment D C p), Top.IsVariableOrZero D → 3 < p → Q e) : forAllLargePrimeData fun e _ => Q e :=
  fun D C _ s => ⟨3, three_pos, fun p _ e _ l => h D C p e s l⟩
theorem forAllLargePrime_bind (h : forAllLargePrimeData P) (k : forAllLargePrimeData fun e _ => ∀ c, P e c → Q e) : forAllLargePrimeData fun e _ => Q e := fun D C g s =>
  let ⟨c, _, h⟩ := h D C g s
  let ⟨c', _, k⟩ := k D C g s
  ⟨c + c', by omega, fun p _ e u l => k p e u (by omega) c (h p e u (by omega))⟩
end
theorem abs_weight_dot_le_one2 (s : LatticeModel.TaggedSlotIndex) (i) : |s.H.wt i ⬝ᵥ s.μ| ≤ 1 := by
  have := s.hH.2.2 i
  have := (s.s.w i).2
  rw [abs_le]
  omega
theorem toE {P : ∀ {p : ℕ}, Loc p → ℕ → Prop} (h : ForAllPrimes P) : forAllLargePrimeData fun e c => P e.toLoc c := fun _ _ g _ =>
  (h g.toTaggedSlotIndex).imp fun _ h => ⟨h.1, fun p _ e u l => h.2 p e.toLoc (congrArg DominatesLogIterates.toTaggedSlotIndex u) l⟩
theorem toP {P : ∀ (_ : ℕ) {n l : ℕ}, WeightedLieData n l → (Fin l → ℤ) → FiniteGrowthAlgebra.AuxVar2 l → ℕ → Prop} (h : ForAllLargePrimes P) :
    ForAllPrimes fun {p} e c => P p e.H e.μ ⊤ c := fun s => (h _ _ s.H s.hH.1).imp fun c h => ⟨h.1, fun p e u l => by
  subst u
  exact h.2 ⊤ p e.μ e.v.hp.1 l (abs_weight_dot_le_one2 e.toTaggedSlotIndex)⟩

variable {p : ℕ}
theorem exists_rat_point_near (w : boundedFiberWitnesses) (e : Loc p) : IsPadicHenselRing p e.W := by
  obtain ⟨⟨-, h, m⟩, pa, -, -, -, ac, -⟩ := w.2 p e
  have m' : IsLocalRing.maximalIdeal e.W = pIdeal p e.W :=
    m.trans (congrArg (fun a => Ideal.span {a}) (Subtype.ext (e.hϖ.trans (map_natCast e.W.subtype p).symm)))
  refine ⟨e.v.hp.1, pa, m' ▸ IsLocalRing.maximalIdeal.isMaximal _, fun f hfMem d => ?_⟩
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (f.map (IsLocalRing.residue _)) (by rw [hfMem.degree_map]; exact d.ne')
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective a
  rw [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_hom, IsLocalRing.residue_eq_zero_iff, m'] at ha
  exact ⟨a, mem_span_singleton.1 ha⟩
theorem iota_injective2 (e : Loc p) : Function.Injective e.ι := fun _ _ h =>
  have := congrArg Subtype.val h
  Subtype.ext (Subtype.ext this)
theorem dvd_of_iota_dvd (e : Loc p) {a b : e.W} (h : e.ι a ∣ e.ι b) : a ∣ b := by
  obtain ⟨w, h⟩ := h
  have h' := congrArg Subtype.val h
  by_cases z : a.1 = 0
  · rw [show a = 0 from Subtype.ext z, map_zero, zero_mul, map_eq_zero_iff _ (iota_injective2 e)] at h
    exact h ▸ dvd_zero a
  refine ⟨⟨b.1 / a.1, ?_⟩, Subtype.ext (mul_div_cancel₀ _ z).symm⟩
  change ((b.1 / a.1 : e.K) : ℂ) ∈ e.w.V
  rw [Subfield.coe_div, show (b.1 : ℂ) = a.1 * w from h', mul_div_cancel_left₀ _ fun u => z (Subtype.ext u)]
  exact w.2

section
variable {R S A B W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing W] {m : ℕ} {U V V' T : degreeFactor2 p W m}
theorem eq_zero_of_dvd_all_pow (h : TorsionApproximation p A) {f : A} (k : ∀ i : ℕ, (p : A) ^ i ∣ f) : f = 0 := h.2.haus f fun i => SModEq.zero.2 (by
  rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, mem_span_singleton]; exact k i)
theorem isUnit_of_p_dvd_sub_unit (h : IsAdicComplete (pIdeal p A) A) {a b : A} (u : IsUnit a) (k : (p : A) ∣ b - a) : IsUnit b := by
  have := u.mul (Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot _ (mem_span_singleton.2 k)) u.unit⁻¹.1)
  rwa [mul_add, mul_left_comm, u.mul_val_inv, mul_one, mul_one, sub_add_cancel] at this
theorem isUnit_of_not_p_dvd (h : TorsionApproximation p A) (m : (pIdeal p A).IsMaximal) {a : A} (k : ¬ (p : A) ∣ a) : IsUnit a := by
  obtain ⟨b, c, u, e⟩ := m.exists_inv (mt mem_span_singleton.1 k)
  exact isUnit_of_mul_isUnit_right (isUnit_of_p_dvd_sub_unit h.2 isUnit_one (b := b * a) (by
    rw [← e, sub_add_cancel_left, dvd_neg]; exact mem_span_singleton.1 u))
theorem pow_dvd_map (f : A →+* B) {a : A} {i : ℕ} (h : (p : A) ^ i ∣ a) : (p : B) ^ i ∣ f a := by simpa using map_dvd f h
theorem p_dvd_map_of_p_dvd (f : A →+* B) {a : A} (h : (p : A) ∣ a) : (p : B) ∣ f a := by simpa using map_dvd f h
theorem mem_varIdeal_pow_of_regular_mul {f : A →+* B} (s : IsSaturated2 p f) (r : IsRegular (p : B)) (i : ℕ) : ∀ a, (p : B) ^ i ∣ f a → (p : A) ^ i ∣ a := by
  induction i with
  | zero => simp
  | succ i ih =>
    rintro a ⟨c, h⟩
    obtain ⟨a, rfl⟩ := s a ⟨p ^ i * c, by rw [h]; ring⟩
    rw [map_mul, map_natCast, pow_succ', mul_assoc] at h
    exact pow_succ' (p : A) i ▸ mul_dvd_mul_left _ (ih a ⟨c, r.1 h⟩)
theorem injective_of_saturated_of_regular {f : A →+* B} (s : IsSaturated2 p f) (h : TorsionApproximation p A) (r : IsRegular (p : B)) : Function.Injective f :=
  (injective_iff_map_eq_zero f).2 fun a z => eq_zero_of_dvd_all_pow h fun i => mem_varIdeal_pow_of_regular_mul s r i a (z ▸ dvd_zero _)
theorem saturated_of_maximal_pIdeal (m : (pIdeal p A).IsMaximal) (n : pIdeal p B ≠ ⊤) (f : A →+* B) : IsSaturated2 p f := fun _ h => mem_span_singleton.1
  ((m.eq_of_le (Ideal.comap_ne_top f n) (PureShimura2.IsPrimrecBoundedIndex.span_le_comap f)).ge (mem_span_singleton.2 h))
theorem isEtaleModP.comp {η : R →+* S} {θ : S →+* A} : isEtaleModP p η → isEtaleModP p θ → isEtaleModP p (θ.comp η) := fun ⟨f, a, b⟩ ⟨g, c, d⟩ =>
  ⟨g.comp f, RingHom.Etale.stableUnderComposition f g a c, by
    rw [RingHom.comp_assoc, b, ← RingHom.comp_assoc, d, RingHom.comp_assoc]⟩
theorem etaleModP_id : isEtaleModP p (RingHom.id A) := ⟨.id _, .of_bijective Function.bijective_id, rfl⟩
theorem IsFrobeniusLiftExtension.comp {φ ψ χ} {i : R →+* S} {k : S →+* A} (a : IsFrobeniusLiftExtension p φ ψ i) (b : IsFrobeniusLiftExtension p ψ χ k) : IsFrobeniusLiftExtension p φ χ (k.comp i) :=
  ⟨b.1, b.2.1, b.2.2.1, by rw [← RingHom.comp_assoc, b.2.2.2.1, RingHom.comp_assoc, a.2.2.2.1, RingHom.comp_assoc],
    a.2.2.2.2.comp b.2.2.2.2⟩
theorem IsFrobeniusLiftExtension.self {φ ψ} {i : R →+* S} (a : IsFrobeniusLiftExtension p φ ψ i) : IsFrobeniusLiftExtension p ψ ψ (RingHom.id S) := ⟨a.1, a.2.1, a.2.2.1, rfl, etaleModP_id⟩
theorem IsFrobeniusLiftExtension.hom_isSaturated {φ ψ} {i : R →+* S} (o : IsFrobeniusLiftExtension p φ φ (RingHom.id R)) (a : IsFrobeniusLiftExtension p φ ψ i) : IsSaturated2 p i := saturated_of_maximal_pIdeal o.2.1 a.2.1.ne_top i
abbrev degreeFactor2.up (U : degreeFactor2 p W m) (i : U.S →+* B) (h : TorsionApproximation p B) (k : isEtaleModP p i) : degreeFactor2 p W m :=
  ⟨B, i.comp U.j, fun l => i (U.t l), h, MvPolynomial.comp_eval₂Hom U.j U.t i ▸ U.intervalProjection2.comp k⟩
theorem harm.refl4 : harm U U (RingHom.id _) := ⟨rfl, fun _ => rfl⟩
theorem harm.comp {π π'} (a : harm U V π) (b : harm V T π') : harm U T (π'.comp π) :=
  ⟨by rw [RingHom.comp_assoc, a.1, b.1], fun i => (congrArg π' (a.2 i)).trans (b.2 i)⟩
theorem harm.comp_j_eq {π} (a : harm U V π) (z : V.S →+* A) : (z.comp π).comp U.j = z.comp V.j := by rw [RingHom.comp_assoc, a.1]
theorem degreeFactor2.Lower2.mono {𝒪 𝒪'} (h : U.Lower2 𝒪) (k : ∀ z ∈ U.coefficientSpace, z ∈ 𝒪 → z ∈ 𝒪') : U.Lower2 𝒪' :=
  fun f u => h f fun z s o => u z s (k z s o)
variable (w : IsPadicHenselRing p W)
include w
theorem eq_of_points (hPt : ChartSectionDensityFacts) {𝒪} (h : U.Lower2 𝒪) {f g : U.S} (k : ∀ z ∈ U.coefficientSpace, z ∈ 𝒪 → z f = z g) : f = g :=
  sub_eq_zero.1 (eq_zero_of_dvd_all_pow U.pad fun l => (hPt p W m U w).1 𝒪 h l _ fun z s o => by rw [map_sub, k z s o, sub_self]; exact dvd_zero _)
theorem matrix_eq_of_eval_eq (hPt : ChartSectionDensityFacts) {𝒪} (h : U.Lower2 𝒪) {a b : Type} {f g : Matrix a b U.S} (k : ∀ z ∈ U.coefficientSpace, z ∈ 𝒪 → f.map z = g.map z) : f = g :=
  Matrix.ext fun i j => eq_of_points w hPt h fun z s o => congrFun₂ (k z s o) i j
theorem pairing5 (quarterMin : AdmissibleExtension) (auxInput5 : ChartDerivationBasis) {π π'} (a : harm U V π) (b : harm U V' π') : ∃ (T : degreeFactor2 p W m) (ρ : _) (ρ' : _), harm V T ρ ∧ harm V' T ρ' ∧
    ρ'.comp π' = ρ.comp π ∧ ∀ (A : Type) [CommRing A] (u : V.S →+* A) (v : V'.S →+* A), IsAdicComplete (pIdeal p A) A →
      v.comp π' = u.comp π → ∃ z : T.S →+* A, z.comp ρ = u ∧ z.comp ρ' = v := by
  obtain ⟨B, _, i, y, h1, h2, h3, h4⟩ := quarterMin p _ _ V.S π' w.1 V'.pad ((auxInput5 p W m U w).1 _ _ b) π V.pad.1
  exact ⟨V.up i h1 h2, i, y, ⟨rfl, fun _ => rfl⟩, ⟨(b.comp_j_eq y).symm.trans ((congrArg (RingHom.comp · U.j) h3).trans (a.comp_j_eq i)), fun l =>
    (congrArg y (b.2 l)).symm.trans ((DFunLike.congr_fun h3 _).trans (congrArg i (a.2 l)))⟩, h3, fun A _ u v c e => (h4 A u v c e).exists⟩
theorem composeLeft (auxInput5 : ThetaTruncationEstimates) (c : IsAdicComplete (pIdeal p A) A) (q : (pIdeal p A).IsPrime) (z : U.S →+* A) :
    ∃ (V : degreeFactor2 p W m) (π : _) (z' : V.S →+* A), harm U V π ∧ V.Db ∧ z'.comp π = z := by
  obtain ⟨-, -, -, -, lo, n, ε, o, pr⟩ := auxInput5 p W m U w
  obtain ⟨i, hi⟩ : ∃ i, z (ε i) ∉ pIdeal p A := not_forall.1 fun h => q.ne_top ((Ideal.eq_top_iff_one _).2 (by
    rw [← map_one z, ← o.complete, map_sum]; exact sum_mem fun i _ => h i))
  obtain ⟨V, π, h1, h2, h3, h4, h5⟩ := lo (ε i)
  obtain ⟨z', e, -⟩ := h5 A z c (isUnit_of_p_dvd_sub_unit c isUnit_one (mem_span_singleton.1 ((q.mem_or_mem (by
    rw [mul_sub, ← map_mul, (o.idem i).eq, mul_one, sub_self]; exact zero_mem _)).resolve_left hi)))
  have e1 : π (ε i) = 1 := h2.mul_left_cancel (by rw [← map_mul, (o.idem i).eq, mul_one])
  have l : Ideal.span {(p : U.S), 1 - ε i} ≤ (pIdeal p V.S).comap π := Ideal.span_le.2 (by
    rintro _ (rfl | rfl) <;> simp [e1, Ideal.mem_span_singleton_self])
  simp only [e1, one_pow, one_mul, ← mem_span_singleton] at h3 h4
  refine ⟨V, π, z', h1, ⟨fun t => q.ne_top ((Ideal.eq_top_iff_one _).2 (map_one z' ▸ PureShimura2.IsPrimrecBoundedIndex.span_le_comap z' ((Ideal.eq_top_iff_one _).1 t))),
    fun {a b} h => ?_⟩, e⟩
  obtain ⟨a', -, ha⟩ := h3 a
  obtain ⟨b', -, hb⟩ := h3 b
  obtain ⟨k, hk⟩ := h4 (a' * b') (by
    convert sub_mem (sub_mem h (Ideal.mul_mem_right b _ ha)) (Ideal.mul_mem_left _ (π a') hb) using 1
    rw [map_mul]; ring)
  have s : ∀ {A : Type} [CommRing A] {I : Ideal A} {a b : A}, a - b ∈ I → b ∈ I → a ∈ I := fun h k => (Submodule.sub_mem_iff_left _ k).1 h
  exact ((pr i).mem_or_mem (((pr i).mem_or_mem (Ideal.span_mono (by simp) hk)).resolve_left fun u => (pr i).ne_top
    ((Ideal.eq_top_iff_one _).2 (s (Ideal.subset_span (Or.inr rfl)) ((pr i).mem_of_pow_mem _ u))))).imp
    (fun u => s ha (l u)) fun u => s hb (l u)
end

section
variable {n l m m' : ℕ} {H : WeightedLieData n l} {μ : Fin l → ℤ} {R R' A B : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing B]
  {a : LocalAlgebraicChart n m R} {b : LocalAlgebraicChart n m' R'} {g g' G G' G'' : SquareMatrix n A} {φ : A →+* A}
theorem diagEntryForm (h : isAutomorphismMatrix H.L g) : isLatticeAutomorphism H ⊤ g := ⟨h, fun _ _ _ => AddSubgroup.mem_top _⟩
theorem isUnit_det2 (h : IsUnit g) : IsUnit g.det := (isUnit_iff_isUnit_det g).1 h
theorem uniformization_map {x : R →+* A} {ψ} {z : A →+* B} (h : IsLiftCompatible p H a φ x G) (e : z.comp φ = ψ.comp z) : IsLiftCompatible p H a ψ (z.comp x) (G.map z) := by
  obtain ⟨Y, t, rfl⟩ := h
  have := PureShimura2.IsPrimrecBoundedIndex.transport_map z (PureShimura2.IsPrimrecBoundedIndex.span_le_comap z) t
  rw [← RingHom.comp_assoc x φ, e] at this
  exact ⟨_, this, Matrix.map_mul⟩
theorem commutesWithCalc_map2 {ψ} {z : A →+* B} (h : Intertwining2 φ G G' g) (e : z.comp φ = ψ.comp z) : Intertwining2 ψ (G.map z) (G'.map z) (g.map z) := by
  rw [Intertwining2, ← Matrix.map_mul, h, Matrix.map_mul, Matrix.map_map, Matrix.map_map, ← RingHom.coe_comp, e, RingHom.coe_comp]
theorem trans9 (h : Intertwining2 φ G G' g) (k : Intertwining2 φ G' G'' g') : Intertwining2 φ G G'' (g' * g) := by
  rw [Intertwining2, ← mul_assoc, k, mul_assoc, h, Matrix.map_mul, mul_assoc]
theorem symm13 (u : IsUnit g) (h : Intertwining2 φ G G' g) : Intertwining2 φ G' G g⁻¹ := by
  rw [Intertwining2, ← mul_nonsing_inv_cancel_right g G' (isUnit_det2 u), h, ← mul_assoc, ← mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ (isUnit_det2 u),
    Matrix.map_one _ (map_zero φ) (map_one φ), one_mul]
theorem gaugeRelation_symm_of_isUnit {d x y} (u : IsUnit g) (h : isGaugeCompatible H a b d x y g) : isGaugeCompatible H b a d y x g⁻¹ := by
  have e := PureShimura2.IsPrimrecBoundedIndex.natSmulCancels.map_mul_leibniz d g⁻¹ g
  have i := nonsing_inv_mul _ (isUnit_det2 u)
  have j := mul_nonsing_inv _ (isUnit_det2 u)
  rw [i, show (1 : SquareMatrix n A).map d = 0 from Matrix.ext fun i j => by simp [one_apply, apply_ite d]] at e
  unfold isGaugeCompatible at h ⊢
  generalize ad H.L A _ = s at h ⊢
  generalize ad H.L A _ = t at h ⊢
  linear_combination (norm := noncomm_ring) i * s * g⁻¹ - e * g⁻¹ - g⁻¹ * h * g⁻¹ - (g⁻¹.map d + g⁻¹ * t) * j
theorem diagonal_isWeightLowerTriangular (d : Fin n → A) : isWeightTriangular H μ (diagonal d) := fun _ _ h => diagonal_apply_ne _ fun e => h.ne (e ▸ rfl)
theorem lowerTriangular_of_commutesWithCalc (u : IsUnit g) (f : isWeightTriangular H μ g) (f' : isWeightTriangular H μ G') (h : Intertwining2 φ G G' g) : isWeightTriangular H μ G := by
  rw [← nonsing_inv_mul_cancel_right g G (isUnit_det2 u), symm13 u h]
  exact isWeightTriangular_mul (isWeightTriangular_mul (isWeightTriangular_map (inv10 f (isUnit_det2 u)) φ) f') f
theorem exists_diagonal_of_mem_torus {S : Subring A} (h : g ∈ FiniteGrowthAlgebra.T H S) : ∃ d, g = diagonal d := by
  induction h using Submonoid.closure_induction with
  | mem _ h => obtain ⟨ν, u, -, -, rfl⟩ := h; exact ⟨_, rfl⟩
  | one => exact ⟨_, rfl⟩
  | mul _ _ _ _ a b => obtain ⟨d, rfl⟩ := a; obtain ⟨d', rfl⟩ := b; exact ⟨_, diagonal_mul_diagonal d d'⟩
theorem map_weightPowerDiagonal (f : A →+* B) (N : ℕ) (ν) : (diagScale p H μ N ν A).map f = diagScale p H μ N ν B := by
  rw [diagScale, diagonal_map (map_zero f)]; simp [diagScale]
theorem weightMinor_map (f : A →+* B) : weightOneMinor H μ (G.map f) = f (weightOneMinor H μ G) := (f.map_det _).symm
theorem isUnit_weightMinor_of_regular (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (r : IsRegular (p : A)) (h : HasIndexFactorization p H μ ⊤ G) (f : isWeightTriangular H μ G) : IsUnit (weightOneMinor H μ G) := by
  obtain ⟨g, a, rfl⟩ := h
  have f' := inv10 (fun i j l => (r.pow _).1 (((diagonal_mul _ g i j).symm.trans (f i j l)).trans (mul_zero _).symm)) (bounded_det2 a)
  refine isUnit_det_of_right_inverse (B := g⁻¹.submatrix Subtype.val Subtype.val) (Matrix.ext fun i j => ?_)
  rw [← submatrix_one _ Subtype.val_injective, ← mul_nonsing_inv g (bounded_det2 a), submatrix_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← Fintype.sum_subtype_add_sum_subtype (fun i => H.wt i ⬝ᵥ μ = 1), Finset.sum_eq_zero (s := Finset.univ) fun (k : {i // ¬ _}) _ => by
      rw [f' k j (j.2.symm ▸ (abs_le.1 (w k)).2.lt_of_ne k.2), mul_zero], add_zero]
  simp [hCofWeight, i.2]
end

variable {D : Datum2} {𝒞 : D.ThetaFamilyData} [Fact p.Prime] {e : Environment D 𝒞 p} {α β : SquareMatrix D.n ℚ} {d L L' N : ℕ} {A B : Type} [CommRing A] [CommRing B]
  {a a' : LevelStructure2 e L} {b : LevelStructure2 e L'} {κ : SquareMatrix D.n (HasBoundedProjectiveCoords p)} {y : Vec2 D.n ℝ}
theorem complexify_mul2 {r s t : Type} [Fintype s] (g : Matrix r s e.W) (h : Matrix s t e.W) : netParams e (g * h) = netParams e g * netParams e h :=
  Matrix.map_mul (f := e.w.V.subtype.comp e.ι)
theorem map_val9 (z : A →+* B) (j x x' Γ f) : z (val e a a' j x x' Γ f) = val e a a' (z.comp j) (z.comp x) (z.comp x') (Γ.map z) f :=
  (MvPolynomial.hom_eval₂ f j z _).trans (congrArg (f.eval₂ _) (funext (by rintro (_ | _ | _) <;> rfl)))
theorem translate_basepoint_eq (h : ∀ x ∈ e.𝔱, α *ᵥ x = x) : translateWitt α D.y₀ = D.y₀ := (Submodule.span_le (p := LinearMap.eqLocus
    (α.map (Rat.cast : ℚ → ℝ)).mulVecLin LinearMap.id)).2 (by
  rintro _ ⟨x, u, rfl⟩
  exact funext fun i => ((Rat.castHom ℝ).map_mulVec α x i).symm.trans (congrArg _ (congrFun (h x u) i))) e.hundred_le_lam.1.2.2
theorem kernel_preserved_by_rational_action (h : IsBoundedIsogeny D D d α) {x : Vec2 D.n ℂ} (c : ∀ y ∈ D.X, D.complexAdjoint y *ᵥ x = 0) : ∀ y ∈ D.X, D.complexAdjoint y *ᵥ ratMatrixToComplex α *ᵥ x = 0 := fun y u => by
  have i := c _ ((admissible_inv h).2.1.2 y u)
  have k : ∀ z, ratMatrixToComplex α * ad D.L ℂ z = ad D.L ℂ (ratMatrixToComplex α *ᵥ z) * ratMatrixToComplex α := B.isHom_intMatrixToReal (Rat.castHom ℂ) h.2.1.1
  have t : ratMatrixToComplex α⁻¹ *ᵥ permutationTags y = permutationTags (translateWitt α⁻¹ y) := funext fun i => by simp [ratMatrixToComplex, translateWitt, permutationTags, mulVec, dotProduct]
  rw [Datum2.complexAdjoint, ← one_mulVec (permutationTags y), ← ratMatrix_mul_inv_of_isogeny h, ← mulVec_mulVec, mulVec_mulVec x, ← k, ← mulVec_mulVec, t]
  exact (congrArg _ i).trans (mulVec_zero _)
theorem renamingAway_mul (h : IsBoundedIsogeny D D d β) (u : PreservesIntegralityOnKernel e.w D α) (v : PreservesIntegralityOnKernel e.w D β) : PreservesIntegralityOnKernel e.w D (α * β) := fun x c => by
  rw [rat_cast_int_matrix_mulVec, ← mulVec_mulVec]
  exact (v x c).trans (u _ (kernel_preserved_by_rational_action h c))
theorem renamingAway_of_primeToP (h : SubmoduleModel D p β) : PreservesIntegralityOnKernel e.w D β := by
  obtain ⟨d, c, h⟩ := h
  have k : ∀ β, IsBoundedIsogeny D D d β → ∀ x : Vec2 D.n ℂ, (∀ i, x i ∈ e.w.V) → ∀ i, (ratMatrixToComplex β *ᵥ x) i ∈ e.w.V := fun β h x u i =>
    show ∑ j, ratMatrixToComplex β i j * x j ∈ e.w.V from sum_mem fun j _ => mul_mem (by
      obtain ⟨Z, z⟩ := (absoluteHeight_iff.1 h).2.2.2.2.1
      obtain ⟨r, s, t⟩ := (Nat.isCoprime_iff_coprime.2 c).map (Int.castRingHom e.w.V)
      obtain ⟨w, q⟩ := (isUnit_of_mul_isUnit_right ((IsLocalRing.isUnit_or_isUnit_of_add_one t).resolve_right fun q =>
        e.w.lt.ne (by simpa using (e.w.V.valuation_eq_one_iff _).1 (isUnit_of_mul_isUnit_right q)))).exists_left_inv
      have q' : (w : ℂ) * d = 1 := by simpa using congrArg e.w.V.subtype q
      have z' : (Z i j : ℂ) = d * β i j := by exact_mod_cast (congrFun₂ z i j : (Z i j : ℚ) = d * β i j)
      rw [show ratMatrixToComplex β i j = w * Z i j by rw [z', ← mul_assoc, q', one_mul]; rfl]
      exact mul_mem w.2 (intCast_mem _ _)) (u j)
  exact fun x _ => ⟨k β h x, fun u => by simpa only [mulVec_mulVec, ratMatrix_inv_mul_of_isogeny h, one_mulVec] using k _ (admissible_inv h) _ u⟩
theorem pow_height_and_renaming (h : IsBoundedIsogeny D D d α) (u : PreservesIntegralityOnKernel e.w D α) (N : ℕ) : IsBoundedIsogeny D D (d ^ N) (α ^ N) ∧ PreservesIntegralityOnKernel e.w D (α ^ N) := by
  induction N with
  | zero => exact ⟨absoluteHeight_self, renamingAway_of_primeToP ⟨1, Nat.coprime_one_left p, absoluteHeight_self⟩⟩
  | succ N ih => rw [pow_succ, pow_succ]; exact ⟨isogeny_trans ih.1 h, renamingAway_mul h ih.2 u⟩
theorem translate_translate_basepoint_eq {β' τ h} (k : normProduct.DiagonalTorsion e.w e.𝔱 3 h τ) (u : α * β = β' * (τ * e.δ ^ N)) : translateWitt α (translateWitt β D.y₀) = translateWitt β' D.y₀ := by
  rw [← rational_action_mul, u, rational_action_mul, translate_basepoint_eq (e := e) fun x m => ?_]
  rw [← mulVec_mulVec, show e.δ ^ N *ᵥ x = x from N.rec (one_mulVec x) fun N ih => by
    rw [pow_succ, ← mulVec_mulVec, e.exists_iterated_contraction.bounded_equiv_of_indep_specialization.2.1 x m, ih], k.2.1 x m]
theorem invariantFamily_congruence_mul {γ : IntGL D.n} (g : γ ∈ D.level2 L) : IsInvariantFamily e N α y → IsInvariantFamily e N (castMap2 γ * α) y := fun ⟨d, β, β', τ, h, a, b, c, r⟩ =>
  ⟨d, β, castMap2 γ * β', τ, h, a, b, one_mul d ▸ isogeny_trans (height_of_mem_congruence g) c, r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, by
    rw [mul_assoc, r.2.2.2.2.2, mul_assoc]⟩
theorem properties_of_split_gadget {E₀ M} {a a' : LevelStructure2 e (3 * M)} {ξ baseHom2 Γ} (r : firstRadius e E₀) (c : M.Coprime p) (m : a ∈ e.𝒜 _) (m' : a' ∈ e.𝒜 _) (o : IsInvariantFamily e N α y)
    (t : IsSplitGadget e N a a' κ α y ξ baseHom2 Γ) : PreservesIntegralityOnKernel e.w D α ∧ ∃ x x' ε ε' ν, ∃ s ∈ frobeniusFixedTorus e, ξ = e.ι.comp x ∧ baseHom2 = e.ι.comp x' ∧
      (∀ i, |e.H.wt i ⬝ᵥ ν| ≤ N) ∧ Γ = (ε'⁻¹ * (s * diagScale p e.H e.μ N ν e.W * ε)).map e.ι ∧
      (isAutomorphismMatrix e.H.L ε ∧ isWeightTriangular e.H e.μ ε ∧ ∀ G, IsLiftedFrobeniusMatrix e a e.frobeniusOnValuationRing x G → Intertwining2 e.frobeniusOnValuationRing G (hCofWeight p e.H e.μ e.W) ε) ∧
      isAutomorphismMatrix e.H.L ε' ∧ isWeightTriangular e.H e.μ ε' ∧ ∀ G, IsLiftedFrobeniusMatrix e a' e.frobeniusOnValuationRing x' G → Intertwining2 e.frobeniusOnValuationRing G (hCofWeight p e.H e.μ e.W) ε' := by
  obtain ⟨d, β, β', τ, h, cd, hb, hb', rfl, hOneLeIOne, hThreeLePow, hOneLeCo, hKCoLe, hCubicBound⟩ := o
  obtain ⟨-, -, E, E', u, u', w⟩ := t
  obtain ⟨⟨F, t, ht, f, rfl⟩, r⟩ := r
  obtain ⟨q, ν, s, hs, l, v⟩ := f.ty1 N τ ⟨h, hOneLeIOne, hThreeLePow, hOneLeCo, hKCoLe⟩
  obtain ⟨x, ε, e1, e2, hXBound, hEpsBound, hXSpec⟩ := r M c a m β ξ E ⟨d, cd, hb⟩ u
  obtain ⟨x', ε', f1, f2, hXPrimeBound, hEpsPrimeBound, hXPrimeSpec⟩ := r M c a' m' β' baseHom2 E' ⟨d, cd, hb'⟩ (translate_translate_basepoint_eq hOneLeIOne hCubicBound ▸ u')
  have k := pow_height_and_renaming f.del.1 f.del.2 N
  refine ⟨?_, x, x', ε, ε', ν, s, hs, e1, f1, l, Matrix.map_injective e.w.V.subtype_injective (left_cancel_of_onChart u ?_), ⟨e2, hXBound, hXSpec⟩, f2, hXPrimeBound, hXPrimeSpec⟩
  · rw [← mul_one α, ← admissible_mul_inv hb, ← mul_assoc, hCubicBound]
    exact renamingAway_mul (admissible_inv hb) (renamingAway_mul (isogeny_trans hThreeLePow k.1) (renamingAway_of_primeToP ⟨d, cd, hb'⟩) (renamingAway_mul k.1 q k.2)) (renamingAway_of_primeToP ⟨d, cd, admissible_inv hb⟩)
  obtain ⟨t, rfl⟩ := exists_diagonal_of_mem_torus ht
  obtain ⟨s, rfl⟩ := exists_diagonal_of_mem_torus hs.1
  have cm : diagonal t * netParams e (diagonal s * diagScale p e.H e.μ N ν e.W) = netParams e (diagonal s * diagScale p e.H e.μ N ν e.W) * diagonal t := by
    rw [diagScale, diagonal_mul_diagonal, show netParams e (diagonal _) = _ from diagonal_map (map_zero (e.w.V.subtype.comp e.ι))]
    exact commute_diagonal _ _
  have i : netParams e ε'⁻¹ * netParams e ε' = 1 := by
    rw [← complexify_mul2, nonsing_inv_mul _ (isUnit_det2 f2.1)]; exact map_one (e.w.V.subtype.comp e.ι).mapMatrix
  change _ = netParams e _ * E
  rw [← w, ← mul_one α, ← admissible_mul_inv hb, ← mul_assoc, hCubicBound, ← Matrix.one_mul E', ← i, rat_cast_int_matrix_mulVec, rat_cast_int_matrix_mulVec, Matrix.mul_assoc _ _ E', Matrix.mul_assoc,
    ← Matrix.mul_assoc (_ * E'), ← Matrix.mul_assoc (_ * E'), hEpsPrimeBound, Matrix.mul_assoc _ (netParams e F), ← Matrix.mul_smul, ← Matrix.smul_mul,
    ← Matrix.mul_smul, v, complexify_mul2 _ F, ← Matrix.mul_assoc _ _ (netParams e F), cm, Matrix.mul_assoc _ _ (netParams e F), ← hEpsBound, complexify_mul2 ε'⁻¹, complexify_mul2 _ ε]
  simp only [Matrix.mul_assoc, ratMatrix_mul_inv_of_isogeny hb, Matrix.mul_one]
theorem exists_frame_over_translation (h3 : 3 < p) (l : 3 ∣ L) {η g ξ E} (o : Over a b η g α) (h : a.On2 ξ y E) :
    ∃ E', b.On2 (ξ.comp η) (translateWitt α y) E' ∧ E' * ratMatrixToComplex α = (g.1.map ξ).map e.w.V.subtype * E := by
  obtain ⟨F, F', u, u', w⟩ := o.2.2.2 ξ y E h
  rw [onChart_matrix_unique h3 l u h, Nat.cast_one, one_smul] at w
  exact ⟨F', u', w⟩
theorem over_gauge_automorphism_lowerTriangular {η g} (o : Over a b η g α) : isAutomorphismMatrix e.H.L g.1 ∧ isWeightTriangular e.H e.μ g.1 :=
  ⟨⟨g.isUnit, fun x => e.hH.2.1 ▸ (one_smul _ _).symm.trans (o.2.2.1 x)⟩, fun i j h => o.2.1 i j (by
    have := e.hH.2.2 i
    have := e.hH.2.2 j
    rw [Fin.lt_def]
    omega)⟩
theorem gaugeRelation_of_over {η g φ} (k : (e.selectCoordinateBlock a φ).withinBounds p e.H e.μ ⊤) (o : Over a b η g α) (h : TorsionApproximation p A) (x : a.R →+* A) :
    TriBits a b x (x.comp η) (g.1.map x) := fun _ φ' d =>
  have := h.2
  (PureShimura2.IsPrimrecBoundedIndex.withinBounds_zero k).map_derivation_compat (b := e.selectCoordinateBlock b φ') (Ideal.mem_span_singleton_self _) (fun i => by
    have := o.1 i
    rw [← e.hH.2.1] at this
    simpa [isGaugeCompatible, Environment.selectCoordinateBlock, a.dt, ite_smul] using this) d

end PureShimura2.FrobeniusChartsAndTransfer
