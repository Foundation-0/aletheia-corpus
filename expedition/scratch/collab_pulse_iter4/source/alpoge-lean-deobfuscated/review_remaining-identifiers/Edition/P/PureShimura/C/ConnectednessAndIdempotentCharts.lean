/- Reading edition
Proves idempotents in the p-ideal vanish under Hausdorffness, defines connected rings, and
develops idempotent decompositions, universal chart properties, and lifting results for
étale maps over p-adic rings.
-/

import P.PureShimura.E.EtaleModPChartsAndFrobeniusStructures
import P.PureShimura.A.AdicTransportBasicLemmas
import P.PureShimura.F.FirstOrderTaylorEstimates

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.N
open LatticeModel IsLocalRing
open scoped TensorProduct
open Ideal (span mem_span_singleton subset_span)
open Ideal.Quotient (mk eq_zero_iff_mem)
open MvPolynomial (X C eval₂Hom)
variable {p m : ℕ} {R S A W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing W] {U V : degreeFactor2 p W m}

theorem pm : (p : A) ∈ pIdeal p A := Ideal.mem_span_singleton_self _
theorem span_natCast_le_comap (f : R →+* A) {I : Ideal A} (h : (p : A) ∈ I) : pIdeal p R ≤ I.comap f :=
  (Ideal.span_singleton_le_iff_mem _).2 (by rwa [Ideal.mem_comap, map_natCast])
theorem weightedProductSum (h : IsHausdorff (pIdeal p A) A) {f : A} (k : ∀ i : ℕ, (p : A) ^ i ∣ f) : f = 0 := h.haus f fun i => SModEq.zero.2 (by
  rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, mem_span_singleton]; exact k i)
theorem idempotent_eq_zero_of_mem_ideal (h : IsHausdorff (pIdeal p A) A) {a : A} (i : IsIdempotentElem a) (k : a ∈ pIdeal p A) : a = 0 := weightedProductSum h fun n =>
  (pow_dvd_pow_of_dvd (mem_span_singleton.1 k) n).trans ⟨a, by rw [← pow_succ, i.pow_succ_eq]⟩
theorem isAdicComplete_of_natCast_eq_zero (h : (p : A) = 0) : IsAdicComplete (pIdeal p A) A := by
  rw [pIdeal, h, Ideal.span_singleton_zero]; infer_instance
theorem projection_zero_of_neg_eigenvector : (p : A ⧸ pIdeal p A) = 0 := (map_natCast (mk _) p).symm.trans (eq_zero_iff_mem.2 pm)
variable (A) in
def natSmulCancels : Prop := Nontrivial A ∧ ∀ a : A, IsIdempotentElem a → a = 0 ∨ a = 1
theorem connected_of_ideal_prime (h : IsHausdorff (pIdeal p A) A) (q : (pIdeal p A).IsPrime) : natSmulCancels A :=
  ⟨nontrivial_of_ne 1 0 fun e => q.ne_top ((Ideal.eq_top_iff_one _).2 (e ▸ zero_mem _)), fun _ i =>
    (q.mem_or_mem_of_mul_eq_zero i.mul_one_sub_self).imp (idempotent_eq_zero_of_mem_ideal h i) fun k => (sub_eq_zero.1 (idempotent_eq_zero_of_mem_ideal h i.one_sub k)).symm⟩
theorem connected_of_isDomain [IsDomain A] : natSmulCancels A := ⟨inferInstance, fun _ => IsIdempotentElem.iff_eq_zero_or_one.1⟩
theorem exists_idempotent_eq_one2 {n} {ε : Fin n → R} (o : CompleteOrthogonalIdempotents ε) (c : natSmulCancels A) (y : R →+* A) : ∃ i, y (ε i) = 1 := by
  by_contra! h
  have := c.1
  exact one_ne_zero (α := A) (by
    rw [← map_one y, ← o.complete, map_sum]; exact Finset.sum_eq_zero fun i _ => (c.2 _ ((o.idem i).map y)).resolve_right (h i))
def hDist7 (δ : A →+ A) (h : ∀ a b, δ (a * b) = a • δ b + b • δ a) : right2 A := .mk' δ.toIntLinearMap h
def tailComplementSum (U : degreeFactor2 p W m) {n : ℕ} (ε : Fin n → U.S) (z : Fin n → U.S →+* W) : Prop := CompleteOrthogonalIdempotents ε ∧
  ∀ i, z i ∈ U.coefficientSpace ∧ z i (ε i) = 1 ∧ ∀ f, (∀ δ : right2 U.S, δ f = 0) → ε i * f = ε i * U.j (z i f)
theorem tailComplementSum.at {n ε z} (h : tailComplementSum U (n := n) ε z) {y : U.S →+* A} {i} (e : y (ε i) = 1) {f} (k : ∀ δ : right2 U.S, δ f = 0) :
    y f = y.comp U.j (z i f) := by simpa only [map_mul, e, one_mul, RingHom.comp_apply] using congrArg y ((h.2 i).2.2 f k)
theorem constantLift [IsAddTorsionFree W] (w : IsPadicHenselRing p W) (e1 : ThetaTruncationEstimates) (e2 : NormalizedThetaEstimates) (e3 : ChartDerivationBasis) (U : degreeFactor2 p W m) : ∃ n ε z, tailComplementSum U (n := n) ε z := by
  obtain ⟨-, -, hPrSpec, -, -, n, ε, o, pr⟩ := e1 p W m U w
  obtain ⟨-, d, d1, d2, -⟩ := e3 p W m U w
  have hW := w.2.1.2.toIsHausdorff
  have hS : IsHausdorff (pIdeal p (LatticeModel.FormalCoordinateData m W)) (LatticeModel.FormalCoordinateData m W) := ⟨fun f h => MvPowerSeries.ext fun s => weightedProductSum hW fun i => by
    obtain ⟨g, rfl⟩ : (p : LatticeModel.FormalCoordinateData m W) ^ i ∣ f := by
      simpa only [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, mem_span_singleton] using h i
    rw [← map_natCast MvPowerSeries.C, ← map_pow, MvPowerSeries.coeff_C_mul]
    exact dvd_mul_right _ _⟩
  have : ∀ i, ∃ z ∈ U.coefficientSpace, z (ε i) = 1 ∧ ∀ f, (∀ δ : right2 U.S, δ f = 0) → ε i * f = ε i * U.j (z f) := fun i => by
    obtain ⟨𝔪, m1, hMaximal⟩ := Ideal.exists_le_maximal _ (pr i).ne_top
    obtain ⟨z, s, rfl⟩ := hPrSpec 𝔪 m1
    obtain ⟨⟨θ, t, -⟩, ex⟩ := e2 p W m U w z s
    have hIdemMem := idempotent_eq_zero_of_mem_ideal hW ((o.idem i).one_sub.map z) (hMaximal (subset_span (by simp)))
    rw [map_sub, map_one, sub_eq_zero] at hIdemMem
    have hIdemEq := (o.idem i).eq
    have k : ∀ (j : ℕ) g, (∀ l, d l g = 0) → z g = 0 → ε i * g = g → (p : U.S) ^ j ∣ g := fun j => by
      induction j with
      | zero => simp
      | succ j ih =>
        intro g a b c
        have hThetaZero : θ g = 0 := MvPowerSeries.pderiv.ext (fun l => (d2 _ θ (hDist7 (MvPowerSeries.pderiv l).toLinearMap.toAddMonoidHom
          (MvPowerSeries.pderiv l).leibniz) hS g).trans (by simp [a])) ((DFunLike.congr_fun t.2.1 g).trans (b.trans (map_zero _).symm))
        obtain ⟨s, u, h⟩ := ex θ t g 0 (hThetaZero ▸ zero_mem _)
        obtain ⟨r, r', e⟩ := Ideal.mem_span_pair.1 (((pr i).mem_or_mem (Ideal.span_le.2 (Set.pair_subset (subset_span (by simp))
          (zero_mem _)) h)).resolve_left fun v => w.2.2.1.ne_top (Ideal.eq_top_of_isUnit_mem _ (hMaximal v) u))
        obtain rfl : g = p * (ε i * r) := by linear_combination -c - ε i * e - r' * hIdemEq
        rw [pow_succ']
        refine mul_dvd_mul_left _ (ih _ (fun l => U.pad.1.1 ?_) (w.2.1.1.1 ?_) (by rw [← mul_assoc, hIdemEq]))
        · simpa only [Derivation.leibniz (d l) p, Derivation.map_natCast, smul_eq_mul, add_zero, mul_zero] using a l
        · simpa only [map_mul z (p : U.S), map_natCast, mul_zero] using b
    refine ⟨z, s, hIdemMem.symm, fun f h => sub_eq_zero.1 (weightedProductSum U.pad.2.toIsHausdorff fun j => k j _ (fun l => ?_) ?_ (by
      rw [← mul_sub, ← mul_assoc, hIdemEq]))⟩
    · have v := congrArg (d l) hIdemEq
      rw [Derivation.leibniz, smul_eq_mul] at v
      have v : d l (ε i) = 0 := by linear_combination (2 * ε i - 1) * v - 4 * d l (ε i) * hIdemEq
      simp [v, h, (d1 l).1]
    · rw [map_sub, map_mul, map_mul, show z (U.j _) = _ from DFunLike.congr_fun s _, RingHom.id_apply, sub_self]
  choose z h using this
  exact ⟨n, ε, z, o, h⟩

def IsUniversalLift (U : degreeFactor2 p W m) (x : R →+* U.S) : Prop := ∀ (T : Type) [CommRing T] (j : W →+* T) (ξ : R →+* T),
  IsAdicComplete (pIdeal p T) T → ∃! y : U.S →+* T, y.comp x = ξ ∧ y.comp U.j = j
variable (p) in
abbrev IsEtaleCoordinates2 (t : Fin m → R) : Prop := ∃ f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ pIdeal p R, f.Etale ∧ ∀ i, f (X i) = mk _ (t i)
theorem standardProductBasis [IsDomain W] [CharZero W] (quarterMin : AdmissibleExtension) (hp : p.Prime) (P : TorsionApproximation p R) {t : Fin m → R} (h : IsEtaleCoordinates2 p t) :
    ∃ (U : degreeFactor2 p W m) (x : R →+* U.S), (∀ i, x (t i) = U.t i) ∧ IsUniversalLift U x := by
  obtain ⟨f, h, k⟩ := h
  have q : ∀ a, a ∈ pIdeal p (MvPolynomial (Fin m) ℤ) ↔ MvPolynomial.map (Int.castRingHom (ZMod p)) a = 0 := fun a => by
    rw [mem_span_singleton, ← MvPolynomial.C_dvd_iff_zmod, map_natCast]
  obtain ⟨B, _, i, y, h1, h2, h3, h4⟩ := quarterMin p _ R (MvPolynomial (Fin m) W) (eval₂Hom (Int.castRingHom R) t) hp P
    ⟨f.comp (Ideal.Quotient.lift _ _ fun a => (q a).1), RingHom.Etale.stableUnderComposition _ _ (.of_bijective
      ⟨RingHom.lift_injective_of_ker_le_ideal _ _ fun a => (q a).2, Ideal.Quotient.lift_surjective_of_surjective _ _
        (MvPolynomial.map_surjective _ (ZMod.ringHom_surjective _))⟩) h,
      MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun l => by simp [k]⟩ (MvPolynomial.map (Int.castRingHom W))
    (IsRegular.of_ne_zero (Nat.cast_ne_zero.2 hp.ne_zero))
  have h3 : ∀ l, y (t l) = i (X l) := fun l => by simpa using DFunLike.congr_fun h3 (X l)
  refine ⟨⟨B, i.comp C, fun l => i (X l), h1, by convert h2; ext <;> simp⟩, y, h3, fun T _ j ξ c => ?_⟩
  obtain ⟨w, ⟨a, b⟩, u⟩ := h4 T (eval₂Hom j (ξ ∘ t)) ξ c (MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun l => by simp)
  refine ⟨w, ⟨b, RingHom.ext fun r => by simpa using DFunLike.congr_fun a (C r)⟩, fun w' ⟨a, b⟩ => u _ ⟨?_, a⟩⟩
  rw [← a, ← b]
  ext <;> simp [h3]
variable {x : R →+* U.S}
theorem IsUniversalLift.gen (b : IsUniversalLift U x) (h : U.S) : ∃ (n : ℕ) (c : Fin n → W) (r : Fin n → R), h - ∑ l, U.j (c l) * x (r l) ∈ pIdeal p U.S := by
  let φ := (mk (pIdeal p U.S)).comp (Algebra.TensorProduct.productMap U.j.toIntAlgHom x.toIntAlgHom).toRingHom
  obtain ⟨w, ⟨a, c⟩, -⟩ := b φ.range (φ.rangeRestrict.comp Algebra.TensorProduct.includeLeftRingHom)
    (φ.rangeRestrict.comp Algebra.TensorProduct.includeRight.toRingHom) (isAdicComplete_of_natCast_eq_zero (Subtype.ext projection_zero_of_neg_eigenvector))
  have e : φ.range.subtype.comp w = mk _ := (b _ ((mk _).comp U.j) ((mk _).comp x) (isAdicComplete_of_natCast_eq_zero projection_zero_of_neg_eigenvector)).unique
    ⟨RingHom.ext fun r => (congrArg Subtype.val (DFunLike.congr_fun a r)).trans (show φ (1 ⊗ₜ r) = _ by simp [φ]),
      RingHom.ext fun r => (congrArg Subtype.val (DFunLike.congr_fun c r)).trans (show φ (r ⊗ₜ 1) = _ by simp [φ])⟩ ⟨rfl, rfl⟩
  obtain ⟨v, k⟩ := (w h).2
  obtain ⟨n, c, r, rfl⟩ := TensorProduct.exists_sum_tmul_eq v
  exact ⟨n, c, r, Ideal.Quotient.eq.1 ((k.trans (DFunLike.congr_fun e h)).symm.trans (by simp [φ]))⟩
theorem IsUniversalLift.hom_isSaturated (b : IsUniversalLift U x) (w : IsPadicHenselRing p W) (q : (pIdeal p R).IsPrime) : IsSaturated2 p x := fun a h => by
  have := Fact.mk w.1
  have := w.2.2.1
  have := (CharP.charP_iff_prime_eq_zero w.1).2 (projection_zero_of_neg_eigenvector (A := R))
  have := (CharP.charP_iff_prime_eq_zero w.1).2 (projection_zero_of_neg_eigenvector (A := W))
  let _ := ZMod.algebra (R ⧸ pIdeal p R) p
  let _ := ZMod.algebra (W ⧸ pIdeal p W) p
  let l : _ →ₐ[ZMod p] (R ⧸ pIdeal p R) ⊗[ZMod p] (W ⧸ pIdeal p W) := Algebra.TensorProduct.includeLeft
  have z := (map_natCast l p).symm.trans ((congrArg l projection_zero_of_neg_eigenvector).trans (map_zero l))
  obtain ⟨y, ⟨c, -⟩, -⟩ := b _ (Algebra.TensorProduct.includeRight.toRingHom.comp (mk _)) (l.toRingHom.comp (mk _)) (isAdicComplete_of_natCast_eq_zero z)
  have := map_dvd y h
  rw [map_natCast, z, zero_dvd_iff] at this
  exact mem_span_singleton.1 (eq_zero_iff_mem.1 (Algebra.TensorProduct.includeLeft_injective (S := ZMod p) (RingHom.injective _)
    (((DFunLike.congr_fun c a).symm.trans this).trans (map_zero l).symm)))
theorem IsUniversalLift.preserves_pairing_of_additivity (b : IsUniversalLift U x) (w : IsPadicHenselRing p W) (q : (pIdeal p R).IsPrime) {σ : W →+* W} (l : Lift p σ) (s : Function.Injective σ) {n ε z}
    (h : tailComplementSum U (n := n) ε z) (K : Subring R) (k : ∀ c ∈ K, ∀ δ : right2 U.S, δ (x c) = 0) (k' : ∀ c, (p : R) * c ∈ K → c ∈ K)
    {y y' : R →+* W} (e : ∀ c ∈ K, (p : W) ∣ y c - y' c) : ∀ c ∈ K, y c = y' c := by
  have hW := w.2.1.2.toIsHausdorff
  have f : ∀ c ∈ K, ∃ j, ∃ c' ∈ K, c = c ^ (p * j) + p * c' := fun c u => by
    have : ∀ i, ∃ j, (p : W) ∣ z i (x (c - c ^ (p * j))) := fun i => by
      obtain ⟨r, r', lt, v⟩ := (Set.finite_range fun i => z i (x c)).exists_lt_map_eq_of_forall_mem
        (f := fun r : ℕ => (σ ^ r) (z i (x c))) fun r => by
          obtain ⟨v, ⟨a, d⟩, -⟩ := b W (.id W) ((σ ^ r).comp ((z i).comp x)) w.2.1.2
          obtain ⟨i', t⟩ := exists_idempotent_eq_one2 h.1 (connected_of_ideal_prime hW w.2.2.1.isPrime) v
          exact ⟨i', ((DFunLike.congr_fun a c).symm.trans (d ▸ h.at t (k c u) :)).symm⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt lt
      rw [add_assoc, pow_add, RingHom.mul_def, RingHom.comp_apply, RingHom.coe_pow σ r] at v
      have t : ∀ (j : ℕ) a, (p : W) ∣ (σ ^ j) a - a ^ p ^ j := fun j => by
        induction j with
        | zero => simp
        | succ j ih =>
          intro a
          rw [pow_succ', pow_succ, pow_mul, ← sub_add_sub_cancel _ ((σ ^ j) a ^ p)]
          exact dvd_add (mem_span_singleton.1 (l _)) ((ih a).trans (sub_dvd_pow_sub_pow _ _ _))
      exact ⟨p ^ j, by simpa only [map_sub, map_pow, ← s.iterate r v, pow_succ' p] using t (j + 1) (z i (x c))⟩
    choose j hj using this
    obtain ⟨i, -, t⟩ := (Ideal.IsPrime.prod_mem_iff (s := Finset.univ) (x := fun i => c - c ^ (p * j i))).1
      (mem_span_singleton.2 (b.hom_isSaturated w q _ (by
        rw [← one_mul (x _), ← h.1.complete, Finset.sum_mul]
        refine Finset.dvd_sum fun i m => Dvd.dvd.trans ?_ (mul_dvd_mul_left _ (map_dvd x (Finset.dvd_prod_of_mem _ m)))
        rw [(h.2 i).2.2 _ (k _ (sub_mem u (pow_mem u _)))]
        exact (map_natCast U.j p ▸ map_dvd U.j (hj i)).mul_left _)))
    obtain ⟨c', t⟩ := mem_span_singleton.1 t
    exact ⟨j i, c', k' _ (t ▸ sub_mem u (pow_mem u _)), by rw [← t, add_sub_cancel]⟩
  have : ∀ i : ℕ, ∀ c ∈ K, (p : W) ^ i ∣ y c - y' c := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      intro c u
      obtain ⟨j, c', u', t⟩ := f c u
      have := dvd_add (mul_dvd_mul (ih c u) ((dvd_geom_sum₂_iff_of_dvd_sub (n := p * j) (e c u)).2
        ((Nat.cast_dvd_cast (dvd_mul_right p j)).mul_right _))) (mul_dvd_mul_right (ih c' u') p)
      rw [(Commute.all _ _).mul_geom_sum₂, ← pow_succ] at this
      convert this using 1
      conv_lhs => rw [t]
      simp only [map_add, map_mul, map_pow, map_natCast]
      ring
  exact fun c u => sub_eq_zero.1 (weightedProductSum hW fun i => this i c u)

def point2 {k : Type} [Field k] (z : A →+* k) (h : (p : k) = 0) : PrimeSpectrum (A ⧸ pIdeal p A) :=
  ⟨RingHom.ker (Ideal.Quotient.lift _ z fun _ u => span_natCast_le_comap z (I := ⊥) h u), RingHom.ker_isPrime _⟩
theorem exists_finite_valuation_conditions {k : Type} [Field k] {η : R →+* S} (h : isEtaleModP p η) (z : S →+* k) (o : (p : k) = 0) : ∃ r, z (η r) ≠ 0 ∧ ∀ ζ : R →+* k,
    Function.Surjective ζ → ζ r ≠ 0 → ∃ Q : Ideal S, Q.IsMaximal ∧ Q.comap η = RingHom.ker ζ := by
  obtain ⟨f, h, e⟩ := h
  let _ := f.toAlgebra
  have := h.toAlgebra
  obtain ⟨_, ⟨r, rfl⟩, a, b⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open (Set.mem_range_self (point2 z o))
    (PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation (R := R ⧸ pIdeal p R)).isOpen_range
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
  have e : ∀ r, f (mk _ r) = mk _ (η r) := DFunLike.congr_fun e
  refine ⟨r, fun t => a (show f (mk _ r) ∈ (point2 z o).asIdeal from e r ▸ t), fun ζ s t => ?_⟩
  obtain ⟨Q, u⟩ := b (a := point2 ζ o) t
  obtain ⟨M, m, l⟩ := Ideal.exists_le_maximal _ (Ideal.comap_ne_top (mk _) Q.2.ne_top)
  exact ⟨M, m, ((RingHom.ker_isMaximal_of_surjective ζ s).eq_of_le (Ideal.comap_ne_top η m.ne_top) fun c v =>
    l (show mk _ (η c) ∈ Q.asIdeal from e c ▸ (SetLike.ext_iff.1 (congrArg (·.asIdeal) u) (mk _ c)).2 v)).symm⟩
theorem etaleModP_of_det_isUnit {t : Fin m → S} {t' : Fin m → R} (P : TorsionApproximation p S) (h : IsEtaleCoordinates2 p t) (P' : TorsionApproximation p R) (h' : IsEtaleCoordinates2 p t') {d : Fin m → right2 S}
    (dt : ∀ i j, d i (t j) = if i = j then 1 else 0) {η : R →+* S} (u : IsUnit (Matrix.of fun i j => d i (η (t' j))).det) : isEtaleModP p η := by
  let f := Ideal.quotientMap (pIdeal p S) η (span_natCast_le_comap η pm)
  refine ⟨f, ?_, Ideal.quotientMap_comp_mk _⟩
  let _ := f.toAlgebra
  have hFinitePres : ∀ {R : Type} [CommRing R] {t : Fin m → R}, IsEtaleCoordinates2 p t → ∃ g : ZMod p →+* R ⧸ pIdeal p R, g.FinitePresentation := fun ⟨g, a, _⟩ =>
    ⟨g.comp C, RingHom.FinitePresentation.comp a.toAlgebra.2 (RingHom.finitePresentation_algebraMap.2 inferInstance)⟩
  obtain ⟨g, hg⟩ := hFinitePres h
  obtain ⟨g', hg'⟩ := hFinitePres h'
  refine ⟨Algebra.FormallyEtale.iff_comp_bijective.2 fun B _ _ I i => ?_,
    RingHom.FinitePresentation.of_comp_finiteType g' (Subsingleton.elim g (f.comp g') ▸ hg) (.of_finitePresentation hg')⟩
  have pB : (p : B) = 0 := (map_natCast (algebraMap (R ⧸ pIdeal p R) B) p).symm.trans (by rw [projection_zero_of_neg_eigenvector, map_zero])
  have intervalProjection2 := EtaleLifting.levelSubgroupEtaleReduction_holds p m S t P h B I (PureShimura2.IsPrimrecBoundedIndex.isAdicComplete_of_nilpotent ⟨2, i⟩) (pB ▸ zero_mem I)
  have et' := EtaleLifting.levelSubgroupEtaleReduction_holds p m R t' P' h' B I (PureShimura2.IsPrimrecBoundedIndex.isAdicComplete_of_nilpotent ⟨2, i⟩) (pB ▸ zero_mem I)
  generalize hM : (Matrix.of fun i j => d i (η (t' j))) = M at u
  have u : ∀ x : S →+* B, IsUnit (M.map x).det := fun x => (x.map_det M ▸ u.map x :)
  have sh : ∀ (x : S →+* B) (v : Fin m → B), (∀ i, v i ∈ I) → ∃ y : S →+* B, (mk I).comp y = (mk I).comp x ∧
      (∀ i, y (t i) = x (t i) + v i) ∧ (v = 0 → y = x) ∧ ∀ j, y (η (t' j)) = x (η (t' j)) + Matrix.vecMul v (M.map x) j := fun x v k => by
    have k : ∀ s, ∑ i, v i * x (d i s) ∈ I := fun s => sum_mem fun i _ => I.mul_mem_right _ (k i)
    exact ⟨{ toFun s := x s + ∑ i, v i * x (d i s)
             map_one' := by simp
             map_zero' := by simp
             map_add' a b := by simp only [map_add, mul_add, Finset.sum_add_distrib]; ring
             map_mul' a b := by
              have := Ideal.mem_bot.1 (((sq I).symm.trans i).le (Ideal.mul_mem_mul (k a) (k b)))
              simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, mul_add, Finset.sum_add_distrib, mul_left_comm (v _),
                ← Finset.mul_sum]
              linear_combination -this },
      RingHom.ext fun s => Ideal.Quotient.eq.2 (by simpa using k s), fun i => by simp [dt, apply_ite x],
      fun z => RingHom.ext fun s => by simp [z], fun j => by simp [← hM, Matrix.vecMul, dotProduct]⟩
  refine ⟨fun y y' e => ?_, fun ξ => ?_⟩
  · have e : (mk I).comp (y'.toRingHom.comp (mk _)) = (mk I).comp (y.toRingHom.comp (mk _)) :=
      RingHom.ext fun s => (DFunLike.congr_fun e _).symm
    obtain ⟨w, a, b, c, k⟩ := sh _ _ fun i => Ideal.Quotient.eq.1 (DFunLike.congr_fun e (t i))
    obtain rfl := (intervalProjection2 _ _ fun i => DFunLike.congr_fun e (t i)).unique ⟨e, fun _ => rfl⟩ ⟨a, fun i => (b i).trans (add_sub_cancel _ _)⟩
    refine AlgHom.coe_ringHom_injective (Ideal.Quotient.ringHom_ext (c ?_).symm)
    refine Matrix.vecMul_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 (u (y.toRingHom.comp (mk _))))
      (funext fun j => (left_eq_add.1 (Eq.trans ?_ (k j))).trans (by simp))
    exact (y.commutes (mk _ (t' j))).trans (y'.commutes (mk _ (t' j))).symm
  · choose τ hτ using fun i => Ideal.Quotient.mk_surjective (ξ (mk _ (t i)))
    obtain ⟨x, ⟨a, -⟩, -⟩ := intervalProjection2 (ξ.toRingHom.comp (mk _)) τ hτ
    have e : (mk I).comp ((algebraMap _ B).comp (mk (pIdeal p R))) = (mk I).comp (x.comp η) :=
      RingHom.ext fun r => ((DFunLike.congr_fun a _).trans (ξ.commutes (mk _ r))).symm
    obtain ⟨y, b, -, -, k⟩ := sh x (Matrix.vecMul (fun j => algebraMap _ B (mk (pIdeal p R) (t' j)) - x (η (t' j))) (M.map x)⁻¹) fun i => by
      simp only [Matrix.vecMul, dotProduct]
      exact sum_mem fun j _ => I.mul_mem_right _ (Ideal.Quotient.eq.1 (DFunLike.congr_fun e (t' j)))
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (u x), Matrix.vecMul_one] at k
    have := (et' _ _ fun i => DFunLike.congr_fun e (t' i)).unique (y₁ := y.comp η) ⟨congrArg (·.comp η) b,
      fun j => (k j).trans (add_sub_cancel _ _)⟩ ⟨e, fun _ => rfl⟩
    exact ⟨⟨Ideal.Quotient.lift _ y fun _ u => span_natCast_le_comap y (I := ⊥) pB u, Quotient.ind (DFunLike.congr_fun this)⟩,
      AlgHom.coe_ringHom_injective (Ideal.Quotient.ringHom_ext (b.trans a))⟩

variable [IsLocalRing A] (c : IsAdicComplete (pIdeal p A) A)
include c
theorem natCast_mem_maximalIdeal3 : (p : A) ∈ maximalIdeal A := (jacobson_eq_maximalIdeal ⊥ bot_ne_top).le (IsAdicComplete.le_jacobson_bot _ pm)
variable (el : liftingProperty) (eps : EtaleDiagonalIdempotent) (w : IsPadicHenselRing p W)
include el eps w
theorem jet_row_reconstruction_of_inputs {η : R →+* S} (P : TorsionApproximation p S) (h : isEtaleModP p η) {y y' : S →+* A} (e : y.comp η = y'.comp η) (k : AsympMonotone (maximalIdeal A) y y') :
    y = y' := by
  obtain ⟨f, a, b⟩ := id h
  obtain ⟨n, u, v, s, t⟩ := eps _ _ f a
  choose r hr using Ideal.Quotient.mk_surjective (I := pIdeal p S)
  let q : (S →+* A) → (S ⧸ pIdeal p S →+* A ⧸ pIdeal p A) := fun y => Ideal.quotientMap _ y (span_natCast_le_comap y pm)
  have qq : ∀ y s, mk _ (y (r s)) = q y s := fun y s => congrArg (q y) (hr s)
  have i : IsUnit (∑ l, y (r (u l)) * y' (r (v l))) := by
    have : ∑ l, r (u l) * r (v l) - 1 ∈ pIdeal p S := Ideal.Quotient.eq.1 (by simp [hr, s])
    have := (residue_eq_zero_iff _).2 (span_natCast_le_comap y (natCast_mem_maximalIdeal3 c) this)
    have k' : ∀ f, residue A (y' f) = residue A (y f) := fun f => Ideal.Quotient.eq.2 (k f)
    simp only [← residue_ne_zero_iff_isUnit, map_sub, map_sum, map_mul, map_one, sub_eq_zero, k'] at this ⊢
    exact this ▸ one_ne_zero
  have i := i.map (mk (pIdeal p A))
  simp only [map_sum, map_mul, qq] at i
  exact (el p R S A η w.1 P h _ c pm (y.comp η) ((mk _).comp y) rfl).unique ⟨rfl, rfl⟩ ⟨RingHom.ext fun s =>
    (sub_eq_zero.1 (i.mul_right_eq_zero.1 (t _ _ _ (Ideal.Quotient.ringHom_ext (by
      rw [RingHom.comp_assoc, RingHom.comp_assoc, b]; exact congrArg (mk _).comp e)) (mk _ s)))).symm, e.symm⟩
theorem up (e1 : ThetaTruncationEstimates) (e3 : ChartDerivationBasis) (n : maximalIdeal A ≤ (pIdeal p A).radical) {ι : W →+* A} (s : ∀ a, ∃ b, a - ι b ∈ maximalIdeal A) {π}
    (h : harm U V π) (z : V.S →+* A) : ∃ r, IsUnit (z (π r)) ∧ ∀ ζ : U.S →+* A, ζ.comp U.j = ι → IsUnit (ζ r) →
      ∃ z' : V.S →+* A, z'.comp π = ζ := by
  obtain ⟨r, a, b⟩ := exists_finite_valuation_conditions ((e3 p W m U w).1 V π h) ((residue A).comp z)
    ((map_natCast (residue A) p).symm.trans ((residue_eq_zero_iff _).2 (natCast_mem_maximalIdeal3 c)))
  refine ⟨r, (residue_ne_zero_iff_isUnit _).1 a, fun ζ j u => ?_⟩
  subst j
  obtain ⟨Q, q, e⟩ := b ((residue A).comp ζ) (Quotient.ind fun a => (s a).elim fun b t => ⟨U.j b, (Ideal.Quotient.eq.2 t).symm⟩)
    ((residue_ne_zero_iff_isUnit _).2 u)
  obtain ⟨y, t, rfl⟩ := (e1 p W m V w).2.2.1 Q q
  have t : ∀ b, y (V.j b) = b := DFunLike.congr_fun t
  have t' : ∀ b, π (U.j b) = V.j b := DFunLike.congr_fun h.1
  have k : ∀ f, ζ (U.j (y (π f))) - ζ f ∈ maximalIdeal A := fun f => map_sub ζ _ f ▸ (residue_eq_zero_iff _).1
    (e.le (show y (π _) ∈ pIdeal p W by rw [map_sub, map_sub, t', t, sub_self]; exact zero_mem _))
  let I := span (insert (p : A) (Set.range fun i => ζ (U.j (y (π (U.t i)))) - ζ (U.t i)))
  have l : I ≤ maximalIdeal A := Ideal.span_le.2 (Set.insert_subset (natCast_mem_maximalIdeal3 c) (Set.range_subset_iff.2 fun _ => k _))
  obtain ⟨_, e⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (l.trans n) (Submodule.fg_span ((Set.finite_range _).insert _))
  have i : (p : A) ∈ I := subset_span (.inl rfl)
  obtain ⟨z', ⟨a, b⟩, -⟩ := el p _ _ A _ w.1 V.pad V.intervalProjection2 I (Witness.isAdicComplete_of_pow_le c (span_natCast_le_comap (.id A) i) e) i (ζ.comp (eval₂Hom U.j U.t))
    ((mk I).comp ((ζ.comp U.j).comp y)) (MvPolynomial.ringHom_ext (by simp [t]) fun i => by
      simpa [← h.2] using Ideal.Quotient.eq.2 (subset_span (.inr ⟨i, rfl⟩) : _ ∈ I))
  exact ⟨z', (jet_row_reconstruction_of_inputs c el eps w U.pad U.intervalProjection2 (b.symm.trans (by ext <;> simp [t', h.2])) fun f => sub_add_sub_cancel _ _ (ζ f) ▸
    add_mem (l (Ideal.Quotient.eq.1 (DFunLike.congr_fun a (π f)))) (k f)).symm⟩

end PureShimura2.FrobeniusChartsAndTransfer.N
