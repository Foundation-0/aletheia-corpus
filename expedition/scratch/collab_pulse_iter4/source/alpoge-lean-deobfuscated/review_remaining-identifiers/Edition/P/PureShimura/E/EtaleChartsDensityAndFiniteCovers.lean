/- Reading edition
Proves étale mod p criteria, injectivity of étale maps on domains, density properties of
chart points under pullbacks and unit loci, finite unit covers by charts, and saturation
from étale coordinates.
-/

import P.PureShimura.P.PadicChartAndGaugeBasicLemmas
import P.PureShimura.A.AdicTransportBasicLemmas
import P.PureShimura.F.FrobeniusIterateDivisibility
import P.PureShimura.D.DerivationsOfFrobeniusLifts
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.centralizerSet
open Matrix LatticeModel LatticeModel.TriBits TensorProduct
open Lie (isAutomorphismMatrix)
open Transfer4 (WeightedLieData)
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk)
variable {p : ℕ} {R S A B W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing W] {m : ℕ} {U V V' : degreeFactor2 p W m}

theorem mk_eq_mk_iff_dvd {a b : A} : mk (pIdeal p A) a = mk (pIdeal p A) b ↔ (p : A) ∣ a - b := Ideal.Quotient.eq.trans mem_span_singleton
abbrev mapModP (f : A →+* B) : A ⧸ pIdeal p A →+* B ⧸ pIdeal p B := Ideal.quotientMap _ f (PureShimura2.IsPrimrecBoundedIndex.span_le_comap f)
theorem exists_factor_of_range (i : A →+* B) (h : Function.Injective i) (F : S →+* B) (k : ∀ v, F v ∈ i.range) : ∃ g : S →+* A, i.comp g = F :=
  let e := RingEquiv.ofBijective i.rangeRestrict ⟨fun _ _ c => h (congrArg Subtype.val c), i.rangeRestrict_surjective⟩
  ⟨e.symm.toRingHom.comp (F.codRestrict _ k), RingHom.ext fun v => congrArg Subtype.val (e.apply_symm_apply ⟨F v, k v⟩)⟩
theorem branchSelector {β : A →+* B} (s : IsSaturated2 p β) (F : S →+* B ⧸ pIdeal p B) (k : ∀ v, ∃ a, F v = mk _ (β a)) :
    ∃ g : S →+* A ⧸ pIdeal p A, (mapModP β).comp g = F :=
  exists_factor_of_range _ (Ideal.quotientMap_injective' (f := β) (I := pIdeal p B) (J := pIdeal p A) fun a h => mem_span_singleton.2 (s a (mem_span_singleton.1 h))) F fun v =>
    (k v).elim fun a e => ⟨mk _ a, e.symm⟩
theorem etaleModP_of_etale_reduction {i : A →+* B} {f : A ⧸ pIdeal p A →+* S} {q : B →+* S} (h : f.Etale) (s : Function.Surjective q)
    (k : RingHom.ker q = pIdeal p B) (e : q.comp i = f.comp (mk _)) : isEtaleModP p i := by
  let ε := (Ideal.quotEquivOfEq k.symm).trans (RingHom.quotientKerEquivOfSurjective s)
  exact ⟨ε.symm.toRingHom.comp f, RingHom.Etale.respectsIso.1 f ε.symm h, RingHom.ext fun a =>
    ε.symm_apply_eq.2 (DFunLike.congr_fun e a).symm⟩
theorem etale_injective_of_domain [IsDomain A] [Nontrivial B] {f : A →+* B} (h : f.Etale) : Function.Injective f := by
  algebraize [f]
  exact FaithfulSMul.algebraMap_injective A B
theorem prime_eq_bot_of_comap_le_ker [IsDomain B] {f : A →+* B} (h : f.Etale) {Q : Ideal B} [Q.IsPrime] (e : Q.comap f ≤ RingHom.ker f) : Q = ⊥ := by
  algebraize [f]
  exact (Algebra.QuasiFinite.eq_of_le_of_under_eq (R := A) ⊥ Q bot_le (le_antisymm (Ideal.comap_mono bot_le) e)).symm
theorem mem_ideal_of_weightedHomogeneous {ι : Type*} [Finite ι] (d : U.Db) {𝒪} (h : U.Lower2 𝒪) (T : ι → Set (U.S →+* W)) (k : ∀ z ∈ U.coefficientSpace, z ∈ 𝒪 → ∃ i, z ∈ T i) :
    ∃ i, U.Lower2 (T i) := by
  cases nonempty_fintype ι
  by_contra n
  simp only [not_exists, degreeFactor2.Lower2, not_forall] at n
  choose f a b using n
  obtain ⟨i, -, c⟩ := (Ideal.IsPrime.prod_mem_iff (hp := d)).1 (mem_span_singleton.2 (h (∏ i, f i) fun z s o => by
    obtain ⟨i, t⟩ := k z s o
    exact (a i z s t).trans (map_dvd z (Finset.dvd_prod_of_mem f (Finset.mem_univ i)))))
  exact b i (mem_span_singleton.1 c)
theorem exists_point_of_dense (d : U.Db) {𝒪} (h : U.Lower2 𝒪) : ∃ z ∈ U.coefficientSpace, z ∈ 𝒪 := by
  by_contra n
  exact d.ne_top ((Ideal.eq_top_iff_one _).2 (mem_span_singleton.2 (h 1 fun z a b => absurd ⟨z, a, b⟩ n)))
theorem dense_of_pullback_dense {π 𝒪} (a : harm U V π) (s : IsSaturated2 p π) (h : V.Lower2 {z | z.comp π ∈ 𝒪}) : U.Lower2 𝒪 :=
  fun f u => s f (h _ fun z b c => u (z.comp π) ((a.comp_j_eq z).trans b) c)
variable (w : IsPadicHenselRing p W)
include w
theorem dense_inter_unit_locus (d : U.Db) {𝒪} (h : U.Lower2 𝒪) {f} (n : ¬ (p : U.S) ∣ f) : U.Lower2 {z | z ∈ 𝒪 ∧ IsUnit (z f)} := fun g u =>
  mem_span_singleton.1 ((d.mem_or_mem (mem_span_singleton.2 (h (f * g) fun z s o => by
    rw [map_mul]
    by_cases c : (p : W) ∣ z f
    exacts [c.mul_right _, (u z s ⟨o, isUnit_of_not_p_dvd w.2.1 w.2.2.1 c⟩).mul_left _]))).resolve_left fun c => n (mem_span_singleton.1 c))
theorem compare_of_coordinate_dependence (auxInput5 : ThetaTruncationEstimates) (h : U.S) {P : Ideal U.S} (q : P.IsPrime) (n : h ∉ P) (hPMem13 : (p : U.S) ∈ P) (k : ∀ a ∈ P, (p : U.S) ∣ h * a) :
    ∃ (V : degreeFactor2 p W m) (π : _), harm U V π ∧ V.Db ∧ IsUnit (π h) ∧ ∀ (T : Type) [CommRing T] (u : U.S →+* T), IsAdicComplete (pIdeal p T) T →
      IsUnit (u h) → ∃ z : V.S →+* T, z.comp π = u := by
  obtain ⟨V, π, h1, h2, h3, h4, h5⟩ := (auxInput5 p W m U w).2.2.2.2.1 h
  have i : ∀ a, (p : V.S) ∣ π a → a ∈ P := fun a c => (h4 a c).elim fun k c =>
    (q.mem_or_mem (P.mem_of_dvd c hPMem13)).resolve_left fun u => n (q.mem_of_pow_mem _ u)
  have j : ∀ a b k, (p : V.S) ∣ π h ^ k * b - π a → a ∈ P → b ∈ pIdeal p V.S := fun a b l c u => mem_span_singleton.2
    ((h2.pow l).dvd_mul_left.1 ((dvd_sub_left (h2.dvd_mul_left.1 (map_mul π h a ▸ p_dvd_map_of_p_dvd π (k a u)))).1 c))
  refine ⟨V, π, h1, ⟨fun t => q.ne_top ((Ideal.eq_top_iff_one _).2 (i 1 (mem_span_singleton.1 (t.ge trivial)))), fun {a b} c => ?_⟩, h2,
    fun T _ u c t => (h5 T u c t).exists⟩
  obtain ⟨a', k, ha⟩ := h3 a
  obtain ⟨b', l, hb⟩ := h3 b
  refine (q.mem_or_mem (i (a' * b') ?_)).imp (j _ _ _ ha) (j _ _ _ hb)
  convert dvd_sub (dvd_sub ((mem_span_singleton.1 c).mul_left (π h ^ k * π h ^ l)) (ha.mul_right (π h ^ l * b))) (hb.mul_left (π a')) using 1
  rw [map_mul]; ring
theorem exists_finite_unit_cover (auxInput5 : ThetaTruncationEstimates) (U : degreeFactor2 p W m) : ∃ (n : ℕ) (ε : Fin n → U.S) (V : Fin n → degreeFactor2 p W m) (π : ∀ i, U.S →+* (V i).S),
    (∀ (A : Type) [CommRing A] (z : U.S →+* A), TorsionApproximation p A → (pIdeal p A).IsMaximal → ∃ i, IsUnit (z (ε i))) ∧ ∀ i, harm U (V i) (π i) ∧ (V i).Db ∧ ∀ (T : Type) [CommRing T] (u : U.S →+* T),
      IsAdicComplete (pIdeal p T) T → IsUnit (u (ε i)) → ∃ z : (V i).S →+* T, z.comp (π i) = u := by
  obtain ⟨n, ε, o, pr⟩ := (auxInput5 p W m U w).2.2.2.2.2
  choose V π a b _ c using fun i => compare_of_coordinate_dependence w auxInput5 (ε i) (pr i) (fun u => (pr i).ne_top (Ideal.eq_top_of_isUnit_mem _
    (add_mem (Ideal.subset_span (.inr rfl)) u) (by rw [sub_add_cancel]; exact isUnit_one))) (Ideal.subset_span (by simp)) fun a u => by
      obtain ⟨x, y, rfl⟩ := Ideal.mem_span_pair.1 u
      exact ⟨ε i * x, by linear_combination (-y) * (o.idem i).eq⟩
  refine ⟨n, ε, V, π, fun A _ z q r => ?_, fun i => ⟨a i, b i, c i⟩⟩
  by_contra k
  refine r.ne_top ((Ideal.eq_top_iff_one _).2 (mem_span_singleton.2 ?_))
  rw [← map_one z, ← o.complete, map_sum]
  exact Finset.dvd_sum fun i _ => by_contra fun t => k ⟨i, isUnit_of_not_p_dvd q r t⟩
theorem saturated_of_chart_point (auxInput5 : NormalizedThetaEstimates) (d : U.Db) {z θ} (s : z ∈ U.coefficientSpace) (h : U.ExponentVector z θ) : IsSaturated2 p θ := fun r c => by
  obtain ⟨t, a, b⟩ := (auxInput5 p W m U w z s).2 θ h r 0 (Ideal.span_mono (by simp) (mem_span_singleton.2 c))
  rw [Ideal.span_pair_comm, Ideal.span_insert_zero] at b
  exact mem_span_singleton.1 ((d.mem_or_mem b).resolve_left fun u =>
    w.2.2.1.ne_top (Ideal.eq_top_of_isUnit_mem _ (PureShimura2.IsPrimrecBoundedIndex.span_le_comap z u) a))
theorem exists_common_refinement (quarterMin : AdmissibleExtension) (auxInput5 : ChartDerivationBasis) {ι : Type} (V : ι → degreeFactor2 p W m) (π : ∀ i, U.S →+* (V i).S) (h : ∀ i, harm U (V i) (π i)) (s : Finset ι) :
    ∃ (T : degreeFactor2 p W m) (τ : U.S →+* T.S) (ρ : ∀ i ∈ s, (V i).S →+* T.S), harm U T τ ∧ (∀ i a, (ρ i a).comp (π i) = τ) ∧
      ∀ (A : Type) [CommRing A] (u : U.S →+* A) (v : ∀ i, (V i).S →+* A), IsAdicComplete (pIdeal p A) A → (∀ i, (v i).comp (π i) = u) →
        ∃ z : T.S →+* A, z.comp τ = u ∧ ∀ i a, z.comp (ρ i a) = v i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨U, .id _, fun _ a => absurd a (by simp), harm.refl4, by simp, fun A _ u _ _ _ => ⟨u, rfl, by simp⟩⟩
  | insert j s n ih =>
    obtain ⟨T, τ, ρ, a, b, c⟩ := ih
    obtain ⟨T', α, β, d, -, e, f⟩ := pairing5 w quarterMin auxInput5 a (h j)
    have : ∀ i ∈ insert j s, ∃ r : (V i).S →+* T'.S, r.comp (π i) = α.comp τ ∧ ∀ (A : Type) [CommRing A] (v : ∀ i, (V i).S →+* A)
        (z : T'.S →+* A), (∀ i a, (z.comp α).comp (ρ i a) = v i) → z.comp β = v j → z.comp r = v i := fun i k => by
      rcases Finset.mem_insert.1 k with rfl | k
      exacts [⟨β, e, fun _ _ _ _ _ t => t⟩, ⟨α.comp (ρ i k), by rw [RingHom.comp_assoc, b], fun _ _ _ _ t _ => t i k⟩]
    choose r r1 r2 using this
    refine ⟨T', α.comp τ, r, a.comp d, r1, fun A _ u v k l => ?_⟩
    obtain ⟨z, hOneLeZ2, dvd_of_hat_eq_zero⟩ := c A u v k l
    obtain ⟨y, rfl, y2⟩ := f A z (v j) k ((l j).trans hOneLeZ2.symm)
    exact ⟨y, hOneLeZ2, fun i a => r2 i a A v y dvd_of_hat_eq_zero y2⟩
theorem exists_derivation_pushforward (auxInput5 : ChartDerivationBasis) (θ : U.S →+* A) (h : IsHausdorff (pIdeal p A) A) (δ : Fin m → right2 A)
    (k : ∀ i l, δ i (θ (U.t l)) = if i = l then 1 else 0) (d : right2 U.S) : ∃ d' : right2 A, ∀ f, d' (θ f) = θ (d f) := by
  obtain ⟨-, c, -, b, -⟩ := auxInput5 p W m U w
  refine ⟨∑ i, θ (d (U.t i)) • δ i, fun f => ?_⟩
  rw [b A θ _ h, show d f = _ from b U.S (.id _) d U.pad.2.toIsHausdorff f, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul]
  exact congrArg _ ((congrFun (map_sum Derivation.coeFnAddMonoidHom (fun i => θ (d (U.t i)) • δ i) Finset.univ) _).trans (by simp [k]))
theorem derivation_coeff_zero (auxInput5 : ChartDerivationBasis) (θ : U.S →+* A) (h : IsHausdorff (pIdeal p A) A) (d : right2 A) (c : W) : d (θ (U.j c)) = 0 := by
  obtain ⟨-, δ, a, b, -⟩ := auxInput5 p W m U w
  rw [b A θ d h]; simp [(a _).1]
theorem saturated_of_etale_coordinates (d : U.Db) [IsDomain (R ⧸ pIdeal p R)] {t : Fin m → R} {x : R →+* U.S} (k : ∀ i, x (t i) = U.t i)
    (h : ∃ f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ pIdeal p R, f.Etale ∧ ∀ i, f (.X i) = mk _ (t i)) : IsSaturated2 p x := fun r c => by
  obtain ⟨f, f1, f2⟩ := h
  obtain ⟨g, g1, g2⟩ := U.intervalProjection2
  haveI : Fact p.Prime := ⟨w.1⟩
  haveI := w.2.2.1
  have ker : RingHom.ker (MvPolynomial.map (σ := Fin m) (mk (pIdeal p W))) = pIdeal p (MvPolynomial (Fin m) W) := by
    rw [MvPolynomial.ker_map, Ideal.mk_ker, Ideal.map_span, Set.image_singleton, map_natCast]
  haveI : (pIdeal p (MvPolynomial (Fin m) W)).IsPrime := ker ▸ RingHom.ker_isPrime _
  haveI := CharP.quotient W p fun u => w.2.2.1.ne_top (Ideal.span_singleton_eq_top.2 u)
  haveI := RingHom.ker_isPrime (mapModP (p := p) x)
  refine mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 ((prime_eq_bot_of_comap_le_ker f1 (Q := RingHom.ker (mapModP x)) fun a u => ?_).le
    (Ideal.Quotient.eq_zero_iff_mem.2 (mem_span_singleton.2 c) : mapModP x (mk _ r) = 0)))
  obtain ⟨a, rfl⟩ := MvPolynomial.map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective a
  have e : ((mapModP x).comp f).comp (MvPolynomial.map (Int.castRingHom _)) = (g.comp (mk _)).comp (MvPolynomial.map (Int.castRingHom _)) :=
    MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun i => by simp [g2, f2, k]
  have := ker.ge (Ideal.Quotient.eq_zero_iff_mem.1 ((injective_iff_map_eq_zero g).1 (etale_injective_of_domain g1) _
    ((DFunLike.congr_fun e a).symm.trans u)))
  rw [RingHom.mem_ker, MvPolynomial.map_map, Subsingleton.elim ((mk (pIdeal p W)).comp _)
    ((ZMod.castHom dvd_rfl (W ⧸ pIdeal p W)).comp (Int.castRingHom _)), ← MvPolynomial.map_map] at this
  rw [(injective_iff_map_eq_zero _).1 (MvPolynomial.map_injective _ (RingHom.injective _)) _ this]
  exact zero_mem _
theorem exists_int_lift_of_reduction (ex : liftExists4) (el : liftingProperty) {π} (a : harm U V π) (s : IsSaturated2 p π) (C : Subring R) (c : C.subtype.Etale) (y : R →+* V.S ⧸ pIdeal p V.S)
    (h : ∀ r ∈ C, ∃ u, y r = mk _ (π u)) : ∃ (T : degreeFactor2 p W m) (τ : U.S →+* T.S) (l : T.S →+* V.S), harm U T τ ∧ l.comp τ = π ∧
      (∀ r, ∃ v, y r = mk _ (l v)) ∧ ∀ Z : Subring (V.S ⧸ pIdeal p V.S), (∀ u, mk _ (π u) ∈ Z) → (∀ r, y r ∈ Z) → ∀ v, mk _ (l v) ∈ Z := by
  obtain ⟨χ, hχ⟩ := branchSelector s (y.comp C.subtype) fun r => h r.1 r.2
  letI := χ.toAlgebra
  letI := (y.comp C.subtype).toAlgebra
  haveI : Algebra.Etale C R := c
  have intervalProjection2 : (algebraMap (U.S ⧸ pIdeal p U.S) ((U.S ⧸ pIdeal p U.S) ⊗[C] R)).Etale := RingHom.etale_algebraMap.2 inferInstance
  obtain ⟨B, _, i, q, hScaledLe, hTagCapacity, hIndexCard, hCostLe⟩ := ex p U.S _ _ U.pad.1 intervalProjection2
  let M := Algebra.TensorProduct.productMap (R := C) ⟨mapModP π, DFunLike.congr_fun hχ⟩ ⟨y, fun _ => rfl⟩
  have hM : ∀ u r, M (u ⊗ₜ r) = mapModP π u * y r := fun _ _ => rfl
  obtain ⟨l, ⟨l1, hL⟩, -⟩ := el p U.S B V.S i w.1 hScaledLe (etaleModP_of_etale_reduction intervalProjection2 hTagCapacity hIndexCard hCostLe) _ V.pad.2 (Ideal.mem_span_singleton_self _) π
    (M.toRingHom.comp q) (by
      rw [RingHom.comp_assoc, hCostLe]
      exact RingHom.ext fun u => (hM (mk _ u) 1).trans (by rw [map_one, mul_one]; rfl))
  have hMkEq : ∀ v, mk _ (l v) = M (q v) := DFunLike.congr_fun l1
  refine ⟨U.up i hScaledLe (etaleModP_of_etale_reduction intervalProjection2 hTagCapacity hIndexCard hCostLe), i, l, ⟨rfl, fun _ => rfl⟩, hL, fun r => (hTagCapacity (1 ⊗ₜ r)).imp fun v e =>
    ((hMkEq v).trans (by rw [e, hM, map_one, one_mul])).symm, fun Z hOneLeZ2 dvd_of_hat_eq_zero v => (congrArg (· ∈ Z) (hMkEq v)).mpr ?_⟩
  generalize q v = t
  induction t with
  | tmul u r => obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u; exact mul_mem (hOneLeZ2 u) (dvd_of_hat_eq_zero r)
  | add u v a b => rw [map_add]; exact add_mem a b
omit w
theorem etale_coordinate_ring_properties {t : Fin m → R} (h : ∃ f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ pIdeal p R, f.Etale ∧ ∀ i, f (.X i) = mk _ (t i)) :
    isEtaleModP p (MvPolynomial.eval₂Hom (Int.castRingHom R) t) := by
  obtain ⟨f, f1, f2⟩ := h
  let ε := (Ideal.quotEquivOfEq (show pIdeal p (MvPolynomial (Fin m) ℤ) = RingHom.ker (MvPolynomial.map (Int.castRingHom (ZMod p))) by
    rw [MvPolynomial.ker_map, ZMod.ker_intCastRingHom, Ideal.map_span, Set.image_singleton, map_natCast])).trans
    (RingHom.quotientKerEquivOfSurjective (MvPolynomial.map_surjective _ ZMod.intCast_surjective))
  exact ⟨f.comp ε.toRingHom, RingHom.Etale.respectsIso.2 f ε f1, MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun i => by
    show f (MvPolynomial.map (Int.castRingHom (ZMod p)) (.X i)) = mk _ (MvPolynomial.eval₂Hom _ t (.X i))
    rw [MvPolynomial.map_X, MvPolynomial.eval₂Hom_X', f2]⟩

variable {n l m' : ℕ} {H : WeightedLieData n l} {μ : Fin l → ℤ} {R' : Type} [CommRing R'] {θ : A →+* B} {g : SquareMatrix n A}
theorem derivation_relation_of_injective {a : LocalAlgebraicChart n m R} {b : LocalAlgebraicChart n m' R'} (i : Function.Injective θ) {d : right2 A} {d' : right2 B} (k : ∀ f, d' (θ f) = θ (d f)) {x y}
    (h : isGaugeCompatible H a b d' (θ.comp x) (θ.comp y) (g.map θ)) : isGaugeCompatible H a b d x y g := Matrix.map_injective i (by
  have s : ∀ {m : ℕ} (c : Fin m → A) (v : Fin m → Vec2 n A), θ ∘ (∑ j, c j • v j) = ∑ j, θ (c j) • θ ∘ v j := fun c v =>
    funext fun r => by simp
  simp only [isGaugeCompatible, RingHom.comp_apply, k] at h
  simp only [Matrix.map_add _ (map_add θ), Matrix.map_mul, ← ad_map_ringHom, s]
  rwa [show (g.map d).map θ = (g.map θ).map d' from Matrix.ext fun _ _ => (k _).symm])
theorem lift_exists (G : LatticeModel.TriBits.TaggedIndex H μ A) (i : Function.Injective θ) (h : isAutomorphismMatrix H.L (g.map θ)) : isAutomorphismMatrix H.L g :=
  ⟨(isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right (x := (gᵀ * killingMatrix2 H.L A).det) (by
    rw [← det_mul, show gᵀ * killingMatrix2 H.L A * g = killingMatrix2 H.L A from Matrix.map_injective i (by
      simp only [Matrix.map_mul, killingMatrix_map2, transpose_map]; exact L.harm.killingMatrix2 h.2 (mul_nonsing_inv _ (isUnit_det2 h.1)))]
    exact G.k)), fun x => Matrix.map_injective i (by simp only [Matrix.map_mul, ← ad_map_ringHom, ← map_mulVec_comp3]; exact h.2 _)⟩

end PureShimura2.FrobeniusChartsAndTransfer.centralizerSet
