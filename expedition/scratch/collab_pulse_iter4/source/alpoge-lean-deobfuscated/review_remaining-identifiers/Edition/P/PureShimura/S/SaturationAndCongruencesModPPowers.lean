/- Reading edition
Studies saturation of point sets under p-divisibility and congruence of matrices modulo
p^k, proving it is an equivalence compatible with products and ring maps, alongside
weight-triangularity and Frobenius compatibility.
-/

import P.PureShimura.P.PadicChartAndGaugeBasicLemmas
import P.PureShimura.W.WeightProjectorAndShiftMatrixAlgebra

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.ChartSaturation
open Matrix LatticeModel LatticeModel.TriBits IsLocalRing
open Ideal (span mem_span_singleton mem_span_singleton_self)
open Ideal.Quotient (mk)
open Transfer4 (WeightedLieData)
open Lie (isAutomorphismMatrix)
variable {p m : ℕ} {R S A B W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing W] {U V : degreeFactor2 p W m}

section
variable (U) (𝒪 : Set (U.S →+* W))
def DivisibleOnPoints (f : U.S) : Prop := ∀ z ∈ U.coefficientSpace, z ∈ 𝒪 → (p : W) ∣ z f
def approxClosure (z : U.S →+* W) : Prop := ∀ f, DivisibleOnPoints U 𝒪 f → (p : W) ∣ z f
def SameWeightHeightLe (z : U.S →+* W) : Prop := ∃ h, ¬ (p : W) ∣ z h ∧ ∀ f, DivisibleOnPoints U 𝒪 f → (p : U.S) ∣ h * f
variable {U 𝒪} {𝒪' : Set (U.S →+* W)} {z : U.S →+* W}
theorem prob (q : (pIdeal p A).IsPrime) {a b : A} (h : (p : A) ∣ a * b) (k : ¬ (p : A) ∣ a) : (p : A) ∣ b :=
  mem_span_singleton.1 ((q.mem_or_mem (mem_span_singleton.2 h)).resolve_left (mt mem_span_singleton.1 k))
theorem approxClosure.ex (c : approxClosure U 𝒪 z) {h} (k : ¬ (p : W) ∣ z h) : ∃ y ∈ U.coefficientSpace, y ∈ 𝒪 ∧ ¬ (p : W) ∣ y h :=
  by_contra fun n => k (c h fun y s o => by_contra fun u => n ⟨y, s, o, u⟩)
theorem approxClosure.exists_witness (c : approxClosure U 𝒪 z) : SameWeightHeightLe U 𝒪' z → ∃ y ∈ U.coefficientSpace, y ∈ 𝒪 ∧ SameWeightHeightLe U 𝒪' y := fun ⟨h, a, b⟩ =>
  let ⟨y, s, o, u⟩ := c.ex a; ⟨y, s, o, h, u, b⟩
variable (w : IsPadicHenselRing p W)
include w
theorem SameWeightHeightLe.valClosure : SameWeightHeightLe U 𝒪 z → approxClosure U 𝒪 z := fun ⟨_, a, b⟩ f v => prob w.2.2.1.isPrime (map_mul z _ f ▸ p_dvd_map_of_p_dvd z (b f v)) a
variable (auxInput5 : ThetaTruncationEstimates)
include auxInput5
theorem co (z : U.S →+* W) : ∃ ε, ∃ P : Ideal U.S, ¬ (p : W) ∣ z ε ∧ P.IsPrime ∧ ∀ f, f ∈ P ↔ (p : U.S) ∣ ε * f := by
  obtain ⟨-, -, -, -, -, n, ε, o, q⟩ := auxInput5 p W m U w
  obtain ⟨i, hi⟩ : ∃ i, z (ε i) ∉ pIdeal p W := not_forall.1 fun h => w.2.2.1.ne_top ((Ideal.eq_top_iff_one _).2 (by
    rw [← map_one z, ← o.complete, map_sum]; exact sum_mem fun i _ => h i))
  exact ⟨ε i, _, mt mem_span_singleton.2 hi, q i, fun f => Ideal.mem_span_pair.trans ⟨fun ⟨a, b, e⟩ =>
    ⟨ε i * a, by linear_combination (-ε i) * e - b * (o.idem i).eq⟩, fun ⟨c, e⟩ => ⟨c, f, by linear_combination -e⟩⟩⟩
theorem approxClosure.sameWeightHeightLe_of_closure (c : approxClosure U 𝒪' z) (k : ∀ y ∈ U.coefficientSpace, y ∈ 𝒪' → SameWeightHeightLe U 𝒪 y) : SameWeightHeightLe U 𝒪 z := by
  obtain ⟨ε, P, a, q, e⟩ := co w auxInput5 z
  obtain ⟨y, s, o, u⟩ := c.ex a
  obtain ⟨h, b, d⟩ := k y s o
  exact ⟨ε, a, fun f v => (e f).1 ((q.mem_or_mem ((e _).2 ((d f v).mul_left ε))).resolve_left fun t =>
    b (prob w.2.2.1.isPrime (map_mul y ε h ▸ p_dvd_map_of_p_dvd y ((e h).1 t)) u))⟩
theorem fin {ι : Type} [Fintype ι] {𝒪 : ι → Set (U.S →+* W)} (d : U.Lower2 {y | ∃ i, y ∈ 𝒪 i}) (z : U.S →+* W) : ∃ i, SameWeightHeightLe U (𝒪 i) z := by
  obtain ⟨ε, P, a, q, e⟩ := co w auxInput5 z
  by_contra n
  choose f v u using fun i => show ∃ f, DivisibleOnPoints U (𝒪 i) f ∧ f ∉ P from by_contra fun t =>
    n ⟨i, ε, a, fun f v => (e f).1 (by_contra fun s => t ⟨f, v, s⟩)⟩
  obtain ⟨i, -, h⟩ := Ideal.IsPrime.prod_mem_iff.1 ((e (∏ i, f i)).2 ((d _ fun y s ⟨i, o⟩ =>
    (v i y s o).trans (map_dvd y (Finset.dvd_prod_of_mem f (Finset.mem_univ i)))).mul_left ε))
  exact u i h
variable (hPt : ChartSectionDensityFacts) {π : U.S →+* V.S} (a : harm U V π) {y : V.S →+* W}
include hPt a
theorem pull : SameWeightHeightLe U 𝒪 (y.comp π) → SameWeightHeightLe V {z | z.comp π ∈ 𝒪} y := fun ⟨h, b, c⟩ => ⟨π h, b, fun f v =>
  ((hPt p W m U w).2 V π a).1 {z | z ∈ 𝒪 ∨ (p : W) ∣ z h} (fun g k => (auxInput5 p W m U w).2.2.2.1 g fun z s _ => by_contra fun n =>
    n (k z s (.inr (prob w.2.2.1.isPrime (by
      rw [← map_mul, mul_comm]; exact p_dvd_map_of_p_dvd z (c g fun z s o => k z s (.inl o))) n)))) _ fun z s o => by
    rw [map_mul]
    exact o.elim (fun o => (v z s o).mul_left _) fun o => o.mul_right _⟩
theorem push (d : V.Db) {𝒬} (k : ∀ z ∈ V.coefficientSpace, z ∈ 𝒬 → z.comp π ∈ 𝒪) : SameWeightHeightLe V 𝒬 y → SameWeightHeightLe U 𝒪 (y.comp π) := fun ⟨h, b, c⟩ => by
  obtain ⟨ε, P, u, q, e⟩ := co w auxInput5 (y.comp π)
  have i := (e p).2 (dvd_mul_left _ _)
  obtain ⟨Q, -, -, rfl⟩ := ((hPt p W m U w).2 V π a).2.2.2 P _ q d i fun f t =>
    mem_span_singleton.2 (prob d (map_mul π ε f ▸ p_dvd_map_of_p_dvd π ((e f).1 t)) (mt (p_dvd_map_of_p_dvd y) u))
  exact ⟨ε, u, fun f v => (e f).1 (Q.mem_of_dvd (prob d (c (π f) fun z s o => v _ ((a.comp_j_eq z).trans s) (k z s o)) (mt (p_dvd_map_of_p_dvd y) b))
    (map_natCast π p ▸ i))⟩
end

section
variable (el : liftingProperty) (eps : EtaleDiagonalIdempotent) [IsLocalRing A] (P : TorsionApproximation p A)
include P
theorem pm : pIdeal p A ≤ maximalIdeal A := haveI := P.2
  (IsAdicComplete.le_jacobson_bot _).trans (jacobson_eq_maximalIdeal ⊥ bot_ne_top).le
include el eps
theorem model_hom_ext_of_projection (hp : p.Prime) {η : R →+* S} (c : TorsionApproximation p S) (t : isEtaleModP p η) {x y : S →+* A} (e : x.comp η = y.comp η)
    (r : (residue A).comp x = (residue A).comp y) : x = y := by
  refine (el p R S A η hp c t _ P.2 (mem_span_singleton_self _) (y.comp η) ((mk _).comp y) rfl).unique ⟨RingHom.ext fun s => ?_, e⟩ ⟨rfl, rfl⟩
  obtain ⟨f, f1, f2⟩ := t
  obtain ⟨n, a, b, hEps, h⟩ := eps _ _ f f1
  let q := fun x : S →+* A => Ideal.quotientMap (pIdeal p A) x (PureShimura2.IsPrimrecBoundedIndex.span_le_comap x)
  let ρ : A ⧸ pIdeal p A →+* ResidueField A := Ideal.Quotient.factor (pm P)
  have r' : ρ.comp (q y) = ρ.comp (q x) := Ideal.Quotient.ringHom_ext r.symm
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (∑ l, q x (a l) * q y (b l))
  have : IsUnit u := (residue_ne_zero_iff_isUnit u).1 (by
    have : ρ (mk _ u) = ρ.comp (q x) (∑ l, a l * b l) := by
      rw [hu, map_sum, map_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [map_mul, map_mul, ← DFunLike.congr_fun r' (b l)]; rfl
    rw [hEps, map_one] at this
    exact ne_of_eq_of_ne this one_ne_zero)
  exact sub_eq_zero.1 ((hu ▸ this.map (mk _)).mul_right_eq_zero.1 (h _ (q x) (q y) (Ideal.Quotient.ringHom_ext (by
    rw [RingHom.comp_assoc, RingHom.comp_assoc, f2]; exact congrArg (mk _).comp e)) (mk _ s)))
theorem exists_eq_comp_of_coords (w : IsPadicHenselRing p W) (auxInput5 : ThetaTruncationEstimates) {ι : W →+* A} (s : ∀ x, ∃ a, x - ι a ∈ maximalIdeal A) {y : U.S →+* A} (j : y.comp U.j = ι)
    {τ : Fin m → W} (t : ∀ i, y (U.t i) = ι (τ i)) : ∃ z ∈ U.coefficientSpace, y = ι.comp z := by
  have j' : ∀ a, y (U.j a) = ι a := DFunLike.congr_fun j
  obtain ⟨x, x1, hxSpec⟩ := (auxInput5 p W m U w).2.2.1 _ (RingHom.ker_isMaximal_of_surjective ((residue A).comp y) fun c => by
    obtain ⟨c, rfl⟩ := residue_surjective c
    obtain ⟨a, h⟩ := s c
    exact ⟨U.j a, (congrArg (residue A) (j' a)).trans (Ideal.Quotient.eq.2 h).symm⟩)
  have hxSection : ∀ a, x (U.j a) = a := DFunLike.congr_fun x1
  have k : ∀ f a, residue A (y f) = residue A (ι a) ↔ mk (pIdeal p W) (x f) = mk _ a := fun f a => by
    rw [Ideal.Quotient.eq, ← sub_eq_zero, ← map_sub, ← j', ← map_sub]
    simpa only [Ideal.mem_comap, map_sub x, hxSection, RingHom.mem_ker, RingHom.comp_apply] using SetLike.ext_iff.1 hxSpec (f - U.j a)
  obtain ⟨z, ⟨hzFirst, hzSecond⟩, -⟩ := el p _ _ W _ w.1 U.pad U.intervalProjection2 _ w.2.1.2 (mem_span_singleton_self _) (MvPolynomial.eval τ) ((mk _).comp x)
    (MvPolynomial.ringHom_ext (fun a => by simp [hxSection]) fun i => by simpa using (k _ _).1 (congrArg _ (t i)))
  refine ⟨z, RingHom.ext fun a => by simpa using DFunLike.congr_fun hzSecond (.C a), model_hom_ext_of_projection el eps P w.1 U.pad U.intervalProjection2 ?_
    (RingHom.ext fun f => (k f _).2 (DFunLike.congr_fun hzFirst f).symm)⟩
  rw [RingHom.comp_assoc, hzSecond]
  exact MvPolynomial.ringHom_ext (fun a => by simp [j']) fun i => by simp [t]
end

theorem int (hp : p.Prime) (r : IsRegular (p : A)) (q : (pIdeal p A).IsPrime) {φ : A →+* A} (l : Lift p φ) (s k : ℕ) :
    ∀ y, (p : A) ^ k ∣ y - p ^ s * φ y → ∃ a : ℤ, (p : A) ^ k ∣ y - a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rintro y ⟨c, h⟩
    obtain ⟨a, ⟨x, u⟩, v⟩ : ∃ a : ℤ, (p : A) ∣ y - a ∧ (a : A) = p ^ s * a := by
      rcases s with _ | s
      · have := Fact.mk hp
        have : CharP (pIdeal p A).ResidueField p := (CharP.charP_iff_prime_eq_zero hp).2 (by
          rw [← map_natCast (algebraMap A _), Ideal.algebraMap_residueField_eq_zero]; exact mem_span_singleton_self _)
        obtain ⟨a, e⟩ := (mem_bot_iff_intCast p _).1 ((Subfield.mem_bot_iff_pow_eq_self _ p (x := algebraMap A (pIdeal p A).ResidueField y)).2 (by
          obtain ⟨d, t⟩ := mem_span_singleton.1 (l y)
          rw [← sub_eq_zero, ← map_pow, ← map_sub, Ideal.algebraMap_residueField_eq_zero]
          exact mem_span_singleton.2 ⟨-d - p ^ k * c, by linear_combination -t - h⟩))
        exact ⟨a, mem_span_singleton.1 (Ideal.algebraMap_residueField_eq_zero.1 (by rw [map_sub, map_intCast, e, sub_self])), by simp⟩
      exact ⟨0, ⟨p ^ s * φ y + p ^ k * c, by push_cast; linear_combination h⟩, by simp⟩
    have u' := congrArg φ u
    rw [map_sub, map_intCast, map_mul, map_natCast] at u'
    obtain ⟨b, d, e⟩ := ih x ⟨c, r.1 (show (p : A) * _ = p * _ by linear_combination h - u + p ^ s * u' - v)⟩
    exact ⟨a + p * b, d, by push_cast; linear_combination u + p * e⟩

variable {n l k : ℕ} {H : WeightedLieData n l} {μ : Fin l → ℤ} {g g' g'' f f' G G' ε : SquareMatrix n A} {φ : A →+* A}
theorem congr_iff_map_mk_eq : tailComplementSum p k g g' ↔ (mk (span {(p : A) ^ k})).mapMatrix g = (mk (span {(p : A) ^ k})).mapMatrix g' :=
  ⟨fun h => Matrix.ext fun i j => Ideal.Quotient.eq.2 (h i j), fun h i j => Ideal.Quotient.eq.1 (congrFun₂ h i j)⟩
theorem congrMod_of_eq (h : g = g') : tailComplementSum p k g g' := congr_iff_map_mk_eq.2 (congrArg _ h)
theorem congrMod_symm (h : tailComplementSum p k g g') : tailComplementSum p k g' g := congr_iff_map_mk_eq.2 (congr_iff_map_mk_eq.1 h).symm
theorem congrMod_trans (h : tailComplementSum p k g g') (h' : tailComplementSum p k g' g'') : tailComplementSum p k g g'' := congr_iff_map_mk_eq.2 ((congr_iff_map_mk_eq.1 h).trans (congr_iff_map_mk_eq.1 h'))
theorem congrMod_mul_left (f) (h : tailComplementSum p k g g') : tailComplementSum p k (f * g) (f * g') := congr_iff_map_mk_eq.2 (by rw [map_mul, map_mul, congr_iff_map_mk_eq.1 h])
theorem congrMod_mul_right (f) (h : tailComplementSum p k g g') : tailComplementSum p k (g * f) (g' * f) := congr_iff_map_mk_eq.2 (by rw [map_mul, map_mul, congr_iff_map_mk_eq.1 h])
theorem map22 (z : A →+* B) (h : tailComplementSum p k g g') : tailComplementSum p k (g.map z) (g'.map z) := fun i j =>
  mem_span_singleton.2 ((pow_dvd_map z (mem_span_singleton.1 (h i j))).trans (map_sub z (g i j) (g' i j)).dvd)
theorem weight_eq_of_ne_zero (a : isLatticeAutomorphism H (FiniteGrowthAlgebra.hPrimeCase ⊤ μ) g) {i j} (z : g i j ≠ 0) : H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ :=
  sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (a.2 i j z).2)
theorem isWeightLowerTriangular_of_weightZero (a : isLatticeAutomorphism H (FiniteGrowthAlgebra.hPrimeCase ⊤ μ) g) : isWeightTriangular H μ g := fun _ _ h => by_contra fun z => h.ne (weight_eq_of_ne_zero a z)
theorem weightScaling_commute (a : isLatticeAutomorphism H (FiniteGrowthAlgebra.hPrimeCase ⊤ μ) g) : hCofWeight p H μ A * g = g * hCofWeight p H μ A := Matrix.ext fun i j => by
  rw [hCofWeight, mul_diagonal, diagonal_mul]
  by_cases z : g i j = 0
  · simp [z]
  rw [weight_eq_of_ne_zero a z, mul_comm]
theorem isWeightLowerTriangular_of_contraction : IteratedContraction p H μ k G → isWeightTriangular H μ G := fun ⟨_, a, _, e⟩ => e ▸ isWeightTriangular_mul (diagonal_isWeightLowerTriangular _) (isWeightLowerTriangular_of_weightZero a)
theorem contraction_weightScaling : IteratedContraction p H μ k (hCofWeight p H μ A) := ⟨1, isLatticeAutomorphism_one, congrMod_of_eq rfl, (mul_one _).symm⟩
theorem contraction_map (z : A →+* B) : IteratedContraction p H μ k G → IteratedContraction p H μ k (G.map z) := fun ⟨_, a, c, e⟩ =>
  ⟨_, map_ringHom2 a z, congrMod_trans (map22 z c) (congrMod_of_eq (map_one z.mapMatrix)), by rw [e, Matrix.map_mul, pScaling_map]⟩
theorem contraction_conj (a : isLatticeAutomorphism H (FiniteGrowthAlgebra.hPrimeCase ⊤ μ) g) : IteratedContraction p H μ k G → IteratedContraction p H μ k (g * G * g⁻¹) := fun ⟨_, b, c, e⟩ =>
  ⟨_, bounded_mul4 (bounded_mul4 a b) (nonsing_inv a), congrMod_trans (congrMod_mul_right _ (congrMod_mul_left _ c)) (congrMod_of_eq (by rw [mul_one, mul_nonsing_inv _ (bounded_det2 a)])), by
    simp only [e, ← mul_assoc, weightScaling_commute a]⟩
theorem mul_index_eq_index_mul_shift (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (a : isWeightTriangular H μ f) : f * hCofWeight p H μ A = hCofWeight p H μ A * scaleByWeightDiffPower p H μ f := Matrix.ext fun i j => by
  rw [hCofWeight, mul_diagonal, diagonal_mul, scaleByWeightDiffPower, of_apply]
  by_cases c : H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ
  · simp [a i j c]
  have := abs_le.1 (w i); have := abs_le.1 (w j)
  rw [mul_comm, ← mul_assoc, ← pow_add]
  congr 2; omega
def intMatrixCast3 (A : Type) [CommRing A] (x : SquareMatrix n (ZMod (p ^ k))) : SquareMatrix n A := x.map fun c => ((c.cast : ℤ) : A)
theorem castMatrix_map (z : A →+* B) (x : SquareMatrix n (ZMod (p ^ k))) : (intMatrixCast3 A x).map z = intMatrixCast3 B x := Matrix.ext fun _ _ => map_intCast z _
variable (hp : p.Prime) (P : TorsionApproximation p A) (ignoreExtra : Lift p φ)
include hp P ignoreExtra
theorem preserves_pairing_of_additivity (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (q : (pIdeal p A).IsPrime) (s : IteratedContraction p H μ k G) (s' : IteratedContraction p H μ k G') (a : isWeightTriangular H μ f)
    (c : Intertwining2 φ G G' f) : ∃ x : SquareMatrix n (ZMod (p ^ k)), tailComplementSum p k f (intMatrixCast3 A x) := by
  obtain ⟨u, -, u1, rfl⟩ := s
  obtain ⟨v, -, v1, rfl⟩ := s'
  rw [Intertwining2, ← mul_assoc, mul_index_eq_index_mul_shift w (isWeightTriangular_map a φ), mul_assoc, mul_assoc] at c
  have := congrMod_trans (congrMod_trans (congrMod_symm (congrMod_mul_right f v1)) (congrMod_of_eq (pScaling_mul_left_cancel P.1 c))) (congrMod_mul_left _ u1)
  rw [one_mul, mul_one] at this
  choose x h using fun i j => int hp P.1 q ignoreExtra _ k _ (mem_span_singleton.1 (this i j))
  refine ⟨of fun i j => x i j, fun i j => mem_span_singleton.2 ?_⟩
  have := map_dvd (Int.castRingHom A) ((ZMod.intCast_zmod_eq_zero_iff_dvd (x i j - ZMod.cast (x i j : ZMod (p ^ k))) (p ^ k)).1 (by simp))
  simp only [Nat.cast_pow, map_pow, map_natCast, map_sub, eq_intCast] at this
  exact (dvd_add (h i j) this).trans (sub_add_sub_cancel _ _ _).dvd
variable (o : p ≠ 2) {a : LocalAlgebraicChart n m R} (ok : a.withinBounds p H μ ⊤) {σ : W →+* W}
include o ok
omit ignoreExtra
theorem uniformization_matrix_unique {x} : IsLiftCompatible p H a φ x G → IsLiftCompatible p H a φ x G' → G = G' := fun ⟨_, t, e⟩ ⟨_, t', e'⟩ => by
  rw [e, e', ((PureShimura2.IsPrimrecBoundedIndex.withinBounds_zero ok).exists_unique_transport hp (PureShimura2.IsPrimrecBoundedIndex.isChartPlace_span_p hp o P) t.1).unique t t']
theorem isUnit_uniformization_map {x} (h : IsLiftCompatible p H a φ x G) (u : IsUnit (weightOneMinor H μ G)) : IsUnit (weightOneMinor H μ (a.G.map x)) := by
  obtain ⟨Y, t, rfl⟩ := h
  have c : tailComplementSum p 1 Y 1 := fun i j => mem_span_singleton.2
    ((pow_one (p : A)).symm ▸ ((PureShimura2.IsPrimrecBoundedIndex.withinBounds_zero ok).transport_weight_and_congr hp (PureShimura2.IsPrimrecBoundedIndex.isChartPlace_span_p hp o P) t.1 t).2 i j)
  refine isUnit_of_p_dvd_sub_unit P.2 u (pow_one (p : A) ▸ mem_span_singleton.1 (Ideal.Quotient.eq.1 ?_))
  rw [← weightMinor_map, ← weightMinor_map]
  exact congrArg _ (congr_iff_map_mk_eq.1 (congrMod_trans (congrMod_of_eq (one_mul _).symm) (congrMod_mul_right _ (congrMod_symm c))))
theorem commutesWithFrobenius_of_uniformization (I : LiftingInputData p H μ σ k a U) {z : U.S →+* A} (h : IsLiftCompatible p H a φ (z.comp I.x) G) (e : z.comp I.c.φ = φ.comp z) :
    Intertwining2 φ G (I.c.G.map z) (I.e.map z) :=
  let ⟨_, b, c⟩ := I.fr.2.2.2
  uniformization_matrix_unique hp P o ok (uniformization_map b e) h ▸ commutesWithCalc_map2 c e

end PureShimura2.FrobeniusChartsAndTransfer.ChartSaturation
