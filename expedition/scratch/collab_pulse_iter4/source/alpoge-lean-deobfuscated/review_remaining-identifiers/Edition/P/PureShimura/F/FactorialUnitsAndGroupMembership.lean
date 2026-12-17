/- Reading edition
Shows small factorials are units in p-adically complete rings and uses this to transfer
group membership of weight-supported matrices between local rings, residue fields and
fraction fields.
-/

import P.PureShimura.E.EtaleModPChartsAndFrobeniusStructures
import P.PureShimura.W.WeightSupportedMatricesAndGoodPrimes
import P.PureShimura.A.AdicCompletenessOfMultivariatePowerSeries
import P.PureShimura.C.ChevalleyGroupBruhatDecomposition

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.GaloisTorusUnits
open Matrix LatticeModel LatticeModel.TriBits
open Transfer4 (WeightedLieData)
open Lie (isAutomorphismMatrix)
open FiniteGrowthAlgebra (G TaggedSlotIndex IsGoodRing)
variable {n l p c : ℕ} {H : WeightedLieData n l} {μ : Fin l → ℤ} {Λ : FiniteGrowthAlgebra.AuxVar2 l} {A B : Type} [CommRing A] [CommRing B] {g g' : SquareMatrix n A}

theorem factorial_isUnit_of_lt_prime (hp : p.Prime) (h : c < p) (j : (p : A) ∈ (⊥ : Ideal A).jacobson) : IsUnit (c.factorial : A) := by
  obtain ⟨u, v, e⟩ : IsCoprime (p : A) c.factorial :=
    Nat.Coprime.cast (hp.coprime_iff_not_dvd.2 fun d => (hp.dvd_factorial.1 d).not_gt h)
  have := Ideal.mem_jacobson_bot.1 j (-u)
  rw [show (p : A) * -u + 1 = v * c.factorial by linear_combination -e] at this
  exact isUnit_of_mul_isUnit_right this
theorem factorial_le_tensorPow {c' : ℕ} (h : c' ≤ c) (u : IsUnit (c.factorial : A)) : IsUnit (c'.factorial : A) :=
  isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial h)) u
theorem factorial_isUnit_map (u : IsUnit (c.factorial : A)) (f : A →+* B) : IsUnit (c.factorial : B) := map_natCast f _ ▸ u.map f
theorem bounded_descent_of_flatness (u : IsUnit (c.factorial : A)) : FiniteGrowthAlgebra.withinBounds c (⊤ : Subring A) := let ⟨b, e⟩ := u.exists_left_inv; ⟨b, trivial, e⟩
theorem base_scale_input (P : TorsionApproximation p A) : (p : A) ∈ (⊥ : Ideal A).jacobson :=
  haveI := P.2; IsAdicComplete.le_jacobson_bot _ (Ideal.mem_span_singleton_self _)
theorem supported_top_iff_automorph : isLatticeAutomorphism H ⊤ g ↔ isAutomorphismMatrix H.L g := ⟨fun h => h.1, fun h => ⟨h, fun _ _ _ => trivial⟩⟩
theorem isAutomorphism_map (a : isAutomorphismMatrix H.L g) (f : A →+* B) : isAutomorphismMatrix H.L (g.map f) := (map_ringHom2 (supported_top_iff_automorph.2 a) f).1
theorem mem_subfamily_iff {S} : g ∈ TaggedSlotIndex H A S ↔ SubFamily H S g := forall₂_congr fun _ _ => not_imp_comm
theorem mem_kernel_lattice_iff {v} : v ∈ FiniteGrowthAlgebra.hPrimeCase ⊤ μ ↔ v ⬝ᵥ μ = 0 := ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
theorem inv_mem7 (γ : FiniteGrowthAlgebra.TaggedIndex H A) (h : g ∈ G H Λ ⊤) : g⁻¹ ∈ G H Λ ⊤ :=
  let ⟨_, a, e, _⟩ := γ.G_le_units h; inv_eq_right_inv e ▸ a
theorem supported_of_mem_group (γ : FiniteGrowthAlgebra.TaggedIndex H A) (h : g ∈ G H Λ ⊤) : isLatticeAutomorphism H Λ g := ⟨γ.mem_lieAut_of_mem_G h, mem_subfamily_iff.1 (γ.G_le_heightSubmodule h).2⟩

structure isDefinedAtLevel (H : WeightedLieData n l) (c : ℕ) : Prop where
  std_properties : ∀ (R : Type) [CommRing R], IsUnit (c.factorial : R) → IsGoodRing H R ∧ FiniteGrowthAlgebra.SecondAuxIndex.AdmissibleRing H R
  loc : ∀ (R : Type) [CommRing R] [IsLocalRing R], IsUnit (c.factorial : R) → ∀ g : SquareMatrix n R, isAutomorphismMatrix H.L g →
    ∀ (F : Type) [Field F] (f : R →+* F), g.map f ∈ G H ⊤ (⊤ : Subring F) → g ∈ G H ⊤ (⊤ : Subring R)
theorem selectByKeyOrder (h : FiniteGrowthAlgebra.domainAutomorphismProperties) (σ : FiniteGrowthAlgebra.Std H) : ∃ c, 0 < c ∧ isDefinedAtLevel H c := by
  obtain ⟨c, c0, hc⟩ := h n l H σ
  obtain ⟨𝒟, -, hD⟩ := hc ⊤
  obtain ⟨c', -, std_properties⟩ := σ.std_properties
  refine ⟨c + c', by omega, std_properties _ (by omega), fun R _ _ u g a F _ f hf => ?_⟩
  have γ := (std_properties _ (by omega) R u).1
  have v : IsUnit (c.factorial : R) := factorial_le_tensorPow (by omega) u
  obtain ⟨δ, ⟨d, k, hk, e⟩, -⟩ := (hD R (bounded_descent_of_flatness v) g).1 a
  obtain ⟨δ₁, ⟨d₁, k₁, hk₁, e₁⟩, -⟩ := (hD R (bounded_descent_of_flatness v) 1).1 (isLatticeAutomorphism_one (Λ := ⊤)).1
  rw [FiniteGrowthAlgebra.K_eq_G_top γ.two] at hk hk₁
  have t : ∀ {δ : SquareMatrix n ℤ} {g k : SquareMatrix n R}, (c.factorial : R) • g = δ.map Int.cast * k →
      (c.factorial : F) • g.map f = δ.map Int.cast * k.map f := fun e => Matrix.ext fun i j => by
    simpa [mul_apply] using congrArg f (congrFun₂ e i j)
  obtain rfl : δ = δ₁ := ((hD F (bounded_descent_of_flatness (factorial_isUnit_map v f)) _).1 (isAutomorphism_map a f)).unique
    ⟨d, _, FiniteGrowthAlgebra.K_eq_G_top (γ.map f).two ▸ FiniteGrowthAlgebra.map_mem_group f γ.two hk, t e⟩
    ⟨d₁, _, FiniteGrowthAlgebra.K_eq_G_top (γ.map f).two ▸ mul_mem (FiniteGrowthAlgebra.map_mem_group f γ.two hk₁) hf, by
      rw [RingHom.mapMatrix_apply, ← Matrix.mul_assoc, ← t e₁, Matrix.map_one _ (map_zero f) (map_one f), smul_mul_assoc, one_mul]⟩
  obtain ⟨k', hk', e', -⟩ := γ.toTaggedIndex.G_le_units hk₁
  have : g = k' * k := smul_left_cancel_of_isRegular v.isRegular (by
    rw [e, ← one_mul (k' * k), ← smul_mul_assoc, e₁, mul_assoc, ← mul_assoc k₁, e', one_mul])
  exact this ▸ mul_mem hk' hk
theorem isDefinedAtLevel.mono (κ : isDefinedAtLevel H c) {c' : ℕ} (h : c ≤ c') : isDefinedAtLevel H c' :=
  ⟨fun R _ u => κ.std_properties R (factorial_le_tensorPow h u), fun R _ _ u => κ.loc R (factorial_le_tensorPow h u)⟩
theorem level2 [IsLocalRing A] (γ : IsGoodRing H A) (δ : FiniteGrowthAlgebra.SecondAuxIndex.AdmissibleRing H A) (h : g ∈ G H ⊤ ⊤) (a : isLatticeAutomorphism H (FiniteGrowthAlgebra.hPrimeCase ⊤ μ) g) :
    g ∈ G H (FiniteGrowthAlgebra.hPrimeCase ⊤ μ) ⊤ := by
  have s := mem_subfamily_iff.2 a.2
  obtain ⟨u, hu, u', hu', m, hm, e⟩ := γ.bigCell_decomposition_of_unit_lead δ h (FiniteGrowthAlgebra.isUnit_lead (ν := μ) (mul_nonsing_inv _ (bounded_det2 a))
    (.inr (FiniteGrowthAlgebra.mem_stabilizers_of_nonneg_graded (FiniteGrowthAlgebra.mem_of_subset2 s fun v z => (mem_kernel_lattice_iff.1 z).ge)).2))
  obtain ⟨v, hvSpec, -, e'⟩ := γ.toTaggedIndex.exists_inv_mem hu
  have hDivTag := (γ.toTaggedIndex.G_le_heightSubmodule hm).2
  have : g - m = m * (u' - 1) - (v - 1) * g := by
    rw [sub_mul, e, ← mul_assoc, ← mul_assoc, e']; noncomm_ring
  rw [sub_eq_zero.1 (FiniteGrowthAlgebra.eq_zero_of_mem_disjoint (S' := {w | w ⬝ᵥ μ ≠ 0}) (sub_mem s hDivTag) (this ▸ sub_mem
    (FiniteGrowthAlgebra.mul_mem_graded_of_add_mem hDivTag (γ.toTaggedIndex.mem_upper_iff.1 hu').2 fun x a y b => ?_) (FiniteGrowthAlgebra.mul_mem_graded_of_add_mem (γ.toTaggedIndex.mem_upper_iff.1 hvSpec).2 s fun x a y b => ?_))
    fun v a b => b (mem_kernel_lattice_iff.1 a))]
  · exact hm
  · have := mem_kernel_lattice_iff.1 a; have := b.2; simp only [Set.mem_setOf_eq, add_dotProduct]; omega
  · have := mem_kernel_lattice_iff.1 b; have := a.2; rw [dotProduct_neg] at this; simp only [Set.mem_setOf_eq, add_dotProduct]; omega
theorem isDefinedAtLevel.hermitianDomain2 [IsDomain A] (κ : isDefinedAtLevel H c) (u : IsUnit (c.factorial : A)) (a : isAutomorphismMatrix H.L g) {F : Type} [Field F] (f : A →+* F) :
    g.map f ∈ G H ⊤ ⊤ ↔ g.map (algebraMap A (FractionRing A)) ∈ G H ⊤ ⊤ := by
  haveI := RingHom.ker_isPrime f
  let R := Localization.AtPrime (RingHom.ker f)
  have v := factorial_isUnit_map u (algebraMap A R)
  have t : ∀ (K : Type) [Field K] (s : A →+* K), (∀ y : (RingHom.ker f).primeCompl, IsUnit (s y)) →
      (g.map s ∈ G H ⊤ ⊤ ↔ g.map (algebraMap A R) ∈ G H ⊤ ⊤) := fun K _ s hs => by
    have e : (g.map (algebraMap A R)).map (IsLocalization.lift hs) = g.map s := Matrix.ext fun i j => IsLocalization.lift_eq hs _
    exact e ▸ ⟨κ.loc R v _ (isAutomorphism_map a _) K _, FiniteGrowthAlgebra.map_mem_group _ (κ.std_properties R v).1.two⟩
  exact (t F f fun y => Ne.isUnit y.2).trans (t _ _ fun y => Ne.isUnit fun z => y.2 (by
    rw [(injective_iff_map_eq_zero _).1 (IsFractionRing.injective A _) _ z]; exact zero_mem _)).symm
theorem isDefinedAtLevel.paired_common_condition_proof (κ : isDefinedAtLevel H c) (u : IsUnit (c.factorial : A)) (a : isAutomorphismMatrix H.L g) {Q : Ideal A} (q : Q.IsPrime) {F F' : Type} [Field F]
    [Field F'] {f : A →+* F} {f' : A →+* F'} (e : ∀ x ∈ Q, f x = 0) (e' : ∀ x ∈ Q, f' x = 0) (h : g.map f ∈ G H ⊤ ⊤) :
    g.map f' ∈ G H ⊤ ⊤ :=
  (κ.hermitianDomain2 (factorial_isUnit_map u (Ideal.Quotient.mk Q)) (isAutomorphism_map a (Ideal.Quotient.mk Q)) (Ideal.Quotient.lift Q f' e')).2
    ((κ.hermitianDomain2 (factorial_isUnit_map u (Ideal.Quotient.mk Q)) (isAutomorphism_map a (Ideal.Quotient.mk Q)) (Ideal.Quotient.lift Q f e)).1 h)

theorem eq_of_comap_eq2 (h : FiniteGrowthAlgebra.domainAutomorphismProperties) : GroupMembershipDescent := fun _ _ _ σ => let ⟨c, c0, κ⟩ := selectByKeyOrder h σ
  ⟨c, c0, fun _ _ _ hp hc _ _ _ _ _ j a _ _ f hf =>
    ⟨a, fun _ _ f' => (κ.hermitianDomain2 (factorial_isUnit_of_lt_prime hp hc j) a f').2 ((κ.hermitianDomain2 (factorial_isUnit_of_lt_prime hp hc j) a f).1 hf)⟩⟩

end PureShimura2.FrobeniusChartsAndTransfer.GaloisTorusUnits
