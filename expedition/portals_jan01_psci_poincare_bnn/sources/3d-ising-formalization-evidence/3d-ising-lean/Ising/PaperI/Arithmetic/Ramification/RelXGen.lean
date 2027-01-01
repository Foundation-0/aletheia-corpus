import Ising.PaperI.Arithmetic.Ramification.RelBase

/-!
# Transport of the different and of ramification indices along ring isomorphisms

Generic tools for `CombRDRel.lean`: for compatible ring isomorphisms `A ≃ A'`, `B ≃ B'` of
extensions of Dedekind domains, the different ideal, the multiplicity of a prime in it and the
ramification index are carried over; the maxima over the height-one primes agree.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open IsDedekindDomain

/-- A ring isomorphism induces a multiplicative isomorphism of the monoids of ideals. -/
def combRD_rel_idealEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    Ideal R ≃* Ideal S where
  toFun I := I.map e
  invFun J := J.map e.symm
  left_inv I := Ideal.map_of_equiv e
  right_inv J := by
    have h := Ideal.map_of_equiv (I := J) e.symm
    rwa [RingEquiv.symm_symm] at h
  map_mul' I J := Ideal.map_mul _ I J

/-- A ring isomorphism induces a bijection of the height-one primes. -/
def combRD_rel_hosEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    HeightOneSpectrum R ≃ HeightOneSpectrum S where
  toFun P := ⟨P.asIdeal.map e, Ideal.map_isPrime_of_equiv e,
    fun h ↦ P.ne_bot ((Ideal.map_eq_bot_iff_of_injective e.injective).mp h)⟩
  invFun Q := ⟨Q.asIdeal.map e.symm, Ideal.map_isPrime_of_equiv e.symm,
    fun h ↦ Q.ne_bot ((Ideal.map_eq_bot_iff_of_injective e.symm.injective).mp h)⟩
  left_inv P := HeightOneSpectrum.ext (Ideal.map_of_equiv e)
  right_inv Q := HeightOneSpectrum.ext (by
    have h := Ideal.map_of_equiv (I := Q.asIdeal) e.symm
    rwa [RingEquiv.symm_symm] at h)

/-- The ideal of `combRD_rel_hosEquiv`. -/
theorem combRD_rel_hosEquiv_asIdeal {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (P : HeightOneSpectrum R) : (combRD_rel_hosEquiv e P).asIdeal = P.asIdeal.map e := rfl

/-- **Transport of the different** along compatible ring isomorphisms `A ≃ A'`, `B ≃ B'`. -/
theorem combRD_rel_different_map {A B A' B' K L : Type*} [CommRing A] [CommRing B]
    [CommRing A'] [CommRing B'] [Field K] [Field L] [Algebra A B] [Algebra A' B'] [Algebra A K]
    [Algebra B L] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [IsScalarTower A B L]
    [IsDomain A] [IsFractionRing A K] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [IsIntegralClosure B A L] [IsIntegrallyClosed A] [IsDedekindDomain B]
    [Module.IsTorsionFree A B] [IsFractionRing B L]
    [IsDomain A'] [IsIntegrallyClosed A'] [IsDedekindDomain B'] [Module.IsTorsionFree A' B']
    (eA : A ≃+* A') (eB : B ≃+* B')
    (h : ∀ a : A, eB (algebraMap A B a) = algebraMap A' B' (eA a)) :
    differentIdeal A' B' = (differentIdeal A B).map eB := by
  let : Algebra A' K := ((algebraMap A K).comp eA.symm.toRingHom).toAlgebra
  let : Algebra B' L := ((algebraMap B L).comp eB.symm.toRingHom).toAlgebra
  let : Algebra A' L := ((algebraMap A L).comp eA.symm.toRingHom).toAlgebra
  have h' : ∀ a' : A', eB.symm (algebraMap A' B' a') = algebraMap A B (eA.symm a') := by
    intro a'
    rw [RingEquiv.symm_apply_eq, h, RingEquiv.apply_symm_apply]
  have : IsScalarTower A' K L := IsScalarTower.of_algebraMap_eq fun a ↦
    IsScalarTower.algebraMap_apply A K L (eA.symm a)
  have : IsScalarTower A' B' L := IsScalarTower.of_algebraMap_eq fun a ↦ by
    show algebraMap A L (eA.symm a) = algebraMap B L (eB.symm (algebraMap A' B' a))
    rw [h', ← IsScalarTower.algebraMap_apply]
  have : IsFractionRing A' K :=
    (IsFractionRing.isFractionRing_iff_of_base_ringEquiv (S := K) eA).mp inferInstance
  have : IsFractionRing B' L :=
    (IsFractionRing.isFractionRing_iff_of_base_ringEquiv (S := L) eB).mp inferInstance
  have : Algebra.IsIntegral A B := IsIntegralClosure.isIntegral_algebra A L
  have : Algebra.IsIntegral A' B' := ⟨fun b' ↦ by
    have hb := IsIntegral.map_of_comp_eq eA.toRingHom eB.toRingHom
      (RingHom.ext fun a ↦ (h a).symm) (Algebra.IsIntegral.isIntegral (R := A) (eB.symm b'))
    simpa using hb⟩
  have : IsIntegralClosure B' A' L := IsIntegralClosure.of_isIntegrallyClosed B' A' L
  have h1 := coeSubmodule_differentIdeal A K (B := B) (L := L)
  have h2 := coeSubmodule_differentIdeal A' K (B := B') (L := L)
  have hr : ∀ z : K, z ∈ (algebraMap A' K).range ↔ z ∈ (algebraMap A K).range := by
    intro z
    constructor
    · rintro ⟨a', rfl⟩
      exact ⟨eA.symm a', rfl⟩
    · rintro ⟨a, rfl⟩
      refine ⟨eA a, ?_⟩
      show algebraMap A K (eA.symm (eA a)) = _
      rw [RingEquiv.symm_apply_apply]
  have hone : ∀ x : L, x ∈ (1 : Submodule B' L) ↔ x ∈ (1 : Submodule B L) := by
    intro x
    rw [Submodule.mem_one, Submodule.mem_one]
    constructor
    · rintro ⟨y', rfl⟩
      exact ⟨eB.symm y', rfl⟩
    · rintro ⟨y, rfl⟩
      refine ⟨eB y, ?_⟩
      show algebraMap B L (eB.symm (eB y)) = _
      rw [RingEquiv.symm_apply_apply]
  have hdual : ∀ x : L, x ∈ Submodule.traceDual A' K (1 : Submodule B' L) ↔
      x ∈ Submodule.traceDual A K (1 : Submodule B L) := by
    intro x
    rw [Submodule.mem_traceDual, Submodule.mem_traceDual]
    exact ⟨fun H a ha ↦ (hr _).mp (H a ((hone a).mpr ha)),
      fun H a ha ↦ (hr _).mpr (H a ((hone a).mp ha))⟩
  have hdiv : ∀ x : L, x ∈ (1 / Submodule.traceDual A' K (1 : Submodule B' L) :
      Submodule B' L) ↔ x ∈ (1 / Submodule.traceDual A K (1 : Submodule B L) :
        Submodule B L) := by
    intro x
    rw [Submodule.mem_div_iff_forall_mul_mem, Submodule.mem_div_iff_forall_mul_mem]
    exact ⟨fun H y hy ↦ (hone _).mp (H y ((hdual y).mpr hy)),
      fun H y hy ↦ (hone _).mpr (H y ((hdual y).mp hy))⟩
  ext b'
  rw [← Ideal.symm_apply_mem_of_equiv_iff]
  have hinj := IsFractionRing.injective B L
  constructor
  · intro hb
    have hm : algebraMap B' L b' ∈ IsLocalization.coeSubmodule L (differentIdeal A' B') :=
      ⟨b', hb, rfl⟩
    rw [h2, SetLike.mem_coe.symm, Set.ext_iff.mp (show ((1 / Submodule.traceDual A' K
      (1 : Submodule B' L) : Submodule B' L) : Set L) = ((1 / Submodule.traceDual A K
        (1 : Submodule B L) : Submodule B L) : Set L) from Set.ext hdiv), SetLike.mem_coe,
      ← h1] at hm
    obtain ⟨y, hy, hye⟩ := hm
    rwa [hinj hye] at hy
  · intro hb
    have hm : algebraMap B L (eB.symm b') ∈ IsLocalization.coeSubmodule L (differentIdeal A B) :=
      ⟨_, hb, rfl⟩
    rw [h1, ← hdiv, ← h2] at hm
    obtain ⟨y, hy, hye⟩ := hm
    have : y = b' := (IsFractionRing.injective B' L) hye
    rwa [this] at hy

/-- Multiplicities of ideals are invariant under ring isomorphisms. -/
theorem combRD_rel_multiplicity_map {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (I J : Ideal R) : multiplicity (I.map e) (J.map e) = multiplicity I J :=
  multiplicity_map_eq (combRD_rel_idealEquiv e)

/-- **Transport of the different exponents**: the maxima over the height-one primes of the
multiplicities in the different agree for compatible isomorphisms `A ≃ A'`, `B ≃ B'`. -/
theorem combRD_rel_iSup_diffExp_map {A B A' B' K L : Type*} [CommRing A] [CommRing B]
    [CommRing A'] [CommRing B'] [Field K] [Field L] [Algebra A B] [Algebra A' B'] [Algebra A K]
    [Algebra B L] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [IsScalarTower A B L]
    [IsDomain A] [IsFractionRing A K] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [IsIntegralClosure B A L] [IsIntegrallyClosed A] [IsDedekindDomain B]
    [Module.IsTorsionFree A B] [IsFractionRing B L]
    [IsDomain A'] [IsIntegrallyClosed A'] [IsDedekindDomain B'] [Module.IsTorsionFree A' B']
    (eA : A ≃+* A') (eB : B ≃+* B')
    (h : ∀ a : A, eB (algebraMap A B a) = algebraMap A' B' (eA a)) :
    ⨆ P : HeightOneSpectrum B', combRD_diffExp A' B' P.asIdeal =
      ⨆ P : HeightOneSpectrum B, combRD_diffExp A B P.asIdeal := by
  rw [← (combRD_rel_hosEquiv eB).iSup_comp]
  refine iSup_congr fun P ↦ ?_
  rw [combRD_diffExp, combRD_diffExp, combRD_rel_hosEquiv_asIdeal,
    combRD_rel_different_map (K := K) (L := L) eA eB h, combRD_rel_multiplicity_map]

/-- **Transport of the ramification index** along compatible isomorphisms `A ≃ A'`, `B ≃ B'`. -/
theorem combRD_rel_ramificationIdx_map {A B A' B' : Type*} [CommRing A] [CommRing B]
    [CommRing A'] [CommRing B'] [Algebra A B] [Algebra A' B'] [IsDomain A] [IsDedekindDomain B]
    [IsDedekindDomain B'] [Algebra.IsIntegral A B] [Module.IsTorsionFree A B]
    (eA : A ≃+* A') (eB : B ≃+* B')
    (h : ∀ a : A, eB (algebraMap A B a) = algebraMap A' B' (eA a)) (P : HeightOneSpectrum B) :
    (P.asIdeal.map eB).ramificationIdx A' = P.asIdeal.ramificationIdx A := by
  have h' : ∀ a' : A', eB.symm (algebraMap A' B' a') = algebraMap A B (eA.symm a') := by
    intro a'
    rw [RingEquiv.symm_apply_eq, h, RingEquiv.apply_symm_apply]
  have hP := P.isPrime
  have hP' : (P.asIdeal.map eB).IsPrime := Ideal.map_isPrime_of_equiv eB
  have hu : (P.asIdeal.map eB).under A' = (P.asIdeal.under A).map eA := by
    ext a'
    rw [Ideal.mem_comap, ← Ideal.symm_apply_mem_of_equiv_iff, ← Ideal.symm_apply_mem_of_equiv_iff,
      h', Ideal.mem_comap]
  have hcomp : (algebraMap A' B').comp (eA : A →+* A') = (eB : B →+* B').comp (algebraMap A B) :=
    RingHom.ext fun a ↦ (h a).symm
  have hm : ((P.asIdeal.under A).map eA).map (algebraMap A' B') =
      ((P.asIdeal.under A).map (algebraMap A B)).map eB := by
    show ((P.asIdeal.under A).map (eA : A →+* A')).map (algebraMap A' B') =
      ((P.asIdeal.under A).map (algebraMap A B)).map (eB : B →+* B')
    rw [Ideal.map_map, Ideal.map_map, hcomp]
  have hp0 : (P.asIdeal.under A).map (algebraMap A B) ≠ ⊥ :=
    Ideal.map_ne_bot_of_ne_bot (Ideal.IsIntegral.under_ne_bot A P.ne_bot)
  have hp0' : ((P.asIdeal.map eB).under A').map (algebraMap A' B') ≠ ⊥ := by
    rw [hu, hm]
    exact fun h0 ↦ hp0 ((Ideal.map_eq_bot_iff_of_injective eB.injective).mp h0)
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity _ _ hp0,
    Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity _ _ hp0', hu, hm,
    combRD_rel_multiplicity_map]

/-- **Transport of the ramification indices**: the maxima over the height-one primes agree for
compatible isomorphisms `A ≃ A'`, `B ≃ B'`. -/
theorem combRD_rel_iSup_ramificationIdx_map {A B A' B' : Type*} [CommRing A] [CommRing B]
    [CommRing A'] [CommRing B'] [Algebra A B] [Algebra A' B'] [IsDomain A] [IsDedekindDomain B]
    [IsDedekindDomain B'] [Algebra.IsIntegral A B] [Module.IsTorsionFree A B]
    (eA : A ≃+* A') (eB : B ≃+* B')
    (h : ∀ a : A, eB (algebraMap A B a) = algebraMap A' B' (eA a)) :
    ⨆ P : HeightOneSpectrum B', P.asIdeal.ramificationIdx A' =
      ⨆ P : HeightOneSpectrum B, P.asIdeal.ramificationIdx A := by
  rw [← (combRD_rel_hosEquiv eB).iSup_comp]
  exact iSup_congr fun P ↦ combRD_rel_ramificationIdx_map eA eB h P

/-- A maximum over a type with exactly one element is its value there. -/
theorem combRD_rel_iSup_unique {ι : Type*} (f : ι → ℕ) (P : ι) (hP : ∀ Q : ι, Q = P) :
    ⨆ Q : ι, f Q = f P := by
  have : Unique ι := ⟨⟨P⟩, hP⟩
  rw [ciSup_unique]
  exact congrArg f (hP _)

/-- **Multiplicity of an extended ideal**: in an integral extension of Dedekind domains,
`v_Q(I B) = e(Q) v_{Q ∩ A}(I)` for a nonzero ideal `I` of `A`. -/
theorem combRD_rel_multiplicity_map_ideal {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [IsDedekindDomain A] [IsDedekindDomain B] [Module.IsTorsionFree A B] [Algebra.IsIntegral A B]
    (Q : HeightOneSpectrum B) {I : Ideal A} (hI : I ≠ ⊥) :
    multiplicity Q.asIdeal (I.map (algebraMap A B)) =
      Q.asIdeal.ramificationIdx A * multiplicity (Q.asIdeal.under A) I := by
  have hQ := Q.isPrime
  have hp0 : Q.asIdeal.under A ≠ ⊥ := Ideal.IsIntegral.under_ne_bot A Q.ne_bot
  have hpr : Prime (Q.asIdeal.under A) := Ideal.prime_of_isPrime hp0 inferInstance
  have hQr : Prime Q.asIdeal := Ideal.prime_of_isPrime Q.ne_bot hQ
  obtain ⟨J, hIJ, hJ⟩ := (FiniteMultiplicity.of_prime_left hpr hI).exists_eq_pow_mul_and_not_dvd
  have hmapI : I.map (algebraMap A B) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot hI
  have hpS : (Q.asIdeal.under A).map (algebraMap A B) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot hp0
  have hfin : FiniteMultiplicity Q.asIdeal (I.map (algebraMap A B)) :=
    FiniteMultiplicity.of_prime_left hQr hmapI
  have hJ' : multiplicity Q.asIdeal (J.map (algebraMap A B)) = 0 := by
    apply multiplicity_eq_zero_of_not_dvd
    intro hdvd
    apply hJ
    rw [Ideal.dvd_iff_le] at hdvd ⊢
    exact Ideal.map_le_iff_le_comap.mp hdvd
  conv_lhs => rw [hIJ, Ideal.map_mul, Ideal.map_pow]
  rw [hIJ, Ideal.map_mul, Ideal.map_pow] at hfin
  rw [multiplicity_mul hQr hfin, multiplicity_pow hQr, hJ', add_zero, mul_comm,
    ← Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity _ _ hpS]

attribute [local instance] FractionRing.liftAlgebra in
/-- Separability of the fraction fields of `B/A` from that of any model `L/K` of them. -/
theorem combRD_rel_isSeparable_fractionRing (A B K L : Type*) [CommRing A] [CommRing B]
    [Field K] [Field L] [Algebra A B] [Algebra A K] [Algebra B L] [Algebra K L] [Algebra A L]
    [IsScalarTower A K L] [IsScalarTower A B L] [IsDomain A] [IsDomain B] [IsFractionRing A K]
    [IsFractionRing B L] [Module.IsTorsionFree A B] [Algebra.IsSeparable K L] :
    Algebra.IsSeparable (FractionRing A) (FractionRing B) := by
  refine Algebra.IsSeparable.of_equiv_equiv (FractionRing.algEquiv A K).symm.toRingEquiv
    (FractionRing.algEquiv B L).symm.toRingEquiv ?_
  ext x
  exact IsFractionRing.algEquiv_commutes (FractionRing.algEquiv A K).symm
    (FractionRing.algEquiv B L).symm x

end

end Ising3D
