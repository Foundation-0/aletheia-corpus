/- Reading edition
Shows that algebraic points eventually have good reduction at all large primes, that
degree structures scale by positive multiples, that congruence elements have degree one,
and assembles the main implication chain.
-/

import P.PureShimura.V.ValuationTransportAndChartWitnesses
import P.PureShimura.I.IsotropicLinesAndTorusEigenvalueInputs
import P.PureShimura.L.LatticeActionImages

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.ModPFrobenius.P
open PureShimura2.MatrixGroup Matrix
open PureShimura2.MatrixGroup.AuxiliaryBounds hiding X ext
open normProduct (IsBoundedIsogeny Eqv DiagonalTorsion queryKey ratMatrixToComplex)

variable {P Q : ℕ → ValuationSubring ℂ → Prop}
theorem and_of (h : ForAlmostAllPrimes P) (k : ForAlmostAllPrimes Q) : ForAlmostAllPrimes fun p V => P p V ∧ Q p V := by
  obtain ⟨⟨N, a, b⟩, N', c, d⟩ := h, k
  exact ⟨N * N', Nat.mul_pos a c, fun p hp n V v => ⟨b p hp (fun e => n (e.mul_right _)) V v, d p hp (fun e => n (e.mul_left _)) V v⟩⟩
theorem eventually_good_reduction_of_algebraic {T : AuxiliaryBounds} (m : T.termModel) (it : VanishingSetReductionBound) {x : T.X} (h : m.CoordinatesIn AlgNumbers x) : ForAlmostAllPrimes fun _ V => 1 ∉ m.toFamily2 V ⊤ → m.CoordinateFamily V x := by
  obtain ⟨S, a, -, N, b, c⟩ := it T m 0 {x} (fun _ e => e ▸ h) fun f k d z => by
    obtain ⟨P, rfl⟩ := (Algebra.adjoin_range_eq_range_aeval AlgNumbers m.z).le ((m.full f).1 k)
    have e : ∀ P : MvPolynomial m.κ AlgNumbers, (T.indicatorWeight (MvPolynomial.aeval m.z P)).coeff 0 = algebraMap AlgNumbers T.R (P.coeff 0) := fun P => by
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add P Q a b => simp [a, b]
      | mul_X P i _ => simp [torusCoaction_homogeneous (m.hOneLeZ2 i), ← MvPolynomial.constantCoeff_eq]
    have q := (Polynomial.coeff_monomial_same 0 _).symm.trans ((congrArg (·.coeff 0) (torusCoaction_homogeneous d)).symm.trans (e P))
    have := z x rfl
    rw [q, AlgHom.commutes, map_eq_zero] at this
    rw [q, this, map_zero]
  exact ⟨N, b, fun p hp n V v o => by_contra fun k => o ((c p hp n V v).1 1 (fun s x => by simp) fun y e =>
    absurd ((c p hp n V v).2 y e) (a e ▸ k))⟩
theorem degree_structure_mul {D : Datum2} {d e : ℕ} {α} (h : IsBoundedIsogeny D D d α) (e0 : 0 < e) : IsBoundedIsogeny D D (d * e) α := by
  obtain ⟨a, b, β, c, f, g, k⟩ := h
  have : ∀ q : ℚ, (d * q).den = 1 → ((d * e : ℕ) * q).den = 1 := fun q z => by
    rw [Nat.cast_mul, mul_right_comm, ← Rat.den_eq_one_iff _ |>.1 z, ← Int.cast_natCast e, ← Int.cast_mul, Rat.den_intCast]
  exact ⟨Nat.mul_pos a e0, b, β, c, f, g, fun i j => ⟨this _ (k i j).1, this _ (k i j).2⟩⟩

theorem congruence_mem_degree_one {D : Datum2} {M : ℕ} {γ : IntGL D.n} (h : γ ∈ D.level2 M) : IsBoundedIsogeny D D 1 (queryKey γ.1) := by
  have k := fun γ h => ((L.canonical_heights_holds3 D M).2 γ (((L.canonical_heights_holds3 D M).1 γ).1 h).1).2.2
  have e : ∀ a b : IntGL D.n, a * b = 1 → queryKey a.1 * queryKey b.1 = 1 := fun a b e =>
    (map_mul (Int.castRingHom ℚ).mapMatrix a.1 b.1).symm.trans (by rw [← Units.val_mul, e, Units.val_one, map_one])
  exact ⟨one_pos, k γ h, queryKey γ⁻¹.1, k _ (inv_mem h), e _ _ (inv_mul_cancel γ), e _ _ (mul_inv_cancel γ), fun i j =>
    ⟨by simp, by simp [-coe_units_inv]⟩⟩

theorem main_chain_of_components : reduction13 := by
  classical
  intro sp _ co it hItSpec hItBound nb cp de ta D 𝔱 ρ C M T o m on M0 hNilpotent is
  obtain ⟨K₀, π, s, d₀, sp⟩ := sp T m
  obtain ⟨d, F, -, co⟩ := co T m K₀ π s d₀
  obtain ⟨x, x1, hXSpec, de⟩ := de D 𝔱 ρ C M T o m on M0 hNilpotent is
  obtain ⟨v, v1, ta⟩ := ta D 𝔱 ρ C M T o m on M0 hNilpotent is x x1
  have al : ∀ f, T.ev x f ∈ AlgNumbers := fun f => mem_algebraicClosure_iff.2 (((m.isIntegral_over_A_top f).map_of_comp_eq
    (((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict AlgNumbers fun a => m.aLeM (S := AlgNumbers.toSubring.comap (T.ev x : T.R →+* ℂ))
      (fun c _ => show T.ev x _ ∈ AlgNumbers by rw [AlgHom.commutes]; exact c.2) hXSpec a.2) (T.ev x : T.R →+* ℂ) rfl).isAlgebraic.restrictScalars ℚ)
  obtain ⟨S, S1, hSFin, it'⟩ := it T m (d + 2) {y | ∃ g, Commute (o.mat g) (queryKey ρ.ω) ∧ g • x = y} (by
    rintro _ ⟨g, -, rfl⟩ i
    rw [← inv_inv g, ← ev_rho]
    exact al _) fun f _ k z => de _ f k fun g c => z _ ⟨g, c, rfl⟩
  have := (hSFin.insert x).to_subtype
  choose g g1 g2 using fun y : ↥(insert x S) => show ∃ g, Commute (o.mat g) (queryKey ρ.ω) ∧ g • x = y.1 from
    y.2.elim (fun e => ⟨1, by simp, (one_smul _ _).trans e.symm⟩) fun e => S1 e
  choose e he using fun g => (o.inj.2 _).1 ⟨g, rfl⟩
  have := Fintype.ofFinite ↥(insert x S)
  have e0 : 0 < e 1 * ∏ y, e (g y) := Nat.mul_pos (he 1).1 (Finset.prod_pos fun y _ => (he _).1)
  have e1 : ∀ y, IsBoundedIsogeny D D (e 1 * ∏ y, e (g y)) (o.mat (g y)) := fun y => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ y), mul_left_comm]
    exact degree_structure_mul (he _) (Nat.mul_pos (he 1).1 (Finset.prod_pos fun y _ => (he _).1))
  have e2 := degree_structure_mul (he 1) (Finset.prod_pos (s := .univ) fun y _ => (he (g y)).1)
  generalize e 1 * ∏ y, e (g y) = e at e0 e1 e2
  have := d₀.1
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := Set.range fun q : ↥(insert x S) × m.κ => T.ev q.1 (m.z q.2)) (by
    rintro _ ⟨q, rfl⟩
    simp only [← g2]
    rw [← inv_inv (g _), ← ev_rho]
    exact (mem_algebraicClosure_iff.1 (al _)).isIntegral)
  obtain ⟨K, K1, K2, hKField⟩ : ∃ K, K₀ ≤ K ∧ FiniteDimensional ℚ K ∧ ∀ y ∈ insert x S, m.CoordinatesIn K y := ⟨K₀ ⊔ .adjoin ℚ
    (Set.range fun q : ↥(insert x S) × m.κ => T.ev q.1 (m.z q.2)), le_sup_left, IntermediateField.finiteDimensional_sup _ _,
    fun y a i => le_sup_right (a := K₀) (IntermediateField.subset_adjoin ℚ _ ⟨(⟨y, a⟩, i), rfl⟩)⟩
  obtain ⟨N, hNLarge, H⟩ := and_of (and_of (and_of (sp K K1 K2).2 (cp D 𝔱 ρ C M T o m on M0 hNilpotent is)) (and_of it' (eventually_good_reduction_of_algebraic m it hXSpec)))
    (nb D 𝔱 ρ M M0 hNilpotent on.2.1)
  refine ⟨K, e ^ 2, x, K2, pow_pos e0 2, x1, hKField x (.inl rfl), N * e, Nat.mul_pos hNLarge e0, fun p hp n V h => ?_⟩
  obtain ⟨⟨⟨hWeightedBound, cp⟩, ⟨hPairLeft, hPairRight⟩, pt⟩, nb⟩ := H p hp (fun e => n (e.mul_right _)) V h
  replace pt := pt ((Ideal.ne_top_iff_one _).1 hWeightedBound.paired_common_condition_proof.ne_top)
  have G : TaggedIndex m V p := ⟨hp, K, π, s, (sp K K1 K2).1, hWeightedBound⟩
  have hNb := fun σ => (nb σ).1 T.G o.mat m.Γ (fun g => by simpa only [one_mul, mul_one] using is.level2 g)
    fun γ a => (o.inj.2 _).2 ⟨1, congruence_mem_degree_one a⟩
  refine ⟨G, cp, pt, hNb, fun hK h κ _ r δ R tor => ?_⟩
  have mem : ∀ j g, IsBoundedIsogeny D D e (o.mat g) → Commute (o.mat g) (queryKey ρ.ω) → g * δ j * g⁻¹ ∈ o.mat ⁻¹' ρ.H V p M (ρ.J (j.cast o.can.2)) :=
    fun j g a b => by
      rw [Set.mem_preimage, map_mul, map_mul]
      exact (nb _).2 h e _ _ _ ((hp.coprime_iff_not_dvd.2 fun e => n (e.mul_left _)).symm) a (by
        rw [← map_mul, mul_inv_cancel, map_one]) b (tor j)
  have m1 := fun j => mem j 1 e2 (by simp)
  simp only [one_mul, inv_one, mul_one] at m1
  choose t l l1 routing_lower_bound exists_singleton_norm_lower_bound locUnif overflow_le_bucket_capacity using fun j => ta (δ j) (tor j).2.1
  have lv : ∀ j i, V.valuation (l j (ρ.J i)) = if i = j.cast o.can.2 then V.valuation p else 1 := fun j i => by
    have := (tor j).2.2.2 _ (if i = j.cast o.can.2 then 1 else 0) _ (ρ.e.ne_zero (ρ.J i, 0)) (by
      rw [ρ.wt]; simp [eq_comm]) (l1 j _)
    split_ifs at this ⊢ <;> simpa using this
  have T1 := fun j => hItBound T m m V p κ κ r r G G R R o.can.1 cp _ (hNb _) _ (m1 j) (t j) x (by
      obtain ⟨i, z⟩ := exists_valuation_eq_one pt
      have q := ev_smul_coord2 (t j) (δ j • x) i
      rw [exists_singleton_norm_lower_bound, ← inv_inv (δ j), ← ev_rho] at q
      rw [eq_div_of_mul_eq (right_ne_zero_of_mul (q ▸ (valuation_eq_one_iff6.1 z).1)) q.symm]
      exact div_mem (al _) (al _))
    (by simpa [lv] using congrArg V.valuation (routing_lower_bound j)) ⟨pt, (exists_singleton_norm_lower_bound j).symm ▸ pt⟩
  choose Φ φ pf using fun j => (T1 j).1
  have fa : StructuralData p r x t δ Φ φ := ⟨pf, ⟨pt, fun j => ⟨exists_singleton_norm_lower_bound j, fun i => overflow_le_bucket_capacity i _ (tor j).2.1⟩⟩, v, fun j i => l j (ρ.J (i.cast o.can.2)), v1,
    fun j i => ⟨locUnif j _ (pf j).pb i, (lv j _).trans (if_congr (Fin.cast_inj _) rfl rfl)⟩⟩
  obtain ⟨F', -, hFPrime, hFPrimeSpec⟩ := co K V p K1 (sp K K1 K2).1 hWeightedBound κ r R
  refine ⟨t, Φ, φ, fa, hItSpec T m m V p κ κ r r G G R R o.can.1 cp x t δ Φ φ fa d F' S hFPrime (hFPrimeSpec 1) hPairLeft fun y a =>
    ⟨hPairRight y a, fun i => hK _ (hKField y (.inr a) i) ((hPairRight y a).1 i), fun j => ?_⟩⟩
  obtain ⟨γ, b, c⟩ := (T1 j).2 m.Γ le_rfl (by simp) (by simpa using hp.ne_one) _ (m1 j) _ (mem j _ (e1 ⟨y, .inr a⟩) (g1 _))
  refine ⟨_, c, γ⁻¹, inv_mem b, ?_⟩
  have q := g2 ⟨y, .inr a⟩
  generalize g ⟨y, .inr a⟩ = g at q
  obtain rfl : g • x = y := q
  simp [mul_smul, ← T.stabilizer_proj_eq_of_cond_indep, (T.stabilizer_proj_eq_of_cond_indep _ _ _).trans (exists_singleton_norm_lower_bound j)]

end PureShimura2.ModPFrobenius.P
