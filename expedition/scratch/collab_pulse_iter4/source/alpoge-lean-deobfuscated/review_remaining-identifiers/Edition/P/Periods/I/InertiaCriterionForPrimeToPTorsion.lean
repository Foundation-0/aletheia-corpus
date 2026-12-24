/- Reading edition
For odd p, characterizes inertia fixation of prime-to-p torsion by fixation of
four-torsion together with a theta reduction condition.
-/

import P.Periods.F.FrobeniusReductionOfThetaCoordinates
import P.AdditionalResults.E.EightfoldUniformizationWithRetraction
import P.AdditionalResults.T.TorsionAndRootOfUnityFields

namespace PeriodLatticeRealization

open FieldOfDefinitionBounds AbelianVarietyArithmetic Hypotheses ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 Matrix Module diagonalEqualizer diagonalEqualizer.stepFiber

theorem eq_zero_of_coprime_nsmul_eq_zero {G : Type} [AddCommGroup G] {a b : ℕ} (h : a.Coprime b) {x : G} (ha : a • x = 0)
    (hb : b • x = 0) : x = 0 :=
  AddMonoid.addOrderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes h (addOrderOf_dvd_of_nsmul_eq_zero ha)
    (addOrderOf_dvd_of_nsmul_eq_zero hb))

theorem fixes_two_power_torsion_of_pow_fixes {G : Type} [AddCommGroup G] (div : ∀ n : ℕ, n ≠ 0 → ∀ P : G, ∃ Q, n • Q = P)
    (f : AddMonoid.End G) (four : ∀ P, 4 • P = 0 → f P = P) {k : ℕ} (k₀ : k ≠ 0)
    (h : ∀ (j : ℕ) P, 2 ^ j • P = 0 → (f ^ k) P = P) (j : ℕ) (P : G) (o : 2 ^ j • P = 0) : f P = P := by
  obtain ⟨S, rfl⟩ : ∃ S : AddMonoid.End G, f = 1 + 4 * S := by
    choose q hq using div 4 four_ne_zero
    refine ⟨AddMonoidHom.mk' (fun P => f (q P) - q P) fun a b => ?_, AddMonoidHom.ext fun P => ?_⟩
    · have := four (q (a + b) - (q a + q b)) (by rw [smul_sub, smul_add, hq, hq, hq, sub_self])
      rw [map_sub, map_add] at this
      rw [sub_add_sub_comm]
      exact sub_eq_sub_iff_sub_eq_sub.1 this
    · change f P = P + 4 • (f (q P) - q P)
      rw [smul_sub, ← map_nsmul, hq, add_sub_cancel]
  obtain ⟨v, hvSpec⟩ := TwoAdicRigidity.geom_sum_two_pow_factor (R := AddMonoid.End G) k₀
  obtain ⟨U, hU⟩ := hvSpec S
  obtain ⟨Q, rfl⟩ := div (2 ^ v) (by positivity) P
  have q := DFunLike.congr_fun (hU ▸ geom_sum_mul (1 + 4 * S) k) Q
  generalize 1 + 4 * S = f at *
  replace q : 2 ^ v • (f Q - Q + 2 • U (f Q - Q)) = 0 :=
    q.trans (sub_eq_zero.2 (h (j + v) Q (by rw [pow_add, mul_smul, o])))
  rw [smul_add, smul_comm, ← map_nsmul U, smul_sub, ← map_nsmul] at q
  have z : 2 ^ j • (f (2 ^ v • Q) - 2 ^ v • Q) = 0 := by rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
  rw [← sub_eq_zero]
  generalize f (2 ^ v • Q) - 2 ^ v • Q = D at q z
  clear o
  induction j with
  | zero => simpa using z
  | succ j r =>
    refine r ?_
    rw [eq_neg_of_add_eq_zero_left q, smul_neg, smul_smul, ← pow_succ, ← map_nsmul, z, map_zero, neg_zero]

theorem exists_pow_fixes_finset2 (γ : RingAut AlgNumbers) (Z : Finset AlgNumbers) : ∃ k ≠ 0, ∀ z ∈ Z, (γ ^ k) z = z := by
  choose k k₀ h using fun z : AlgNumbers => show ∃ k ≠ 0, γ ^ k • z = z by
    have i := (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z |>.isIntegral
    obtain ⟨a, b, l, e⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => γ ^ n • z) (fun n =>
      Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero i, (Polynomial.aeval_algHom_apply (γ ^ n).toRingHom.toRatAlgHom z
        _).trans (by rw [minpoly.aeval, map_zero])⟩) ((minpoly ℚ z).rootSet_finite AlgNumbers)
    exact ⟨b - a, by omega, smul_left_cancel (γ ^ a) (by rw [← mul_smul, ← pow_add, Nat.add_sub_cancel' l.le, e])⟩
  refine ⟨∏ z ∈ Z, k z, Finset.prod_ne_zero_iff.2 fun z _ => k₀ z, fun z m => ?_⟩
  obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem k m
  rw [e, pow_mul]
  exact pow_mem (MulAction.mem_stabilizer_iff.2 (h z)) c

variable {K L M : ComplexSubfield} [NumberField K] [NumberField L] [NumberField M] {A : AbelianVariety3 K} {e : AlgNumbers →+* ℂ} {ε : ℚ → AlgNumbers}
  {g p : ℕ} {X : Ab M e ε (Fin g)} {π : RatCharSpace (Fin g) →+ GeometricPoint2 A} [Fact p.Prime] {ι : AlgNumbers →+* PadicAlgCl p}

omit [NumberField K] in
theorem fixed_of_torsion_unipotent {γ : absoluteGaloisGroup K} {l : ℕ} (l₀ : l ≠ 0)
    (h : ∀ (N : ℕ) (P : GeometricPoint2 A), ¬ p ∣ N → N • P = 0 → l • (γ • P - P) = 0) (N : ℕ) (P : GeometricPoint2 A) (n : ¬ p ∣ N)
    (o : N • P = 0) : γ • P = P := by
  have pp : p.Prime := Fact.out
  obtain ⟨s, l, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd l₀ p pp.ne_one
  obtain ⟨Q, rfl⟩ : ∃ Q, l • Q = P := (Torsion5.geometric_divisibility_and_torsion K A l (right_ne_zero_of_mul l₀)).1 P
  refine sub_eq_zero.1 (eq_zero_of_coprime_nsmul_eq_zero ((pp.coprime_iff_not_dvd.2 n).pow_left s) ?_ ?_)
  · rw [smul_comm γ, ← smul_sub, ← mul_smul]
    exact h (N * l) Q (fun r => (pp.dvd_mul.1 r).elim n q) (by rw [mul_smul, o])
  · rw [smul_sub, smul_comm, o, smul_zero, sub_zero]

theorem restrict_to_extension {ι : Type} [Fintype ι] {n l : ℕ} {W φ} (z : IsLevelStructure (n := Fin n) (ι := ι) X π W φ l) (le : K ≤ L)
    (f : ∀ γ : absoluteGaloisGroup L, HasCompatibleGaloisLift ε π φ (AbelianVarietyArithmetic.upper_companion le γ)) : ∃ Y : Ab L e ε (Fin n), ∀ γ : absoluteGaloisGroup L,
      ((∀ (j : ℕ) (P : GeometricPoint2 A), 2 ^ j • P = 0 → AbelianVarietyArithmetic.upper_companion le γ • P = P) → ∀ j, FixesTorsion Y.Φ γ (2 ^ j)) ∧
        ∀ a : RatCharSpace (Fin n), ∃ a' : RatCharSpace (Fin n), Y.Φ γ a = a' ∧ ∀ i, AbelianVarietyArithmetic.upper_companion le γ • π (φ i a) = π (φ i a') := by
  classical
  obtain ⟨c, θ, hFinMod, law⟩ := z.extendedGroupLaw
  let w : absoluteGaloisGroup L →* AddMonoid.End (Hypotheses.GeometricPoint2 A) :=
    (DistribMulAction.toAddMonoidEnd (absoluteGaloisGroup K) (Hypotheses.GeometricPoint2 A)).comp (AbelianVarietyArithmetic.upper_companion le)
  let ρ : ι → RatCharSpace (Fin n) →+ Hypotheses.GeometricPoint2 A := fun i => π.comp (φ i).toAddMonoidHom
  have t : ∀ γ a, ∃ a', ∀ i, w γ (ρ i a) = ρ i a' := fun γ a => by
    obtain ⟨N, hNNeZero7, hN⟩ := RationalLattice.exists_int_matrix_multiple a
    obtain ⟨U, -, u⟩ := law _ (f γ) N hNNeZero7
    exact ⟨U a, u a hN⟩
  have low : ∀ a, (∀ i, ρ i a = 0) → a ∈ Torsion5.intLattice (Fin n) := z.low
  have up : ∀ a ∈ Torsion5.intLattice (Fin n), ∀ i, l • ρ i a = 0 := fun a ha i => (map_nsmul π _ _).symm.trans (z.up a ha i)
  obtain ⟨Φ, hΦ⟩ := exists_quotient_action_of_family w ρ (Torsion5.intLattice (Fin n)) low t fun γ a ha => by
    obtain ⟨U, v, u⟩ := law _ (f γ) 1 one_ne_zero
    exact ⟨U a, v.1 a ha, u a (by rwa [one_smul])⟩
  obtain ⟨k, d, hd, hkd⟩ := ThetaArithmetic.T.CoprimePowerDivisibility.coordinateSubmodule (r := 2) l z.iso.ne
  have fx : ∀ γ : absoluteGaloisGroup L, (∀ (j : ℕ) (P : Hypotheses.GeometricPoint2 A), 2 ^ j • P = 0 → AbelianVarietyArithmetic.upper_companion le γ • P = P) →
      ∀ j, FixesTorsion Φ γ (2 ^ j) := fun γ q j y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (eq_zero_of_odd_and_pow_two_smul (j := j) hd ?_ (by rw [smul_sub, ← map_nsmul, hy]; simp))
    rw [smul_sub, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, sub_eq_zero]
    refine hΦ γ _ _ fun i => q (k + j) _ ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
    obtain ⟨s, hs⟩ := hkd
    have := up _ hy i
    rw [map_nsmul] at this
    rw [map_nsmul, smul_smul, pow_add, mul_right_comm, mul_comm _ d, hs, mul_comm l, mul_smul,
      mul_smul, this, smul_zero]
  have mollify : ThetaGaloisData ε θ Φ := by
    refine theta_arithmetic_of_inertia_fixed hFinMod ⟨fun γ N hNNeZero7 => ?_, fun N hNNeZero7 => ?_⟩ ?_
    · obtain ⟨U, v, u⟩ := law _ (f γ) N hNNeZero7
      exact ⟨U, v, fun a ha => hΦ γ _ _ (u a ha)⟩
    · choose S hS using fun x : LayeredIndex (Fin n) N × ι => diagonalEqualizer.FixingAutomorphisms.exists_finite_set_fixing_point (ρ x.2 (hpq2 x.1))
      refine ⟨Finset.univ.biUnion S, fun γ q y hy => ?_⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
      obtain ⟨b, hb⟩ := Torsion5.LatticeResidues.exists_residue_mod_lattice hNNeZero7 hy
      rw [QuotientAddGroup.eq_iff_sub_mem.2 hb]
      exact hΦ γ _ _ fun i => hS (b, i) (AbelianVarietyArithmetic.upper_companion le γ) fun x hx =>
        q x (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hx⟩)
    · exact z.exists_model_with_given_periods.exists_two_power_torsion_fixed.imp fun m hm γ i => fx γ (hm _ i)
  exact ⟨⟨θ, Φ, W, c, mollify, hFinMod⟩, fun γ => ⟨fx γ, fun a => (t γ a).imp fun _ h => ⟨hΦ γ _ _ h, h⟩⟩⟩

theorem fixes_prime_to_p_torsion (b : TorsionUniformization A X π) (t : p ≠ 2)
    (h : ∀ γ : absoluteGaloisGroup K, ActsByResiduePower ι 1 γ.1 → ∀ (j : ℕ) (P : GeometricPoint2 A), 2 ^ j • P = 0 → γ • P = P) {γ : absoluteGaloisGroup K}
    (f : ActsByResiduePower ι 1 γ.1) : ∀ (N : ℕ) (P : GeometricPoint2 A), ¬ p ∣ N → N • P = 0 → γ • P = P := by
  obtain ⟨W, φ, l, -, -, z, z₁, -⟩ := exists_triangular_factorization (n := Fin (8 * g)) b (Fintype.equivOfCardEq (by simp))
  have hEpsPow : ε (1 / 8) ^ 2 ^ 4 = 1 := e.injective (by
    rw [map_pow, X.hFinMod.ex, map_one, ex, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  obtain ⟨K₁, _, le₁, hζ, -, hK1Spec⟩ := exists_root_of_unity_field (K := K) (by norm_num) hEpsPow
  have fin := GeometricPointStabilizers.finite_geometric_torsion Torsion5.geometric_divisibility_and_torsion A (by norm_num : 8 ≠ 0)
  obtain ⟨K₂, _, le₂, -, hK2Spec⟩ := exists_torsion_field_degree_bound
    ((DistribMulAction.toAddMonoidEnd (absoluteGaloisGroup K) (GeometricPoint2 A)).comp (AbelianVarietyArithmetic.upper_companion le₁)) fin le_rfl
    ((GeometricPointStabilizers.exists_common_finite_support fin).imp fun S k γ => k (AbelianVarietyArithmetic.upper_companion le₁ γ))
  obtain ⟨Y, hY⟩ := restrict_to_extension z (le₁.trans le₂) fun γ =>
    z₁ _ ⟨(hK2Spec (AbelianVarietyArithmetic.upper_companion le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩
  let E : CoordinateRankEmbedding (ArithmeticAuxiliaries.embeddingPrime (ι.comp (algebraMap K AlgNumbers))) := ⟨p, ι, fun _ => Iff.rfl⟩
  have h₁ := hK1Spec γ (Inertia3.inertia_fixes_root_of_unity E (fun d => t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1
    (Nat.Prime.dvd_of_dvd_pow Fact.out (Int.natCast_dvd_natCast.1 ((E.place_divides_iff_prime_dvd _).1 d))))) f hEpsPow)
  have h₂ := (hK2Spec ⟨γ.1, h₁⟩).2 (h γ f 3)
  have u (τ : absoluteGaloisGroup K₂) (i : ActsByResiduePower ι 1 τ.1) := (hY τ).1 (h (AbelianVarietyArithmetic.upper_companion (le₁.trans le₂) τ) i)
  refine fixed_of_torsion_unipotent z.iso.ne fun N P n o => ?_
  obtain ⟨a, rfl⟩ := b.jet_block_map_eq_top P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, Nat.pos_of_ne_zero fun c => n (c ▸ dvd_zero _), o⟩)
  obtain ⟨x, hx⟩ := z.jet_block_map_eq_top fun _ => a
  obtain ⟨y, y₁, y₂⟩ := (hY ⟨γ.1, h₂⟩).2 x
  have := z.up _ (QuotientAddGroup.eq_iff_sub_mem.1 (y₁.symm.trans (fixesTorsion_of_coprime Y t (by decide) dvd_rfl
    (taggedIndex_of_fixes_torsion Y t (by decide) dvd_rfl u)
    (τ := ⟨γ.1, h₂⟩) f (u ⟨γ.1, h₂⟩ f 5) n x ((QuotientAddGroup.eq_zero_iff (N • x)).2
      (z.low _ fun i => by rw [map_nsmul, map_nsmul, hx, o]))))) 0
  rw [map_nsmul, map_sub, map_sub, ← y₂, hx] at this
  exact this

theorem fixes_torsion_iff (b : TorsionUniformization A X π) (t : p ≠ 2) {r : ℕ} (r₀ : r ≠ 0) (hDvdEight : 8 ∣ r) :
    (∀ γ : absoluteGaloisGroup K, ActsByResiduePower ι 1 γ.1 → ∀ (N : ℕ) (P : GeometricPoint2 A), ¬ p ∣ N → N • P = 0 → γ • P = P) ↔
      (∀ γ : absoluteGaloisGroup K, ActsByResiduePower ι 1 γ.1 → ∀ P : GeometricPoint2 A, 4 • P = 0 → γ • P = P) ∧
        diagonalEqualizer.K.IsNondegenerateTheta ι fun c : LayeredIndex (Fin g) r => X.θ (hpq2 c) := by
  have pp : p.Prime := Fact.out
  have odd (j : ℕ) : ¬ p ∣ 2 ^ j := fun d => t ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 (pp.dvd_of_dvd_pow d))
  obtain ⟨m, m₀, hm⟩ := b.ker.2
  refine ⟨fun h => ⟨fun γ f P => h γ f _ P (odd 2), taggedIndex_of_fixes_torsion X t r₀ hDvdEight fun τ f j y o => ?_⟩,
    fun ⟨four, u⟩ _ => fixes_prime_to_p_torsion b t fun γ f => ?_⟩
  · obtain ⟨s, m, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m₀ p pp.ne_one
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (eq_zero_of_coprime_nsmul_eq_zero ((pp.coprime_iff_not_dvd.2 (odd j)).pow_left s) ?_ ?_)
    · rw [smul_sub, ← map_nsmul, sub_eq_zero]
      refine b.is_galois_of_algebraic_alg_closed τ (AbelianVarietyArithmetic.upper_companion b.le τ) rfl (p ^ s • a) (p ^ s • a) (h (AbelianVarietyArithmetic.upper_companion b.le τ) f (m * 2 ^ j) _ (fun r => (pp.dvd_mul.1 r).elim q (odd j)) ?_)
      rw [← map_nsmul, smul_comm, mul_smul, ← mul_smul]
      exact hm _ ((QuotientAddGroup.eq_zero_iff (2 ^ j • a)).1 o)
    · rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
  classical
  obtain ⟨S, hS⟩ := X.mollify.cont 32 (by norm_num)
  let β := finBasis ℚ M
  obtain ⟨k, k₀, hk⟩ := exists_pow_fixes_finset2 γ.1 (S ∪ Finset.univ.image fun i => (β i : AlgNumbers))
  have mem : ∀ z ∈ M, (γ ^ k).1 z = z := fun z hz => LinearMap.congr_fun (β.ext (f₁ := ((γ ^ k).1.toRingHom.toRatAlgHom.comp
    M.val).toLinearMap) (f₂ := M.val.toLinearMap) fun i => hk _ (by simp)) ⟨z, hz⟩
  have f' : ActsByResiduePower ι 1 (γ ^ k).1 := by simpa only [one_pow] using residuePower_pow f k
  refine fixes_two_power_torsion_of_pow_fixes (fun n z => (Torsion5.geometric_divisibility_and_torsion K A n z).1) (DistribMulAction.toAddMonoidEnd _ _ γ) (four γ f) k₀
    fun j P o => ?_
  rw [← map_pow]
  refine fixed_of_torsion_unipotent m₀ (fun N P n o => ?_) _ P (odd j) o
  have N₀ : 0 < N := Nat.pos_of_ne_zero fun c => n (c ▸ dvd_zero _)
  obtain ⟨a', ha'⟩ := b.jet_block_map_eq_top (γ ^ k • P) (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, by rw [smul_comm, o, smul_zero]⟩)
  obtain ⟨a, rfl⟩ := b.jet_block_map_eq_top P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, o⟩)
  rw [← ha', ← map_sub, ← map_nsmul]
  exact hm _ (QuotientAddGroup.eq_iff_sub_mem.1 ((b.is_galois_of_algebraic_alg_closed ⟨_, mem⟩ (γ ^ k) rfl a a' ha'.symm).symm.trans
    (fixesTorsion_of_coprime X t r₀ hDvdEight u (τ := ⟨_, mem⟩) f' (hS ⟨_, mem⟩ fun z hz => hk z (by simp [hz])) n a
      ((QuotientAddGroup.eq_zero_iff (N • a)).2 (b.ker.1 ((map_nsmul π N a).trans o))))))

end PeriodLatticeRealization
