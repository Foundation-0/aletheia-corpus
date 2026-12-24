/- Reading edition
Combines rigidity on three-power torsion with level-nine theta balance to characterize
good reduction away from three using the inertia action on three-torsion.
-/

import P.Periods.I.InertiaActionOnLevelNineTheta
import P.Periods.U.UltrametricThetaMaximumPrinciple

namespace PeriodLatticeRealization

private theorem eq_zero_of_coprime_three_relation {G : Type} [AddCommGroup G] (U : AddMonoid.End G) {c : ℕ} (h : ¬ 3 ∣ c) {D : G}
    (q : c • D + 3 • U D = 0) (j : ℕ) (z : 3 ^ j • D = 0) : D = 0 := by
  induction j with
  | zero => simpa using z
  | succ j r =>
    refine r (eq_zero_of_coprime_nsmul_eq_zero ((Nat.prime_three.coprime_iff_not_dvd.2 h)) ?_ ?_)
    · rw [smul_smul, ← pow_succ', z]
    · rw [smul_comm, eq_neg_of_add_eq_zero_left q, smul_neg, smul_smul, ← pow_succ, ← map_nsmul, z, map_zero,
        neg_zero]

private theorem three_smul_end_eq_zero_on_torsion {G : Type} [AddCommGroup G] (div : ∀ P : G, ∃ Q, 3 • Q = P) {k : ℕ}
    (k₀ : k ≠ 0) (S : AddMonoid.End G)
    (h : ∀ (j : ℕ) (P : G), 3 ^ j • P = 0 → ((1 + 3 • S) ^ k : AddMonoid.End G) P = P) (j : ℕ) (P : G)
    (o : 3 ^ j • P = 0) : (3 • S) P = 0 := by
  have z : 3 ^ j • (3 • S) P = 0 := by rw [← map_nsmul, o, map_zero]
  induction k using Nat.strong_induction_on generalizing S j P with | _ k ih => ?_
  by_cases d : 3 ∣ k
  · obtain ⟨k, rfl⟩ := d
    have e : (1 + 3 • S) ^ 3 = 1 + 3 • ((1 + 3 • (S + S * S)) * (3 • S)) := by noncomm_ring
    obtain ⟨Q, rfl⟩ := div P
    have o' : 3 ^ (j + 1) • Q = 0 := by rw [pow_succ, mul_smul, o]
    have q := ih k (by omega) (by omega) _ (fun j P o => by rw [← e, ← pow_mul]; exact h j P o) (j + 1) Q o'
      (by rw [← map_nsmul, o', map_zero])
    refine eq_zero_of_coprime_three_relation (S + S * S) (c := 1) (by norm_num) ?_ j z
    rw [map_nsmul, map_nsmul, smul_comm 1, smul_comm 3 3, ← smul_add, one_smul]
    exact q
  obtain ⟨U, hU⟩ : ∃ U : AddMonoid.End G, (1 + 3 • S) ^ k = 1 + (k • 1 + 3 • U) * (3 • S) := by
    clear ih h d k₀
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k r =>
      obtain ⟨U, hU⟩ := r
      refine ⟨U + S * (k • 1 + 3 • U), ?_⟩
      rw [pow_succ', hU, succ_nsmul 1 k]
      generalize (k • 1 : AddMonoid.End G) = T
      noncomm_ring
  refine eq_zero_of_coprime_three_relation U d ?_ j z
  have q := h j P o
  rw [hU] at q
  exact add_eq_left.1 q

theorem fix_three_power_of_fix_three {G : Type} [AddCommGroup G] (div : ∀ n : ℕ, n ≠ 0 → ∀ P : G, ∃ Q, n • Q = P)
    (f : AddMonoid.End G) (three : ∀ P, 3 • P = 0 → f P = P) {k : ℕ} (k₀ : k ≠ 0)
    (h : ∀ (j : ℕ) P, 3 ^ j • P = 0 → (f ^ k) P = P) (j : ℕ) (P : G) (o : 3 ^ j • P = 0) : f P = P := by
  obtain ⟨S, rfl⟩ : ∃ S : AddMonoid.End G, f = 1 + 3 • S := by
    choose q hq using div 3 three_ne_zero
    refine ⟨AddMonoidHom.mk' (fun P => f (q P) - q P) fun a b => ?_, AddMonoidHom.ext fun P => ?_⟩
    · have := three (q (a + b) - (q a + q b)) (by rw [smul_sub, smul_add, hq, hq, hq, sub_self])
      rw [map_sub, map_add] at this
      rw [sub_add_sub_comm]
      exact sub_eq_sub_iff_sub_eq_sub.1 this
    · change f P = P + 3 • (f (q P) - q P)
      rw [smul_sub, ← map_nsmul, hq, add_sub_cancel]
  exact add_eq_left.2 (three_smul_end_eq_zero_on_torsion (div 3 three_ne_zero) k₀ S h j P o)

section Model

open FieldOfDefinitionBounds AbelianVarietyArithmetic Hypotheses ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 Matrix Module diagonalEqualizer diagonalEqualizer.stepFiber

theorem IsBalancedAtLevelNine.of_proportional {g p : ℕ} [Fact p.Prime] {ι : AlgNumbers →+* PadicAlgCl p} {e : AlgNumbers →+* ℂ} {c c' : ℂ}
    {y y' : LayeredIndex (Fin g) 9 → AlgNumbers} (z : c ≠ 0) (h : ∀ a, c * e (y a) = c' * e (y' a)) (r : IsBalancedAtLevelNine ι y) :
    IsBalancedAtLevelNine ι y' := by
  intro a b
  obtain ⟨a₀, ha⟩ := Finite.exists_max fun a => ‖ι (y a)‖
  obtain ⟨b', t, q, ne, le⟩ := r a₀ b
  obtain ⟨ne', le'⟩ := dominant_of_proportional ι z h ⟨ne, fun a => (ha a).trans le⟩
  exact ⟨b', t, q, ne', le' a⟩

variable {K M : ComplexSubfield} [NumberField K] [NumberField M] {A : AbelianVariety3 K} {e : AlgNumbers →+* ℂ} {ε : ℚ → AlgNumbers}
  {g p : ℕ} {X : Ab M e ε (Fin g)} {π : RatCharSpace (Fin g) →+ GeometricPoint2 A} [Fact p.Prime] {ι : AlgNumbers →+* PadicAlgCl p}

omit [NumberField K] in
theorem inertia_fixed_iff_three_and_balanced (b : TorsionUniformization A X π) (t : p ≠ 3)
    (all : (∀ γ : absoluteGaloisGroup K, ActsByResiduePower ι 1 γ.1 → ∀ (j : ℕ) (P : GeometricPoint2 A), 3 ^ j • P = 0 → γ • P = P) →
      ∀ γ : absoluteGaloisGroup K, ActsByResiduePower ι 1 γ.1 → ∀ (N : ℕ) (P : GeometricPoint2 A), ¬ p ∣ N → N • P = 0 → γ • P = P) :
    (∀ γ : absoluteGaloisGroup K, ActsByResiduePower ι 1 γ.1 → ∀ (N : ℕ) (P : GeometricPoint2 A), ¬ p ∣ N → N • P = 0 → γ • P = P) ↔
      (∀ γ : absoluteGaloisGroup K, ActsByResiduePower ι 1 γ.1 → ∀ P : GeometricPoint2 A, 3 • P = 0 → γ • P = P) ∧ ∃ a₀, IsThreeDominant ι X.θ a₀ := by
  have pp : p.Prime := Fact.out
  have odd (j : ℕ) : ¬ p ∣ 3 ^ j := fun d =>
    t ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).1 (pp.dvd_of_dvd_pow d))
  obtain ⟨m, m₀, hm⟩ := b.ker.2
  refine ⟨fun h => ⟨fun γ f P => h γ f _ P (odd 1),
    (exists_dominant_three_torsion_point t fun τ f j y o => ?_).imp fun _ k => k.2⟩, fun ⟨three, a₀, u⟩ => all fun γ f => ?_⟩
  · obtain ⟨s, m, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m₀ p pp.ne_one
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (eq_zero_of_coprime_nsmul_eq_zero ((pp.coprime_iff_not_dvd.2 (odd j)).pow_left s) ?_ ?_)
    · rw [smul_sub, ← map_nsmul, sub_eq_zero]
      refine b.is_galois_of_algebraic_alg_closed τ (AbelianVarietyArithmetic.upper_companion b.le τ) rfl (p ^ s • a) (p ^ s • a)
        (h (AbelianVarietyArithmetic.upper_companion b.le τ) f (m * 3 ^ j) _ (fun r => (pp.dvd_mul.1 r).elim q (odd j)) ?_)
      rw [← map_nsmul, smul_comm, mul_smul, ← mul_smul]
      exact hm _ ((QuotientAddGroup.eq_zero_iff (3 ^ j • a)).1 o)
    · rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
  classical
  obtain ⟨S, hS⟩ := X.mollify.cont 162 (by norm_num)
  let β := finBasis ℚ M
  obtain ⟨k, k₀, hk⟩ := exists_pow_fixes_finset2 γ.1 (S ∪ Finset.univ.image fun i => (β i : AlgNumbers))
  have mem : ∀ z ∈ M, (γ ^ k).1 z = z := fun z hz => LinearMap.congr_fun (β.ext (f₁ := ((γ ^ k).1.toRingHom.toRatAlgHom.comp
    M.val).toLinearMap) (f₂ := M.val.toLinearMap) fun i => hk _ (by simp)) ⟨z, hz⟩
  have f' : ActsByResiduePower ι 1 (γ ^ k).1 := by simpa only [one_pow] using residuePower_pow f k
  refine fix_three_power_of_fix_three (fun n z => (Torsion5.geometric_divisibility_and_torsion K A n z).1) (DistribMulAction.toAddMonoidEnd _ _ γ)
    (three γ f) k₀ fun j P o => ?_
  rw [← map_pow]
  refine fixed_of_torsion_unipotent m₀ (fun N P n o => ?_) _ P (odd j) o
  have N₀ : 0 < N := Nat.pos_of_ne_zero fun c => n (c ▸ dvd_zero _)
  obtain ⟨a', ha'⟩ := b.jet_block_map_eq_top (γ ^ k • P) (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, by rw [smul_comm, o, smul_zero]⟩)
  obtain ⟨a, rfl⟩ := b.jet_block_map_eq_top P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, o⟩)
  rw [← ha', ← map_sub, ← map_nsmul]
  exact hm _ (QuotientAddGroup.eq_iff_sub_mem.1 ((b.is_galois_of_algebraic_alg_closed ⟨_, mem⟩ (γ ^ k) rfl a a' ha'.symm).symm.trans
    (u.FixesTorsion t (τ := ⟨_, mem⟩) f' (hS ⟨_, mem⟩ fun z hz => hk z (by simp [hz])) n a
      ((QuotientAddGroup.eq_zero_iff (N • a)).2 (b.ker.1 ((map_nsmul π N a).trans o))))))

end Model

open AbelianVarietyGalois Transcendence.K

variable {K : ComplexSubfield} [NumberField K] {A : AbelianVariety3 K} {e : AlgNumbers →+* ℂ} {g k : ℕ}

theorem UniformizationData.good_reduction_iff_level_nine (F : UniformizationData A e g) {Ω} {y : LayeredIndex (Fin g) 9 → AlgNumbers} (k₀ : k ≠ 0)
    (cover : IsPeriodLatticeCommensurable F.exp.ker Ω k) (rep : LatticeDescription e y (thetaNullValue 9 Ω)) (hLattice10 : HasCompatiblePeriodRepresentations A) {w : FinitePlace6 K}
    (t : ¬ placeDividesInt w 3) : GoodReduction3 A w ↔ ∀ E : CoordinateRankEmbedding w, IsBalancedAtLevelNine E.e y ∧ ∀ s : absoluteGaloisGroup K, ActsByResiduePower E.e 1 s.1 →
      ∀ P : GeometricPoint2 A, 3 • P = 0 → s • P = P := by
  obtain ⟨s, N, N₀, low, up⟩ := cover
  obtain ⟨κ, hKappa, hy⟩ := rep
  obtain ⟨_, Y, hY⟩ := hLattice10 e g F
  obtain ⟨ε, hε⟩ := diagonalEqualizer.K.exists_rational_exponential_lift e
  obtain ⟨P, hP⟩ := s.exists_differential_equiv_rat
  let j : V (Fin g) →+ diagonalEqualizer.stepFiber.KernelTestBounds (diagonalEqualizer.stepFiber.model5 A) e :=
    (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N.mulVec (remaining_condition Ω a)) := by rw [← hP]; rfl
  obtain ⟨M, _, X, π, b, rfl, -⟩ :=
    diagonalEqualizer.stepFiber.exists_ab_presentation_eq_period (A := diagonalEqualizer.stepFiber.model5 A) (j := j) ⟨F.dim_eq, s, ⟨fun a z => by
      obtain ⟨l, q⟩ := low _ ((hj a).symm.trans z)
      exact ThetaArithmetic.T.mem_lattice_iff_eq_integral_shift.2 ⟨_, P.injective (by
        rw [hP]; exact q.symm.trans (diagonalEqualizer.stepFiber.period_map_int_eq_fromCols_mulVec _ l).symm)⟩, k, k₀, fun l hl => by
      obtain ⟨a, rfl⟩ := ThetaArithmetic.T.mem_lattice_iff_eq_integral_shift.1 hl
      rw [map_nsmul, hj]
      exact (F.exp.map_nsmul _ _).symm.trans (up _ ⟨Sum.elim a.1 a.2, (diagonalEqualizer.stepFiber.period_map_int_eq_fromCols_mulVec _ _).symm⟩)⟩,
    _, F.parameter, F.exp, N, ⟨F.uniformization2.1, F.uniformization2.2, F.uniformization2.3, F.uniformization2.4⟩, N₀, hj⟩ hε
  have point (c : LayeredIndex (Fin g) 9) : Torsion5.withTensor (Torsion5.hpq2 c) = point2 c := by ext <;> simp [point2, Torsion5.withTensor, Torsion5.hpq2]
  have value (c) : κ * e (y c) = X.c * e (X.θ (Torsion5.hpq2 c)) :=
    (congrFun hy c).symm.trans (point c ▸ X.hFinMod.exceptionRateNNReal (Torsion5.hpq2 c) :)
  have c₀ : X.c ≠ 0 := (Jacobian2.exists_nonzero_half_translate X.hFinMod 0).elim fun _ => left_ne_zero_of_mul
  have hDvdIff (E : CoordinateRankEmbedding w) (m : ℕ) : placeDividesInt w m ↔ E.p ∣ m :=
    (Hypotheses.CoordinateRankEmbedding.place_divides_iff_prime_dvd ⟨E.p, E.e, E.above⟩ _).trans Int.natCast_dvd_natCast
  have ne (E : CoordinateRankEmbedding w) : E.p ≠ 3 := fun q => t ((hDvdIff E 3).2 q.dvd)
  have key (E : CoordinateRankEmbedding w) := inertia_fixed_iff_three_and_balanced (ι := E.e) b (ne E) fun h γ f N P n o =>
    hY.fixes_prime_to_p_torsion2 (ne E) h f n o
  refine ⟨fun h E => ?_, fun h γ ⟨E, f⟩ m R o => (key E).2 ⟨(h E).2, (exists_isBalancedMap_iff_balancedAtLevelNine (ne E)).2
    ((h E).1.of_proportional hKappa value)⟩ γ f m R fun d => o ((hDvdIff E m).2 d)⟩
  obtain ⟨three, hRest⟩ := (key E).1 fun γ f m R o => h γ ⟨E, f⟩ m R fun d => o ((hDvdIff E m).1 d)
  exact ⟨((exists_isBalancedMap_iff_balancedAtLevelNine (ne E)).1 hRest).of_proportional c₀ fun a => (value a).symm, three⟩

end PeriodLatticeRealization
