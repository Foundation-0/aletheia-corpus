/- Reading edition
Proves integer casting commutes with matrix-vector products and uses lattice and p-adic
congruence arguments to transfer congruence elements across rational intertwiners between
data.
-/

import P.PureShimura.M.ModularJetAlgebraStatementFramework
import P.PureShimura.A.ApproxClosureCongruenceLemmas
import P.PureShimura.A.AdjointCentralizerAlgebraFacts
import P.PureShimura.D.DenominatorBoundCalculus

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.Auxiliary56.X
open Matrix PureShimura2.L PureShimura2.scaleFactor5.SpanProjection PureShimura2.SubdataAndModularForms.A PureShimura2.ModularFunctionBounds.GaloisTransferData
open Z.logT (intMatrixSubring height_mul2 smul_mem_integral_of_den_dvd exists_mem_congruence_eq_one_add_smul basisChange_of_mem_congruence congr_one_of_mem_congruence exists_integral_of_congr_one eq_of_nat_smul_eq)
open W (AdmissibleExtension isIrreducibleDatum boundedIntegralGeneratorData reindexRat)
open E.Estimates31 (adCentralizer mem_centralizer_iff3 adCentralizer_mul_comm exists_scalar_mul)

theorem activeTorusProduct {W : Type} [AddCommGroup W] [Module ℚ W] (Λ : AddSubgroup W) (den : ∀ u, ∃ d : ℚ, d ≠ 0 ∧ d • u ∈ Λ)
    (sep : ∀ u, (∀ k : ℕ, (3 : ℚ)⁻¹ ^ k • u ∈ Λ) → u = 0) (ω : W) (c : Module.End ℚ W) (h : ∀ a ∈ Λ, ∃ b ∈ Λ, c a = a + 9 • b)
    (m : ℕ) (m0 : 0 < m) (e : (c ^ m) ω = ω) : c ω = ω := by
  have hPowCongr : ∀ i, ∀ a ∈ Λ, ∃ b ∈ Λ, (c ^ i) a = a + 9 • b := fun i a ha => by
    induction i with
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | succ i ih =>
      obtain ⟨b, b1, hbEq⟩ := ih
      obtain ⟨b', hbMem, hbEq2⟩ := h _ (add_mem ha (nsmul_mem b1 9))
      exact ⟨b + b', add_mem b1 hbMem, by rw [pow_succ', Module.End.mul_apply, hbEq, hbEq2, smul_add, add_assoc]⟩
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  obtain rfl | m1 := eq_or_ne m 1
  · simpa using e
  obtain ⟨q, hq, m, rfl⟩ := Nat.exists_prime_and_dvd m1
  have m0' := Nat.pos_of_mul_pos_left m0
  refine ih m (lt_mul_of_one_lt_left m0' hq.one_lt) m0' (sub_eq_zero.1 ?_)
  have s : ∑ i ∈ Finset.range q, (c ^ (m * i)) ((c ^ m) ω - ω) = 0 := by
    have := congrArg (· ω) (geom_sum_mul (c ^ m) q)
    simpa [← pow_mul, mul_comm m q, e, LinearMap.sum_apply, -map_sub] using this
  generalize (c ^ m) ω - ω = u at s
  obtain ⟨d, d0, d1⟩ := den u
  refine (smul_eq_zero_iff_right d0).1 (sep _ fun k => ?_)
  induction k with
  | zero => simpa using d1
  | succ k integrable_fderiv_smul =>
    rw [pow_succ', mul_smul]
    replace s := congrArg ((3 : ℚ)⁻¹ ^ k • d • ·) s
    simp only [Finset.smul_sum, ← map_smul, smul_zero] at s
    generalize (3 : ℚ)⁻¹ ^ k • d • u = v at s integrable_fderiv_smul
    choose b b1 hbEq using fun i => hPowCongr (m * i) v integrable_fderiv_smul
    simp only [hbEq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, ← Finset.smul_sum] at s
    have B := sum_mem fun i (_ : i ∈ Finset.range q) => b1 i
    generalize ∑ i ∈ Finset.range q, b i = B' at s B
    obtain rfl | n := eq_or_ne q 3
    · convert neg_mem B using 1
      linear_combination (norm := module) (9 : ℚ)⁻¹ • s
    obtain ⟨x, y, z⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hq Nat.prime_three).2 n)
    have : (3 : ℚ) • (y • v - (3 * x) • B') = (x * q + y * (3 : ℕ)) • v := by linear_combination (norm := module) (-x) • s
    rw [z, one_smul] at this
    rw [← this, inv_smul_smul₀ three_ne_zero]
    exact sub_mem (zsmul_mem integrable_fderiv_smul y) (zsmul_mem B _)
variable {D₀ D : Datum2} {α : Matrix (Fin D.n) (Fin D₀.n) ℚ} {p i j M Y : ℕ} {g₀ g₁ S : SquareMatrix D₀.n ℚ} {g g' : SquareMatrix D.n ℚ}
theorem eigenvalue_rigidity (s : isIrreducibleDatum D₀) (a : harm D₀.L g₀) (e : g₀ * g₁ = 1) (c : p.Coprime 3) (h1 : p ^ j • g₁ ∈ intMatrixSubring _) (hS : S ∈ intMatrixSubring _)
    (h : p ^ i • (g₀ - 1) = 9 • S) : ∀ ω ∈ boundedIntegralGeneratorData D₀, ω * g₀ = g₀ * ω := fun ω w => by
  have e' := mul_eq_one_comm.1 e
  have p0 : 0 < p := Nat.pos_of_ne_zero (by rintro rfl; simp at c)
  let u : (SquareMatrix D₀.n ℚ)ˣ := ⟨g₀, g₁, e, e'⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : SquareMatrix D₀.n ℚ ≃ₐ[ℚ] SquareMatrix D₀.n ℚ, ∀ A, τ A = g₀ * A * g₁ :=
    ⟨MulSemiringAction.toAlgEquiv ℚ _ (ConjAct.toConjAct u), fun _ => rfl⟩
  have mem : ∀ k, τ^[k] ω ∈ adCentralizer D₀.L ℚ ∧ Polynomial.aeval (τ^[k] ω) ω.charpoly = 0 := fun k => by
    induction k with
    | zero => exact ⟨mem_centralizer_iff3.2 w, aeval_self_charpoly ω⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', Polynomial.aeval_algHom_apply τ, ih.2, map_zero, hτ]
      refine ⟨mem_centralizer_iff3.2 fun x => ?_, rfl⟩
      rw [mul_assoc, a.inv2 e, ← mul_assoc, mul_assoc g₀, mem_centralizer_iff3.1 ih.1, ← mul_assoc, a, mulVec_mulVec, e, one_mulVec]
      simp only [mul_assoc]
  letI : CommRing (adCentralizer D₀.L ℚ) := { (inferInstance : Ring (adCentralizer D₀.L ℚ)) with mul_comm a b := Subtype.ext (adCentralizer_mul_comm D₀.mem a.2 b.2) }
  nontriviality (SquareMatrix D₀.n ℚ)
  haveI : NoZeroDivisors (adCentralizer D₀.L ℚ) := ⟨fun {x y} z => or_iff_not_imp_right.2 fun n => by
    obtain ⟨b, -, hb⟩ := exists_scalar_mul s y.2 fun o => n (Subtype.ext o)
    exact Subtype.ext ((mul_one _).symm.trans (by rw [← hb, ← mul_assoc, show x.1 * y.1 = 0 from congrArg Subtype.val z, zero_mul]; rfl))⟩
  haveI := NoZeroDivisors.to_isDomain (adCentralizer D₀.L ℚ)
  obtain ⟨k, l, lt, z⟩ := (ω.charpoly.rootSet_finite (adCentralizer D₀.L ℚ)).exists_lt_map_eq_of_forall_mem
    (f := fun k : ℕ => ⟨_, (mem k).1⟩) fun k => Polynomial.mem_rootSet'.2 ⟨(ω.charpoly_monic.map _).ne_zero,
      Subtype.ext ((Polynomial.aeval_algHom_apply (adCentralizer D₀.L ℚ).val _ _).symm.trans (mem k).2)⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt lt
  replace z : τ^[k] ω = τ^[k] (τ^[m + 1] ω) := (congrArg Subtype.val z).trans (Function.iterate_add_apply τ k (m + 1) ω)
  let Λ : AddSubgroup (SquareMatrix D₀.n ℚ) :=
    { carrier := {A | ∃ k : ℕ, p ^ k • A ∈ intMatrixSubring _}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨k, a⟩ ⟨l, b⟩ => ⟨k + l, by
        rw [smul_add, pow_add, mul_smul, mul_smul, smul_comm]; exact add_mem (nsmul_mem a _) (nsmul_mem b _)⟩
      neg_mem' := fun ⟨k, a⟩ => ⟨k, by rw [smul_neg]; exact neg_mem a⟩ }
  have := activeTorusProduct Λ (fun A => ?_) (fun A o => ?_) ω τ.toLinearMap (fun A ⟨k, o⟩ => ⟨((p : ℚ) ^ i)⁻¹ • ((S * A - A * S) * g₁),
    ⟨i + (k + j), ?_⟩, eq_of_nat_smul_eq (pow_pos p0 i) ?_⟩) (m + 1) m.succ_pos ((Module.End.pow_apply _ _ _).trans (τ.injective.iterate k z).symm)
  · rw [← show g₀ * ω * g₁ * g₀ = _ from congrArg (· * g₀) ((hτ ω).symm.trans this), mul_assoc, e', mul_one]
  · exact ⟨(∏ x : _ × _, (A x.1 x.2).den : ℕ), Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun _ _ => Rat.den_ne_zero _), 0, by
      rw [pow_zero, one_smul, Nat.cast_smul_eq_nsmul]
      exact smul_mem_integral_of_den_dvd fun a b => Finset.dvd_prod_of_mem (fun x : _ × _ => (A x.1 x.2).den) (Finset.mem_univ (a, b))⟩
  · ext a b
    by_contra n
    obtain ⟨l, B, hB⟩ := o (A a b).num.natAbs
    have : (3 ^ (A a b).num.natAbs : ℤ) * (B a b * (A a b).den) = p ^ l * (A a b).num := by
      have := congrFun (congrFun hB a) b
      simp only [RingHom.mapMatrix_apply, map_apply, eq_intCast, Matrix.smul_apply, nsmul_eq_mul, smul_eq_mul, inv_pow] at this
      qify
      rw [this, ← Rat.mul_den_eq_num]; push_cast; field_simp
    have := Int.natAbs_dvd_natAbs.2 ((Nat.isCoprime_iff_coprime.2 c.symm).pow.dvd_of_dvd_mul_left (Dvd.intro _ this))
    rw [Int.natAbs_pow] at this
    exact (Nat.le_of_dvd (Int.natAbs_pos.2 (Rat.num_ne_zero.2 n)) this).not_gt (Nat.lt_pow_self (by decide))
  · rw [pow_add, mul_comm, mul_smul, ← Nat.cast_smul_eq_nsmul ℚ (p ^ i), Nat.cast_pow, smul_inv_smul₀ (by positivity), pow_add,
      ← smul_mul_smul_comm, smul_sub, ← mul_smul_comm, ← smul_mul_assoc]
    exact mul_mem (sub_mem (mul_mem hS o) (mul_mem o hS)) h1
  · rw [smul_add, smul_comm _ 9, ← Nat.cast_smul_eq_nsmul ℚ (p ^ i) (_ • _), Nat.cast_pow, smul_inv_smul₀ (by positivity),
      ← smul_mul_assoc, smul_sub, ← smul_mul_assoc 9, ← mul_smul_comm 9, ← h, smul_mul_assoc, mul_smul_comm, ← smul_sub,
      smul_mul_assoc, ← smul_add]
    refine congrArg _ ((hτ A).trans ?_)
    simp [sub_mul, mul_sub, mul_assoc, e]
theorem first_joint_of_inputs (b : AdmissibleExtension D₀ D α M Y) (a : D₀.Hom D₀ g₀) (h : g * α = α * g₀) (c : ∀ ω ∈ boundedIntegralGeneratorData D, ω * g = g * ω) (e : g * g' = 1) :
    D.EquivariantBasisChanges D g := by
  have cm : ∀ {A B : SquareMatrix D.n ℚ}, (∀ ω ∈ boundedIntegralGeneratorData D, ω * A = A * ω) → (∀ ω ∈ boundedIntegralGeneratorData D, ω * B = B * ω) → ∀ ω ∈ boundedIntegralGeneratorData D, ω * (A * B) = A * B * ω :=
    fun u v ω w => by rw [← mul_assoc, u ω w, mul_assoc, v ω w, mul_assoc]
  have hm : harm D.L g := gen b (P := LinearMap.eqLocus (LinearMap.mulLeft ℚ g ∘ₗ adLinear D.L ℚ)
      (LinearMap.mulRight ℚ g ∘ₗ adLinear D.L ℚ ∘ₗ g.mulVecLin)) fun ω w x => by
    change g * ad D.L ℚ _ = ad D.L ℚ (g *ᵥ _) * g
    rw [mulVec_mulVec _ g, ← c ω w, ← mulVec_mulVec, (slotOf w).ad, (slotOf w).ad, ← mul_assoc, ← c ω w, mul_assoc, mul_assoc]
    refine congrArg _ (unique_of_compatible b (cm c fun _ w => w _) (cm (fun _ w => w _) c) ?_)
    rw [Matrix.mul_assoc, ← b.2.2.1, ← Matrix.mul_assoc, h, Matrix.mul_assoc, a.1, Matrix.mul_assoc, h,
      mulVec_mulVec, h, ← mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, b.2.2.1]
  have hY0Mem : D₀.y₀ ∈ D₀.X := mem_connectedComponentIn D₀.mem
  have m := b.2.2.2.1 _ hY0Mem
  have I : Is D.L D.L (realMatrix g) (realMatrix g') := ⟨by rw [← ratMatrixToReal_mul, e, realMatrix_one], fun x => by
      induction (mem_realSpan_top : x ∈ _) using Submodule.span_induction with
      | mem x a => obtain ⟨x, -, rfl⟩ := a; rw [realMatrix_mulVec_cast, ad_rat_cast_real, ad_rat_cast_real, ← ratMatrixToReal_mul, hm, ratMatrixToReal_mul]
      | zero => simp [ad_zero]
      | add x z _ _ a b => rw [mulVec_add, ad_add, ad_add, Matrix.mul_add, Matrix.add_mul, a, b]
      | smul c x _ a => rw [mulVec_smul, ad_smul, ad_smul, Matrix.mul_smul, Matrix.smul_mul, a]⟩
  refine ⟨scaleParameter.2 (IsUnit.of_mul_eq_one _ e), rfl, hm, fun x o => I.hermitianDomain2 (a := reindexRat α D₀.y₀) ?_ (mem_periods_of_mem_domain m) ((component_eq_domain m).ge o)⟩
  change realMatrix g *ᵥ realMatrix α *ᵥ D₀.y₀ ∈ D.X
  rw [mulVec_mulVec, ← ratMatrixToReal_mul, h, ratMatrixToReal_mul, ← mulVec_mulVec]
  exact b.2.2.2.1 _ (a.2 _ hY0Mem)
theorem int_cast_mulVec {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℤ) (x : Vec2 b ℤ) : matrixCentralizer (A *ᵥ x) = A.map (Int.cast : ℤ → ℚ) *ᵥ matrixCentralizer x :=
  funext (RingHom.map_mulVec (Int.castRingHom ℚ) A x)
theorem localShiftPoint (d : ∀ i j, (α i j).den ∣ M)
    (sp : ∀ a, (M : ℚ) • matrixCentralizer a ∈ Submodule.span ℤ {v | ∃ z x, E.boundedIntegralGeneratorData D ⊤ z ∧ v = Transfer4.queryKey z *ᵥ α *ᵥ matrixCentralizer x}) (q : ℚ)
    (c : ∀ ω ∈ boundedIntegralGeneratorData D, ω * g = g * ω) (h : q • g * α = α * S) (hS : S ∈ intMatrixSubring _) : M ^ 2 • q • g ∈ intMatrixSubring _ := by
  obtain ⟨S, rfl⟩ := hS
  obtain ⟨A, hA⟩ : ∃ A : Matrix _ _ ℤ, A.map (Int.cast : ℤ → ℚ) = (M : ℚ) • α := by
    choose c hc using d
    exact ⟨.of fun i j => (α i j).num * c i j, Matrix.ext fun i j => by
      rw [Matrix.smul_apply, hc i j]; simp [← Rat.mul_den_eq_num]; ring⟩
  have k : ∀ v ∈ Submodule.span ℤ {v | ∃ z x, E.boundedIntegralGeneratorData D ⊤ z ∧ v = Transfer4.queryKey z *ᵥ α *ᵥ matrixCentralizer x}, ∃ b, matrixCentralizer b = (M : ℚ) • (q • g) *ᵥ v :=
    fun v hvSpan => by
    induction hvSpan using Submodule.span_induction with
    | mem v hvSpan =>
      obtain ⟨z, x, w, rfl⟩ := hvSpan
      have hz : ∀ i, z * D.L.c i = D.L.c i * z := fun i => mulVec_injective (funext fun b => by
        simpa [ad, Pi.single_apply, show (D.L.c i).map Int.cast = D.L.c i from rfl] using (w (Pi.single i 1) trivial).2 b trivial)
      have : Transfer4.queryKey z ∈ boundedIntegralGeneratorData D := fun a => by
        simp only [ad, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
        exact Finset.sum_congr rfl fun i _ => congrArg _ ((map_mul (height_mul2 _) _ _).symm.trans
          ((congrArg _ (hz i)).trans (map_mul (height_mul2 _) _ _)))
      refine ⟨z *ᵥ A *ᵥ S *ᵥ x, ?_⟩
      rw [int_cast_mulVec, int_cast_mulVec, int_cast_mulVec, hA, smul_mulVec, mulVec_smul, mulVec_mulVec _ (q • g), smul_mul_assoc, ← c _ this,
        ← mul_smul_comm, ← mulVec_mulVec, mulVec_mulVec _ (q • g), h, ← mulVec_mulVec]; rfl
    | zero => exact ⟨0, funext fun _ => by simp [matrixCentralizer]⟩
    | add u v _ _ a b =>
      obtain ⟨⟨a, a1⟩, b, b1⟩ := And.intro a b
      exact ⟨a + b, by rw [mulVec_add, smul_add, ← a1, ← b1]; exact funext fun _ => Int.cast_add _ _⟩
    | smul r v _ a =>
      obtain ⟨a, a1⟩ := a
      exact ⟨r • a, by rw [mulVec_smul, smul_comm, ← a1]; exact funext fun _ => by simp [matrixCentralizer]⟩
  choose b hb using fun j => k _ (sp (Pi.single j 1))
  refine ⟨.of fun i j => b j i, Matrix.ext fun i j => (congrFun (hb j) i).trans ?_⟩
  rw [show matrixCentralizer (Pi.single j 1) = Pi.single j 1 from funext fun l => by simp [matrixCentralizer, Pi.single_apply]]
  simp [mulVec_smul]; ring
theorem guardedPhi (s : isIrreducibleDatum D₀) (M0 : 0 < M) (hCubeMul : 3 ∣ M) (b : AdmissibleExtension D₀ D α M Y) (d : ∀ i j, (α i j).den ∣ M)
    (sp : ∀ a, (M : ℚ) • matrixCentralizer a ∈ Submodule.span ℤ {v | ∃ z x, E.boundedIntegralGeneratorData D ⊤ z ∧ v = Transfer4.queryKey z *ᵥ α *ᵥ matrixCentralizer x}) (c : M.Coprime p)
    (a : D₀.EquivariantBasisChanges D₀ g₀) (h0 : p ^ j • g₀ ∈ intMatrixSubring _) (h1 : p ^ j • g₀⁻¹ ∈ intMatrixSubring _) (hS : S ∈ intMatrixSubring _) (h : p ^ i • (g₀ - 1) = M ^ 3 • S) :
    ∃ g, D.EquivariantBasisChanges D g ∧ α * g₀ = g * α ∧ p ^ j • g ∈ intMatrixSubring _ ∧ p ^ j • g⁻¹ ∈ intMatrixSubring _ ∧ ∃ T ∈ intMatrixSubring _, p ^ i • (g - 1) = M • T := by
  have e := mul_inv_cancel2 a
  have e' := mul_eq_one_comm.1 e
  have Mq : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  obtain ⟨m, hm⟩ : 9 ∣ M ^ 3 := (show 9 ∣ 3 ^ 3 by decide).trans (pow_dvd_pow_of_dvd hCubeMul 3)
  have n := eigenvalue_rigidity s a.2.2.1 e (c.coprime_dvd_left hCubeMul).symm h1 (nsmul_mem hS m) (by rw [h, hm, mul_smul])
  have one : ∀ {i g₀ S}, (∀ ω ∈ boundedIntegralGeneratorData D₀, ω * g₀ = g₀ * ω) → p ^ j • g₀ ∈ intMatrixSubring _ → S ∈ intMatrixSubring _ → p ^ i • (g₀ - 1) = M ^ 3 • S → ∃ g,
      g * α = α * g₀ ∧ (∀ ω ∈ boundedIntegralGeneratorData D, ω * g = g * ω) ∧ p ^ j • g ∈ intMatrixSubring _ ∧ ∃ T ∈ intMatrixSubring _, p ^ i • (g - 1) = M • T :=
    fun {i g₀ S} n h0 hS h => by
    obtain ⟨_, k⟩ := ext s n
    obtain ⟨g, g1, g2, -⟩ := k D α M Y b
    have t1 := localShiftPoint d sp (p ^ j : ℕ) g2 (by rw [Matrix.smul_mul, g1, Nat.cast_smul_eq_nsmul, Matrix.mul_smul]) h0
    have t2 := localShiftPoint (g := g - 1) d sp (((M ^ 3 : ℕ) : ℚ)⁻¹ * (p ^ i : ℕ)) (fun ω w => by rw [mul_sub, sub_mul, g2 ω w]; simp) (by
      rw [Matrix.smul_mul, Matrix.sub_mul, g1, Matrix.one_mul, ← Matrix.mul_one α, Matrix.mul_assoc, ← Matrix.mul_sub,
        ← Matrix.mul_smul, one_mul, mul_smul, Nat.cast_smul_eq_nsmul, h, ← Nat.cast_smul_eq_nsmul ℚ,
        inv_smul_smul₀ (by positivity), Matrix.mul_one]) hS
    have hSmulEq : p ^ i • (g - 1) = M • M ^ 2 • (((M ^ 3 : ℕ) : ℚ)⁻¹ * (p ^ i : ℕ)) • (g - 1) := by
      simp only [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
      congr 1; push_cast; field_simp
    rw [Nat.cast_smul_eq_nsmul] at t1
    obtain ⟨T, u1, hTEq⟩ := AlgebraicIdempotentExists.Q.exists_div_of_coprime_smul t1 (nsmul_mem (add_mem (nsmul_mem t2 M) (nsmul_mem (one_mem _) (p ^ i))) (p ^ j))
      (c.pow 2 i) (by rw [← hSmulEq, ← smul_add, sub_add_cancel, smul_comm, smul_comm (p ^ i)])
    exact ⟨g, g1, g2, eq_of_nat_smul_eq (pow_pos M0 2) hTEq ▸ u1, _, t2, hSmulEq⟩
  obtain ⟨g, g1, g2, hComp10, hComp11⟩ := one n h0 hS h
  obtain ⟨g', hAdjointPairs, hKAddTwo, hLower, -⟩ := one (i := j + i) (fun ω w => by
    rw [← one_mul (ω * _), ← e', mul_assoc, ← mul_assoc g₀, ← n ω w, mul_assoc, e, mul_one]) h1 (neg_mem (mul_mem h1 hS)) (by
    rw [smul_neg, ← mul_smul_comm, ← h, smul_mul_smul_comm, ← pow_add, ← smul_neg, mul_sub, e', mul_one, neg_sub])
  have gg : g * g' = 1 := unique_of_compatible b (fun ω w => by rw [← mul_assoc, g2 ω w, mul_assoc, hKAddTwo ω w, mul_assoc]) (fun _ _ => by simp) (by
    rw [Matrix.mul_assoc, hAdjointPairs, ← Matrix.mul_assoc, g1, Matrix.mul_assoc, e, Matrix.mul_one, Matrix.one_mul])
  exact ⟨g, first_joint_of_inputs b a.2.2 g1 g2 gg, g1.symm, hComp10, inv_eq_right_inv gg ▸ hLower, hComp11⟩

theorem isogeny_conjugation_holds : correspondenceIntertwinesLevelGroups := fun D₀ D n X Γ M A s ⟨_, _, lv, _, _, _, _, Y, _, _, hA⟩ α m => by
  obtain ⟨b, d, -, sp⟩ := hA α m
  refine ⟨fun γ h => ?_, fun p E pp c g₀ h => ?_⟩
  · obtain ⟨S, s1, s2⟩ := exists_integral_of_congr_one (congr_one_of_mem_congruence h)
    obtain ⟨g, g1, g2, -, -, T, t1, t2⟩ := guardedPhi (i := 0) (j := 0) s lv.1 lv.2.1 b d sp M.coprime_one_right (basisChange_of_mem_congruence h)
      (nsmul_mem (AlgebraicIdempotentExists.Q.evalPolynomial_mem_entrywiseBound γ) _) (inv_eq_right_inv (AlgebraicIdempotentExists.Q.evalPolynomial_mul_inv γ) ▸ nsmul_mem (AlgebraicIdempotentExists.Q.evalPolynomial_mem_entrywiseBound γ⁻¹) _) s1
      ((one_smul _ _).trans (sub_eq_of_eq_add' s2))
    obtain ⟨γ', a, rfl⟩ := exists_mem_congruence_eq_one_add_smul g1 t1 (eq_add_of_sub_eq' ((one_smul ℕ _).symm.trans t2))
    exact ⟨γ', a, g2⟩
  obtain ⟨j, l, hJL⟩ := h.2.1
  obtain ⟨i, S, s1, s2⟩ := AlgebraicIdempotentExists.Q.eqv_one_iff.1 h.2.2
  obtain ⟨g, g1, g2, hComp10, hComp11, t⟩ := guardedPhi s lv.1 lv.2.1 b d sp c (AlgebraicIdempotentExists.Q.equivariant_of_mem_approxClosure h) (AlgebraicIdempotentExists.Q.intMatrix_denom_iff.1 hJL).2.2.1 (AlgebraicIdempotentExists.Q.intMatrix_denom_iff.1 hJL).2.2.2 s1 s2
  exact ⟨g, ⟨g1.2.2, ⟨j, l, AlgebraicIdempotentExists.Q.intMatrix_denom_iff.2 ⟨hJL.1, (Z.logT.isUnit_det_of_basisChange g1).ne_zero, hComp10, hComp11⟩⟩, AlgebraicIdempotentExists.Q.eqv_one_iff.2 ⟨i, t⟩⟩, g2⟩

end PureShimura2.Auxiliary56.X
