/- Reading edition
Combines explicit height bounds on generators, dual bases and coefficients to produce a
unitary lattice correction whose controlling exponent is bounded by an explicit tower
function of the height.
-/

import P.PureShimura.H.HeightBoundedMatrixAlgebraEstimates

set_option autoImplicit false
noncomputable section
namespace PureShimura2.CommutantLifting
open Matrix Finset
variable {n Q : ℕ} {ψ a e : M n ℚ} {A C : Subalgebra ℚ (M n ℚ)} {U : Fin 2 → Submodule ℚ (M n ℚ)} {Ψ : M n (MvPolynomial (Fin n × Fin n) ℚ)}
  {S S' : Set (M n ℚ)}
def HasBoundedBasis (Q : ℕ) (A : Subalgebra ℚ (M n ℚ)) : Prop := ∃ r ≤ Q, ∃ b b' : Fin r → M n ℚ, smallCols A.toSubmodule b b' ∧ ∀ i, EntriesBounded 7 Q (b i) ∧ EntriesBounded 7 Q (b' i)
variable (g₀ : GrowthBounds.ScaleAtLeast65536 Q) (hnSqLe : n * n ≤ Q) (lin : PseudoInverseHeightBound)
include g₀ hnSqLe lin
theorem exists_bounded_conjugator (f : IsAdmissibleData2 ψ a e A C U Ψ) (hBlocksB : HasBoundedBasis Q (B a)) (hcLe3 : HasBoundedBasis Q A) (hSpan30 : ∀ x ∈ C, x ∈ Submodule.span ℚ {y | y ∈ C ∧ EntriesBounded 6 Q y})
    (isFormula_set_eq : EntriesBounded 0 Q e) (hCoeffHeight8 : ∀ i j m, ((Ψ i j).coeff m).den ≤ Q) : ∃ (S S' : Set (M n ℚ)) (c₀ : ℕ),
    (∀ x ∈ S ∪ S', EntriesBounded 15 Q x) ∧ c₀ ≤ GrowthBounds.E 8 Q ∧ S ⊆ B a ∧ S' ⊆ A ∧ 0 < c₀ ∧
    ∀ (R : Type) [Ring R] [Algebra ℚ R] [StarRing R] [Algebra ℝ R] [Module.Finite ℝ R] [Nontrivial R] (κ : M n ℚ →ₗ[ℚ] R) q Λ₀ Λ E tr,
    StarEmbedding ψ a κ → OrderData q Λ₀ Λ E tr → 0 < q → c₀ ∣ q → (∀ x ∈ S, q • κ x ∈ Λ₀ ∧ tr (κ x) ≤ q) → (∀ x ∈ S', q • κ x ∈ Λ) →
    ∀ (N : ℕ) (g u : R), 0 < N → g = 1 + (q ^ 8 * N) • u → u ∈ Λ → star g * g = 1 → g * star g = 1 → g * (1 - κ e) = 1 - κ e →
    (∀ c ∈ C, e * c * e = c → κ c ∈ E ∧ star g * κ c * g ∈ E) → ∃ G, ∃ v ∈ Λ, G = 1 + N • v ∧ star G * G = 1 ∧ G * κ e = g * κ e ∧
      (∀ c ∈ C, Commute (κ c) G) ∧ ∀ j (W : Submodule ℚ R), (∀ z, (∀ y, Commute y z) → ∀ y ∈ U j, (z + star z) * κ y ∈ W) →
        ∀ x ∈ U j, G * κ x * star G ∈ W := by
  have sk := f.fx.sk
  obtain ⟨AB, hBoxBound, hABProp, hABExtra⟩ := f.le
  obtain ⟨e1, e2, hInvTwelveSq⟩ := f.hIdem4
  obtain ⟨_, lb, b, b', hb, hSymplectic⟩ := hBlocksB
  obtain ⟨ν, n1, hNuSpec, hNuAux⟩ := exists_bounded_commuting_inverse g₀ hnSqLe lin f.fx lb hb hSymplectic
  obtain ⟨basisCard, -, c, c', hc, hBasisSpec⟩ := hcLe3
  let C₀ := C.toSubmodule ⊓ LinearMap.eqLocus (LinearMap.mulLeftRight ℚ (e, e)) .id
  have hMapMem13 : ∀ x ∈ C₀, degree4 ψ x ∈ C₀ := fun x p => ⟨f.hMapMem13 x p.1, by
    simpa only [sk.mul, e2, ← mul_assoc] using! congrArg (degree4 ψ) (show e * x * e = x from p.2)⟩
  have centralizer_killing_nondegenerate : Nondegenerate3 C₀ := fun x p h => by_contra fun z => (f.pos x p.1 p.2 z).ne' ((trace_mul_comm _ _).trans (h _ (hMapMem13 x p)))
  obtain ⟨_, d, hd, d0⟩ := exists_dual_basis_of_involution (U := C₀) (degree4 ψ) hMapMem13 sk.hInvol (fun x y => by rw [← sk.translateWitt, sk.mul, sk.hInvol]) centralizer_killing_nondegenerate
  have symplecticLieSubmodule : Submodule.span ℚ {y | y ∈ C₀ ∧ EntriesBounded 8 Q y} = C₀ := le_antisymm (Submodule.span_le.2 fun _ p => p.1) fun x p => by
    rw [← show e * x * e = x from p.2]
    refine Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap (LinearMap.mulLeftRight ℚ (e, e)) _)).2 (fun y r => ?_) (hSpan30 x p.1))
    exact Submodule.subset_span ⟨⟨C.mul_mem (C.mul_mem hInvTwelveSq r.1) hInvTwelveSq, show e * (e * y * e) * e = e * y * e by
      rw [← mul_assoc, ← mul_assoc, e1, mul_assoc, e1]⟩, mul15 g₀ hnSqLe (mul15 g₀ hnSqLe isFormula_set_eq.mono r.2) isFormula_set_eq.mono⟩
  obtain ⟨_, ld, d₁, d₂, hd₁, sd⟩ := exists_dual_basis_bounded g₀ hnSqLe lin symplecticLieSubmodule centralizer_killing_nondegenerate fun _ p => p.2
  have hTraceInvPos : ∀ i, 0 < (degree4 ψ (d i) * d i).trace⁻¹ := fun i => inv_pos.2 (f.pos _ (hd.m i).1 (hd.m i).2 fun z => d0 i (by simp [z]))
  generalize hw : (fun i => (degree4 ψ (d i) * d i).trace⁻¹) = w
  simp only [congrFun hw] at hd hTraceInvPos
  have hCommMem : ∀ y, (∀ x ∈ A, Commute x y) → ∀ x ∈ C₀, y * x ∈ C₀ ∧ x * y ∈ C₀ := fun y p x r => by
    have : e * x * e = x := r.2
    exact ⟨⟨C.mul_mem (f.stabilizer_proj_eq_of_cond_indep y p).1 r.1, show e * (y * x) * e = y * x by
      rw [← mul_assoc, (f.stabilizer_proj_eq_of_cond_indep y p).2, mul_assoc y, mul_assoc y, this]⟩, C.mul_mem r.1 (f.stabilizer_proj_eq_of_cond_indep y p).1, show e * (x * y) * e = x * y by
      rw [← mul_assoc, mul_assoc _ y, ← (f.stabilizer_proj_eq_of_cond_indep y p).2, ← mul_assoc, this]⟩
  have hSumMem : ∀ x, ∑ i, d i * x * w i • degree4 ψ (d i) ∈ A := fun x => mem_of_commute_double_centralizer f.nd fun y p => (hd.stabilizer_proj_eq_of_cond_indep (hCommMem y p) x).symm
  have hMemB : ∀ i, d i ∈ B a ∧ w i • degree4 ψ (d i) ∈ B a := fun i => ⟨hBoxBound (hd.m i).1, hBoxBound (hd.m' i).1⟩
  obtain ⟨c₁, c1, hc1, s1⟩ : ∃ c₁ : ℕ, 0 < c₁ ∧ (∀ i : (Fin basisCard ⊕ Fin basisCard) × Fin n × Fin n, ∃ z : ℤ, c₁ • i.1.elim c c' i.2.1 i.2.2 = z) ∧
      c₁ = (GrowthBounds.E 7 Q).factorial := ⟨_, Nat.factorial_pos _, fun ⟨i, j, l⟩ => factorial_smul_rat_int_of_den_le (by
        cases i; exacts [((hBasisSpec _).1 j l).2, ((hBasisSpec _).2 j l).2]), rfl⟩
  let c₂ := fun _ : Fin n × Fin n => Q.factorial
  have c2 : ∀ i, 0 < c₂ i := fun _ => Q.factorial_pos
  have hFinite := fun i : Fin n × Fin n => factorial_smul_aeval_mem_of_den_le (hCoeffHeight8 i.1 i.2)
  refine ⟨{1, ∑ i, w i • degree4 ψ (d i) * d i} ∪ (Set.range b ∪ Set.range fun i => b' i * ν), Set.range c ∪ (Set.range c' ∪ Set.range
    fun j => ∑ i, d i * c' j * w i • degree4 ψ (d i)), 3 * (c₁ * ∏ i, c₂ i), ?_, ?_, ?_, ?_,
    mul_pos three_pos (mul_pos c1 (prod_pos fun i _ => c2 i)), ?_⟩
  · rintro _ (((rfl | rfl) | ⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact one6 g₀
    · exact (congrArg (EntriesBounded 15 Q) (hd.symm.evaluation_eq_and_mem_of_height_bounds hd₁.symm (LinearMap.mul ℚ _))).mpr (sum4 g₀ ld fun i => mul15 g₀ hnSqLe (sd i).2 (sd i).1.2.mono)
    · exact (hSymplectic i).1.mono
    · exact (mul15 g₀ hnSqLe (hSymplectic i).2.mono hNuAux).mono
    · exact (hBasisSpec i).1.mono
    · exact (hBasisSpec i).2.mono
    exact (congrArg (EntriesBounded 15 Q) (hd.sum_eq2 hd₁ (c' i))).mpr (sum4 g₀ ld fun j => mul15 g₀ hnSqLe (mul15 g₀ hnSqLe (sd j).1.2 (hBasisSpec i).2.mono).mono (sd j).2)
  · rw [s1, prod_const, card_univ]
    exact GrowthBounds.le_E_succ_of_Le g₀ (GrowthBounds.Le.mono (j := 6) (.mul .discriminant_estimates_le_bound (.mul (.factorial3 (.pairSub le_rfl)) (.pow (.factorial3 (.pairSub (GrowthBounds.le_E 7 Q)))
      (.pairSub (GrowthBounds.le_E_of_le 7 (by simpa using hnSqLe)))))))
  · rintro _ ((rfl | rfl) | ⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [one_mem _, sum_mem fun i _ => mul_mem (hMemB i).2 (hMemB i).1, hb.m i, (B a).mul_mem (hb.m' i) (hNuSpec a (Commute.refl a))]
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [hc.m i, hc.m' i, hSumMem _]
  intro R _ _ _ _ _ _ κ q Λ₀ Λ E tr k r q0 coordWeight hS hS' N g u hPos13 eg hBound12 g1 g2 hComp10 hCommAux
  obtain ⟨Z, _, _, _, _, _, _, τ, inj, exists_preimage_of_fixed⟩ := exists_center_star_subring R
  obtain ⟨s, π, t, hT⟩ := exceptionRateNNReal f.fx hb n1 hNuSpec k inj exists_preimage_of_fixed
  obtain ⟨q', hq⟩ := (dvd_mul_right _ _).trans coordWeight
  have hTraceLt : ∀ x ∈ _, ∀ j, 2 * tr (κ x) < (q ^ (j + 2) * N : ℕ) := fun x p j => (mul_le_mul_of_nonneg_left (hS x p).2 two_pos.le).trans_lt (by
    have := mul_pos (pow_pos q0 j) hPos13
    have : 3 ≤ q := by omega
    exact_mod_cast (by rw [pow_add, mul_right_comm, sq]; nlinarith : 2 * q < q ^ (j + 2) * N))
  let O := Λ.comap (algebraMap Z R)
  have cm : ∀ {j}, c j ∈ B a ∧ c' j ∈ B a := ⟨AB (hc.m _), AB (hc.m' _)⟩
  have T1 : ∀ x y, (s (x * y)).trace = (s (y * x)).trace := fun x y => by rw [t.scaleChain, t.scaleChain, trace_mul_comm]
  have hTraceMem : ∀ x ∈ Λ, q ^ 2 • (s x).trace ∈ O := fun x p => by
    obtain ⟨A, A', i, i', h⟩ := r.powAct
    refine (h _).2 ?_
    rw [← Algebra.commutes, mul_assoc, i', mul_one, ← one_mul x, ← i, mul_assoc, T1, map_nsmul, hT, smul_sum]
    refine sum_mem fun i _ => ?_
    simpa only [smul_mul_assoc, mul_smul_comm, smul_smul, sq] using
      mul_mem (mul_mem (hS _ (.inr (.inl ⟨i, rfl⟩))).1 ((h x).1 p)) (hS _ (.inr (.inr ⟨i, rfl⟩))).1
  have hTraceMulMem : ∀ y ∈ _, ∀ x ∈ Λ, q ^ 3 • (s (κ y * x)).trace ∈ O := fun y p x m => by
    simpa only [smul_mul_assoc, map_nsmul, trace_smul, smul_smul, ← pow_succ] using hTraceMem _ (mul_mem (hS' y p) m)
  have hSumMemLambda : ∀ (z : Fin basisCard → Z) j, (∀ i, q ^ j • z i ∈ O) → q ^ (j + 1) • π (∑ i, z i • up Z (c i)) ∈ Λ := fun z j h => by
    simpa only [map_sum, map_smul, t.pu cm.1, smul_sum, map_nsmul, smul_mul_smul_comm, ← pow_succ, ← Algebra.smul_def] using
      Λ.sum_mem (t := univ) fun i _ => mul_mem (show algebraMap Z R _ ∈ Λ from h i) (hS' _ (.inl ⟨i, rfl⟩))
  have hUpMem : ∀ (i : Fin basisCard ⊕ Fin basisCard) j l, q • up Z (i.elim c c') j l ∈ O := fun i j l => by
    obtain ⟨_, rfl⟩ := ((dvd_mul_right _ _).mul_left 3).trans coordWeight
    obtain ⟨z, h⟩ := hc1 (i, j, l)
    rw [mul_comm, mul_smul, up_apply3, ← map_nsmul, h, map_intCast]
    exact nsmul_mem (intCast_mem O z) _
  have sc : ∀ {y x}, y ∈ B a → Commute (κ y) x → Commute (up Z y) (s x) := fun p h =>
    (t.sl p _).1.symm.trans ((congrArg s h).trans (t.sl p _).2)
  have ex : ∀ x, (∀ y, (∀ x ∈ A, Commute x y) → Commute (κ y) x) → ∑ j, (s (κ (c' j) * x)).trace • up Z (c j) = s x := fun x h => by
    simpa only [t.sl cm.2] using hc.expand_of_commute_centralizer fun y p => (sc (hBoxBound (f.stabilizer_proj_eq_of_cond_indep y p).1) (h y p)).symm
  obtain ⟨P, hP⟩ : ∃ P : R →+ R, ∀ x, ∑ i, κ (w i • degree4 ψ (d i)) * (x * κ (d i)) = P x := ⟨AddMonoidHom.mk'
    (fun x => ∑ i, κ (w i • degree4 ψ (d i)) * (x * κ (d i))) fun x y => by
    simp only [mul_add, add_mul, sum_add_distrib], fun _ => rfl⟩
  have hPMem : ∀ x ∈ Λ, q ^ 4 • P x ∈ Λ := fun x m => by
    rw [← t.hOrderAux (P x), ← ex _ fun y p => ?_]
    · refine hSumMemLambda _ 3 fun j => ?_
      convert hTraceMulMem _ (.inr (.inr ⟨j, rfl⟩)) x m using 2
      simp only [← hP, mul_sum, sum_mul, map_sum, trace_sum, k.mul (hMemB _).1 (mul_mem cm.2 (hMemB _).2), k.mul cm.2 (hMemB _).2, mul_assoc,
        T1 (κ (d _))]
    have : ∑ i, κ (y * w i • degree4 ψ (d i)) * (x * κ (d i)) = ∑ i, κ (w i • degree4 ψ (d i)) * (x * κ (d i * y)) :=
      hd.symm.sum_mul_comm (((LinearMap.mul ℚ R).compl₂ (LinearMap.mulLeft ℚ x)).compl₁₂ κ κ) (hCommMem y p)
    simpa only [Commute, SemiconjBy, ← hP, mul_sum, sum_mul, mul_assoc, k.mul (hBoxBound (f.stabilizer_proj_eq_of_cond_indep y p).1) (hMemB _).2,
      k.mul (hMemB _).1 (hBoxBound (f.stabilizer_proj_eq_of_cond_indep y p).1)] using this
  have hGMem : g ∈ Λ := eg ▸ add_mem (one_mem _) (nsmul_mem hBound12 _)
  have sg : star g = 1 + (q ^ 8 * N) • star u := by rw [eg, star_add, star_one, star_nsmul]
  have hCommG : ∀ x ∈ C₀, Commute (κ x) g := fun x p => by
    obtain ⟨-, -, j, hj⟩ := r.st _ (add_mem (mul_mem (hPMem _ (r.st u hBound12).1) hGMem) (nsmul_mem (mul_mem (hPMem 1 (one_mem _)) hBound12) q))
    have := eq_of_trace_congruence r.exists_theta_specialSet r.pos (w := w) (k := fun i => κ (d i)) (k' := fun i => star g * κ (d i) * g) (N := q ^ 3 * N) (t := -j)
      (fun i => ⟨hTraceInvPos i, (hCommAux _ (hd.m i).1 (hd.m i).2).1, (hCommAux _ (hd.m i).1 (hd.m i).2).2, by
        simp only [star_mul, star_star, mul_assoc, r.hScaledBound (star g), g2, mul_one, ← mul_assoc g, one_mul]⟩) (by
        have p1 := hP 1
        have p2 := congrArg (· * g) (hP (star g))
        simp only [map_smul, k.st (hMemB _).1, one_mul, sum_mul, mul_assoc _ _ g] at p1 p2
        simp only [mul_assoc _ _ g, p1, p2, Int.cast_neg, ← hj, mul_neg, ← nsmul_eq_mul, ← map_nsmul tr, ← map_sub, ← map_neg]
        rw [sg, map_add, add_mul, show P 1 * g = P 1 + (q ^ 8 * N) • (P 1 * u) by
          rw [eg, mul_add, mul_one, mul_smul_comm]]
        simp only [smul_mul_assoc, map_nsmul P]
        congr 1
        module) (by simpa only [map_sum, k.mul (hMemB _).2 (hMemB _).1, map_smul, k.st (hMemB _).1] using hTraceLt _ (.inl (.inr rfl)) 1)
    rw [← hd.e x p, map_sum]
    refine Commute.sum_left _ _ _ fun i _ => map_smul κ _ _ ▸ Commute.smul_left ?_ _
    simpa only [← mul_assoc, g2, one_mul] using! (congrArg (g * ·) (this i)).symm
  have hPosScale := mul_pos (pow_pos q0 8) hPos13
  have hCommU : ∀ {x}, Commute x g → Commute x u := fun h => nsmul_injective hPosScale (by
    simpa only [eg, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, add_right_inj] using h.eq)
  have hUKappaE : u * κ e = u := (sub_eq_zero.1 (nsmul_injective hPosScale (by
    rwa [eg, add_mul, one_mul, smul_mul_assoc, add_eq_left, mul_one_sub, ← smul_zero (q ^ 8 * N)] at hComp10))).symm
  have hEx := ex u fun y p => by
    have h1 := hCommU (hCommG e ⟨hInvTwelveSq, show e * e * e = e by rw [e1, e1]⟩)
    have h2 := (hCommU (hCommG _ (hCommMem y p e ⟨hInvTwelveSq, show e * e * e = e by rw [e1, e1]⟩).1)).eq
    rwa [k.mul (hBoxBound (f.stabilizer_proj_eq_of_cond_indep y p).1) (hBoxBound hInvTwelveSq), mul_assoc, h1.eq, hUKappaE, ← k.mul (hBoxBound (f.stabilizer_proj_eq_of_cond_indep y p).1) (hBoxBound hInvTwelveSq), ← (f.stabilizer_proj_eq_of_cond_indep y p).2,
      k.mul (hBoxBound hInvTwelveSq) (hBoxBound (f.stabilizer_proj_eq_of_cond_indep y p).1), ← mul_assoc, hUKappaE] at h2
  have hEntryMem : ∀ i j, (q ^ 4 • s u) i j ∈ O := fun i j => by
    simpa only [← hEx, Matrix.smul_apply, Matrix.sum_apply, smul_sum, smul_mul_smul_comm, ← pow_succ, smul_eq_mul] using!
      O.sum_mem (t := univ) fun l _ => mul_mem (hTraceMulMem _ (.inr (.inl ⟨l, rfl⟩)) u hBound12) (hUpMem (.inl l) i j)
  have y2 : ∀ i j, (q ^ 5 • (s u + entrywiseStarEnd (s u))) i j ∈ O := fun i j => by
    have : q • star ((q ^ 4 • s u) i j) ∈ O := by
      simpa only [← algebraMap_star_comm, ← map_nsmul] using! (r.st _ (hEntryMem i j)).1
    simpa only [Matrix.smul_apply, Matrix.add_apply, smul_add, star_nsmul, smul_smul, ← pow_succ'] using!
      add_mem (nsmul_mem (hEntryMem i j) q) this
  have hSelfMem : a ∈ B a := Commute.refl a
  obtain ⟨l, hl⟩ := exists_preimage_of_fixed (κ a) (k.exists_preimage_of_fixed _ fun y p => (k.mul p hSelfMem).symm.trans ((congrArg κ (Commute.symm p)).trans (k.mul hSelfMem p)))
  have a1 : ∀ x, up Z a * s x = l • s x ∧ s x * up Z a = l • s x := fun x => by
    simp only [← (t.sl hSelfMem x).1, ← (t.sl hSelfMem x).2, ← hl, ← Algebra.commutes, ← Algebra.smul_def, map_smul, and_self]
  have a2 : ∀ x, up Z a * entrywiseStarEnd (s x) = -l • entrywiseStarEnd (s x) := fun x => by
    simpa only [map_mul, mapMatrix_up, smul6, show star l = -l from inj (by
      rw [algebraMap_star_comm, map_neg, hl, ← k.st hSelfMem, f.fx.as, map_neg])] using congrArg entrywiseStarEnd (a1 x).1
  have hSFrobZero : ∀ x y, s x * entrywiseStarEnd (s y) = 0 := fun x y => by
    refine (((f.fx.kerFixedField a fun _ p => Commute.symm p).2 f.fx.a0).map (up Z)).mul_right_eq_zero.1 (nsmul_injective two_pos ?_)
    have := mul_assoc (s x) (up Z a) (entrywiseStarEnd (s y))
    rw [(a1 x).2, a2, smul_mul_assoc, mul_smul_comm, neg_smul] at this
    rw [← mul_assoc, (a1 x).1, smul_mul_assoc, two_smul, smul_zero, add_eq_zero_iff_eq_neg, ← this]
  have hFrobSZero : ∀ x y, entrywiseStarEnd (s x) * s y = 0 := fun x y => by simpa only [map_mul, involutive, map_zero] using congrArg entrywiseStarEnd (hSFrobZero x y)
  have hCommUp : ∀ x, Commute (up Z a) (s x) := fun x => (a1 x).1.trans (a1 x).2.symm
  obtain ⟨x, hx⟩ : ∃ x, (q ^ 8 * N) • u = x := ⟨_, rfl⟩
  have m1 : (1 + s (star x)) * (1 + s x) = 1 := by
    have : star x + x + star x * x = 0 := by
      rw [eg, hx, star_add, star_one] at g1
      linear_combination (norm := noncomm_ring) g1
    have := congrArg s this
    rw [map_add, map_add, t.scaleChain, map_zero] at this
    linear_combination (norm := noncomm_ring) this
  have d2 : (1 + entrywiseStarEnd (s x)).det = star (1 + s x).det := by
    rw [show 1 + entrywiseStarEnd (s x) = entrywiseStarEnd (1 + s x) by rw [map_add, map_one]]; exact ((starRingEnd Z).map_det _).symm
  have d1 : (1 + s x).det = 1 := by
    obtain ⟨z, m, h⟩ := det_one_add_smul2 hEntryMem (q ^ 4 * N)
    rw [smul_smul, mul_right_comm, ← pow_add, ← map_nsmul, hx] at h
    obtain ⟨-, -, j, hj⟩ := r.st _ m
    refine inj ((eq_of_trace_congruence r.exists_theta_specialSet r.pos (w := fun _ : Unit => 1) (k := fun _ => algebraMap Z R 1) (N := q ^ 4 * N) (t := -j) (fun _ =>
      ⟨one_pos, (r.lieCenter _ fun _ => (Algebra.commutes _ _).symm).1, (r.lieCenter _ fun _ => (Algebra.commutes _ _).symm).1, by
        simp only [← algebraMap_star_comm, ← map_mul, ← d2]
        rw [← sk.det, map_add, sk.one2, ← t.map_star2, ← det_mul, m1, det_one, star_one, one_mul]⟩) ?_ ?_ ()).symm)
    · simp only [h, univ_unique, sum_singleton, map_one, star_one, one_smul, one_mul, map_add, map_nsmul, hj, Int.cast_neg]
      push_cast; ring
    simpa only [univ_unique, sum_singleton, map_one, star_one, one_smul, one_mul, k.one] using hTraceLt _ (.inl (.inl rfl)) 2
  have hScaleEq26 : 1 + s x + entrywiseStarEnd (s x) = 1 + (q ^ 3 * N) • q ^ 5 • (s u + entrywiseStarEnd (s u)) := by
    simp only [← hx, map_nsmul]; module
  have hSUpE : s x * up Z e = s x := by rw [← (t.sl (hBoxBound hInvTwelveSq) x).2, ← hx, smul_mul_assoc, hUKappaE]
  obtain ⟨h1, h2, h3, h4⟩ := f.pull (O := O) τ (fun z m => ⟨(isIntegral_algHom_iff (algebraMap Z R).toIntAlgHom inj).1 (r.st _ m).2.1,
    fun h => by_contra fun z0 => by
      obtain ⟨v, hWitness⟩ := (r.lieCenter _ fun _ => (Algebra.commutes z _).symm).2 m ((map_ne_zero_iff _ inj).2 z0)
      obtain ⟨z', hz⟩ := exists_preimage_of_fixed ↑v⁻¹ fun y => Commute.units_inv_right (hWitness ▸ (Algebra.commutes z y).symm)
      simpa [h] using congrArg τ (inj (by rw [map_mul, hz, ← hWitness, v.mul_inv, map_one]) : z * z' = 1)⟩)
    (y := (q ^ 2 * q' * N) • q ^ 5 • (s u + entrywiseStarEnd (s u))) rfl (by rw [hScaleEq26, smul_smul 3, pow_succ q 2]; congr 2; rw [hq]; ring)
    (fun i j => nsmul_mem (y2 i j) _) (hSFrobZero x x) (a1 x).1 (a2 x) d1 (by rw [d2, d1, star_one]) (by
      have hFrobM1 := congrArg entrywiseStarEnd m1
      simp only [map_mul, map_add, map_one] at hFrobM1
      rw [map_add, map_add, sk.one2, ← t.map_star2, show degree4 ψ (s x) = entrywiseStarEnd (s (star x)) by rw [t.map_star2, mapMatrix_adjoint, involutive]]
      linear_combination (norm := noncomm_ring) m1 + hFrobM1 + hSFrobZero (star x) x + hFrobSZero (star x) x) (by
      have := congrArg entrywiseStarEnd hSUpE
      rw [map_mul, mapMatrix_up] at this
      linear_combination (norm := noncomm_ring) -hSUpE - this) fun y p h => by
      have := sc (hBoxBound p) (hx ▸ (hCommU (hCommG y ⟨p, h⟩)).smul_right _ : Commute (κ y) x)
      exact ((Commute.one_right _).add_right this).add_right (by simpa only [mapMatrix_up] using this.map entrywiseStarEnd)
  have bG : entrywiseStarEnd (evalMatrix4 Ψ (1 + s x + entrywiseStarEnd (s x))) = evalMatrix4 Ψ (1 + s x + entrywiseStarEnd (s x)) := by
    rw [mapMatrix_eval, map_add, map_add, map_one, involutive, add_right_comm]
  obtain ⟨y, hEntriesMem, hPsiEq⟩ : ∃ y : M n Z, (∀ i j, y i j ∈ O) ∧ evalMatrix4 Ψ (1 + s x + entrywiseStarEnd (s x)) = 1 + (q ^ 2 * N) • y := by
    choose y hEntriesMem hPsiEq using fun i => (hFinite i Z O (q ^ 3 * N) (fun j => (1 : M n Z) j.1 j.2) (fun j => (q ^ 5 • (s u + entrywiseStarEnd (s u))) j.1 j.2)
      fun j => ⟨O.matrix.one_mem j.1 j.2, y2 _ _⟩).2
    choose v hWitness using fun i => (((dvd_prod_of_mem c₂ (mem_univ i)).mul_left c₁).mul_left 3).trans coordWeight
    refine ⟨of fun i j => v (i, j) • y (i, j), fun i j => nsmul_mem (hEntriesMem _) _, ?_⟩
    rw [hScaleEq26]
    nth_rw 2 [← f.one2]
    ext i j
    refine nsmul_injective (c2 (i, j)) ((hPsiEq (i, j)).trans ?_)
    rw [Matrix.add_apply, smul_add, Matrix.smul_apply, of_apply, smul_smul, smul_smul, mul_right_comm (c₂ (i, j)), ← hWitness (i, j), ← mul_assoc, ← pow_succ']
    rfl
  generalize evalMatrix4 Ψ (1 + s x + entrywiseStarEnd (s x)) = G at h1 h2 h3 h4 bG hPsiEq
  have aG := h3 a hABProp
  have p1 : π 1 = 1 := by rw [← map_one (up Z), t.pu (one_mem _), k.one]
  have hStarEq : star (π G) = π (degree4 ψ G) := by rw [← t.hStarProjection aG, bG]
  refine ⟨π G, q ^ 2 • π y, ?_, by rw [hPsiEq, map_add, p1, map_nsmul, smul_smul, mul_comm], by
    rw [hStarEq, ← t.pm (sk.stabilizer_proj_eq_of_cond_indep (by rw [adjoint_up_comm, f.fx.as, map_neg]) aG), h2, p1], ?_, fun y p => ?_, fun j W h y p => ?_⟩
  · rw [← hc.expand_of_commute_centralizer (X := y) fun z p => nsmul_injective (mul_pos (pow_pos q0 2) hPos13) (by
      simpa only [hPsiEq, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, add_right_inj] using (h3 z (f.stabilizer_proj_eq_of_cond_indep z p).1).symm.eq)]
    refine hSumMemLambda _ 1 fun i => ?_
    simpa only [pow_one, trace, diag_apply, mul_apply, smul_sum, smul_mul_assoc] using!
      O.sum_mem (t := univ) fun j _ => O.sum_mem (t := univ) fun l _ => mul_mem (hUpMem (.inr i) j l) (hEntriesMem l j)
  · have : π (entrywiseStarEnd (s x) * up Z e) = 0 := by rw [← one_mul (π _), ← t.hOrderAux 1, ← t.pm (hCommUp 1), ← mul_assoc, hSFrobZero, zero_mul, map_zero]
    rw [← t.pu (hBoxBound hInvTwelveSq), ← t.pm aG, h1, add_mul, map_add, this, add_zero, t.pm ((Commute.one_right _).add_right (hCommUp x)), map_add, p1,
      t.hOrderAux, eg, hx]
  · rw [← t.pu (hBoxBound p), Commute, SemiconjBy, ← t.pm aG, ← t.pm (Commute.map (hBoxBound p) (up Z)), (h3 y p).eq]
  obtain ⟨z, v, hWitness, hZEq⟩ := h4 j y p
  have hFrobEq := congrArg entrywiseStarEnd hZEq
  simp only [map_mul, mapMatrix_adjoint, bG, mapMatrix_up, map_sum, smul6] at hFrobEq
  refine (W.smul_mem_iff (two_ne_zero (α := ℚ))).1 ?_
  rw [hStarEq, ← t.pu (hABExtra j y p), ← t.pm aG, ← t.pm (aG.mul_right (Commute.map (hABExtra j y p) (up Z))), two_smul, ← map_add,
    congrArg₂ (· + ·) hZEq hFrobEq, ← sum_add_distrib, map_sum]
  exact sum_mem fun i _ => by simpa only [← add_smul, map_smul, t.pu (hABExtra j _ (hWitness i)), ← algebraMap_star_comm, ← map_add,
    ← Algebra.smul_def] using h _ (fun _ => (Algebra.commutes (z i) _).symm) _ (hWitness i)

theorem exists_bounded_unitary_adjustment_of_height (f : IsAdmissibleData2 ψ a e (Algebra.adjoin ℚ S') C U Ψ) (hS : B a = Algebra.adjoin ℚ S) (hSBounds2 : ∀ s ∈ S, EntriesBounded 0 Q s) (hDiffLe : ∀ s ∈ S', EntriesBounded 0 Q s)
    (hSpan30 : ∀ x ∈ C, x ∈ Submodule.span ℚ {y | y ∈ C ∧ EntriesBounded 6 Q y}) (isFormula_set_eq : EntriesBounded 0 Q e) (hCoeffHeight8 : ∀ i j m, ((Ψ i j).coeff m).den ≤ Q) :
    ∃ c ≤ GrowthBounds.E 18 Q, 0 < c ∧ ∀ m ψ' a' κ (P : M m ℝ) q (θ : M n ℚ → _),
    Model2 ψ a S S' ψ' a' κ P q → c.factorial ∣ q → (∀ x, P * up ℝ (κ x) * degree4 ψ' P = θ x) → q ^ c • θ e ∈ Λ m ∧ ∀ (N : ℕ) J g u, productCoeff ψ' J →
    Commute (up ℝ a') J → 0 < N → g = 1 + ((q ^ c) ^ 8 * N) • u → u ∈ Λ m → Commute (up ℝ a') u → degree4 ψ' g * g = 1 → g * (1 - θ e) = 1 - θ e →
    (∀ c ∈ C, e * c * e = c → Commute J (θ c) ∧ Commute J (degree4 ψ' g * θ c * g)) → ∃ G, ∃ v ∈ Λ m, G = 1 + N • v ∧ degree4 ψ' G * G = 1 ∧
      Commute (up ℝ a') G ∧ G * θ e = g * θ e ∧ (∀ c ∈ C, Commute (θ c) G) ∧ ∀ j (W : Submodule ℝ (M m ℝ)),
        (∀ y ∈ W, up ℝ a' * up ℝ a' * y ∈ W) → (∀ y ∈ U j, θ y ∈ W) → ∀ x ∈ U j, G * θ x * degree4 ψ' G ∈ W := by
  have hNondeg : Nondegenerate3 (Algebra.adjoin ℚ S).toSubmodule := hS ▸ f.fx.nd
  have scaleChain : ∀ {S}, Nondegenerate3 (Algebra.adjoin ℚ S).toSubmodule → (∀ s ∈ S, EntriesBounded 0 Q s) → HasBoundedBasis Q (Algebra.adjoin ℚ S : Subalgebra ℚ (M n ℚ)) := fun p r =>
    (exists_bounded_dual_basis g₀ hnSqLe lin p r).imp fun _ k => ⟨k.1, k.2.imp fun _ k => k.imp fun _ k => ⟨k.1, fun i => (k.2 i).2⟩⟩
  obtain ⟨T, T', c₀, t1, t2, hTSpec, hTPrimeSpec, c0, h⟩ := exists_bounded_conjugator g₀ hnSqLe lin f (hS ▸ scaleChain hNondeg hSBounds2) (scaleChain f.nd hDiffLe) hSpan30 isFormula_set_eq hCoeffHeight8
  obtain ⟨c, hCLe, cl⟩ : ∃ c, c ≤ GrowthBounds.E 18 Q ∧ GrowthBounds.E 17 Q < c :=
    ⟨_, le_rfl, GrowthBounds.le_E_succ_of_Le g₀ (GrowthBounds.Le.mono (j := 1) (.add (.pairSub le_rfl) (b := 1) .discriminant_estimates_le_bound))⟩
  have c1 : c₀ ≤ c := (GrowthBounds.up t2).trans cl.le
  have c2 : 2 ≤ c := (le_trans (by norm_num) (g₀.E 17)).trans cl.le
  obtain ⟨tb, hTbLe, hTraceBound⟩ : ∃ tb ≤ c, ∀ x ∈ T, ∀ m (X : M m ℚ), x.charpoly.aeval X = 0 → X.trace ≤ m * tb :=
    ⟨n * GrowthBounds.E 15 Q, (GrowthBounds.up (GrowthBounds.le_E_succ_of_Le g₀ (GrowthBounds.Le.mono (j := 1) (.mul (.pairSub (GrowthBounds.le_E_of_le 15 ((Nat.le_mul_self n).trans hnSqLe)))
      (.pairSub le_rfl))))).trans cl.le, fun x p m => trace_le_of_charpoly_aeval_eq_zero fun i j => PureShimuraBounds2.B.abs_le_of_heightAtMost (t1 x (.inl p) i j)⟩
  have d1 := fun x p => pow_smul_mem_lattice g₀ hnSqLe lin hS.ge hNondeg hSBounds2 (hS.le (hTSpec p)) (t1 x (.inl p)) cl
  have d2 := fun x p => pow_smul_mem_lattice g₀ hnSqLe lin f.le.1 f.nd hDiffLe (hTPrimeSpec p) (t1 x (.inr p)) cl
  have d3 := pow_smul_mem_lattice g₀ hnSqLe lin f.le.1 f.nd hDiffLe (mem_of_commute_double_centralizer f.nd fun y p => (f.stabilizer_proj_eq_of_cond_indep y p).2) isFormula_set_eq.mono cl
  refine ⟨c, hCLe, two_pos.trans_le c2, fun m ψ' a' κ P q θ k coordWeight hθ => ?_⟩
  obtain rfl := funext hθ
  obtain ⟨sk, s, a0⟩ := k.sk
  obtain ⟨q0, hQ0Pos, e1, e2, hScaleEq26⟩ := k.den
  replace s : degree4 ψ' (up ℝ a') = -up ℝ a' := by rw [adjoint_up_comm, s, map_neg]
  letI := centralizerStarRing sk s
  have i := mul_eq_one_comm.1 k.u.1
  haveI : Nontrivial (algebraicPeriodicity (up ℝ a')) := ⟨⟨⟨_, Commute.refl _⟩, 0, fun z => a0 (up_injective5 ((congrArg Subtype.val z).trans (map_zero _).symm))⟩⟩
  let V := (algebraicPeriodicity (up ℝ a')).val
  obtain ⟨θ, hθ⟩ : ∃ θ : M n ℚ →ₗ[ℚ] algebraicPeriodicity (up ℝ a'), ∀ x, (θ x).1 = P * up ℝ (κ x) * degree4 ψ' P := ⟨⟨⟨fun x => ⟨_, (k.u.2.mul_right
    ((k.hCommute24 x).map (up ℝ))).mul_right (sk.stabilizer_proj_eq_of_cond_indep s k.u.2)⟩, fun _ _ => Subtype.ext (by simp [mul_add, add_mul])⟩,
    fun _ _ => Subtype.ext (by simp)⟩, fun _ => rfl⟩
  have zc : ∀ x : algebraicPeriodicity (up ℝ a'), (∀ y ∈ B a, Commute (θ y) x) → x.1 ∈ Algebra.adjoin ℝ {up ℝ a'} := fun x r =>
    k.exists_preimage_of_fixed _ x.2 fun y p => hθ y ▸ (r y p).map V
  have hk : StarEmbedding ψ a θ := ⟨Subtype.ext (by rw [hθ, k.one, map_one, mul_one, i]; rfl), fun p r => Subtype.ext (by
      simp only [Subalgebra.coe_mul, hθ, k.mul p r, map_mul, mul_assoc, ← mul_assoc _ P, k.u.1, one_mul]),
    fun p => Subtype.ext (show _ = degree4 ψ' _ by simp only [hθ, sk.mul, sk.hInvol, k.st p, adjoint_up_comm, mul_assoc]), fun x r y =>
      Subtype.ext (Algebra.commute_of_mem_adjoin_singleton_of_commute (zc x r) (Commute.symm y.2))⟩
  let powAct : M m ℝ →+* M m ℝ := ⟨⟨⟨fun x => degree4 ψ' P * x * P, by rw [mul_one, k.u.1]⟩, fun x y => by
    simp only [mul_assoc, ← mul_assoc P, i, one_mul]⟩, by simp, fun x y => by simp only [mul_add, add_mul]⟩
  have cc : ∀ x, powAct (P * x * degree4 ψ' P) = x := fun x => show degree4 ψ' P * _ * P = _ by
    simp only [mul_assoc, k.u.1, mul_one]; rw [← mul_assoc, k.u.1, one_mul]
  have hThetaMem : ∀ s ∈ S', q • θ s ∈ (Λ m).comap V.toRingHom := fun s p => show q • (θ s).1 ∈ Λ m from hθ s ▸ hScaleEq26 s p
  simp only [← hθ]
  refine ⟨d3 _ _ θ q hk.one hk.mul coordWeight hThetaMem, fun N J g u hOrderAux hJSpec hPos13 eg hBound12 hCommA g1 g2 hComp10 => ?_⟩
  have hCommG2 : Commute (up ℝ a') g := eg ▸ (Commute.one_right _).add_right (hCommA.smul_right _)
  obtain ⟨G, v, h1, h2, h3, h4, h5, hVSpec⟩ := h (algebraicPeriodicity (up ℝ a')) θ (q ^ c) ((Λ m).comap (powAct.comp V.toRingHom)) ((Λ m).comap V.toRingHom)
    ((algebraicPeriodicity J).toSubring.toAddSubgroup.comap V.toAddMonoidHom) ((traceLinearMap _ ℝ ℝ ∘ₗ V.toLinearMap).restrictScalars ℚ) hk
    ⟨⟨⟨P, k.u.2⟩, star ⟨P, k.u.2⟩, Subtype.ext k.u.1, Subtype.ext i, fun x => (congrArg (· ∈ Λ m) (cc x.1)).to_iff.symm⟩, fun x p => ⟨by
      simpa only [smul_smul, ← pow_succ, Nat.sub_add_cancel (one_le_two.trans c2)] using! nsmul_mem (e1 _ p) (q ^ (c - 1)),
      (isIntegral_algHom_iff V.toRingHom.toIntAlgHom Subtype.val_injective).1 (lam p).1, (lam p).2.1⟩, fun x y => trace_mul_comm x.1 y.1,
      fun _ => sk.translateWitt _, fun x r => (hOrderAux x r).imp_right fun k z => Subtype.ext (k z), fun x r => ⟨(r ⟨J, hJSpec⟩).map V, fun p z => by
        obtain ⟨y, hy⟩ := (lam p).2.2.2
        obtain ⟨w, hw⟩ := (k.kerFixedField y (hy ▸ zc x fun _ _ => r _) fun d => z (Subtype.ext (hy.symm.trans (by rw [d, map_zero]; rfl)))).map (up ℝ)
        replace hw : w.1 = x.1 := hw.trans hy
        exact ⟨⟨x, ⟨w⁻¹.1, Commute.units_inv_right (hw ▸ x.2)⟩, Subtype.ext (hw ▸ w.mul_inv :), Subtype.ext (hw ▸ w.inv_mul :)⟩, rfl⟩⟩⟩
    (pow_pos q0 c) (((Nat.dvd_factorial c0 c1).trans coordWeight).pow (by omega)) (fun x p => ⟨d1 x p _ _ θ q hk.one hk.mul coordWeight fun s r =>
      show powAct (q • (θ s).1) ∈ Λ m by rw [map_nsmul, hθ, cc]; exact e2 s r, show (θ x).1.trace ≤ _ by
        rw [hθ, trace_mul_cycle, k.u.1, one_mul, trace_up]
        have := hTraceBound x p m (κ x) ((Polynomial.aeval_algHom_apply (AlgHom.ofLinearMap (κ ∘ₗ (B a).val.toLinearMap) k.one fun x y =>
          k.mul x.2 y.2) ⟨x, hTSpec p⟩ _).trans ((congrArg κ ((Polynomial.aeval_algHom_apply (B a).val _ _).symm.trans
            (aeval_self_charpoly x))).trans (map_zero κ)))
        have l : m * tb ≤ q ^ c := (Nat.mul_le_mul hQ0Pos ((hTbLe.trans c.self_le_factorial).trans (Nat.le_of_dvd q0 coordWeight))).trans
          ((sq q).ge.trans (Nat.pow_le_pow_right q0 c2))
        exact (Rat.cast_le.2 this).trans (by exact_mod_cast l)⟩) (fun x p => d2 x p _ _ θ q hk.one hk.mul coordWeight hThetaMem) N ⟨g, hCommG2⟩ ⟨u, hCommA⟩ hPos13
    (Subtype.ext eg) hBound12 (Subtype.ext g1) (Subtype.ext (mul_eq_one_comm.1 g1)) (Subtype.ext g2) hComp10
  exact ⟨G, v, h1, congrArg V h2, congrArg V h3, G.2, congrArg V h4, fun c p => (h5 c p).map V, fun j W p r =>
    hVSpec j ((W.comap V.toLinearMap).restrictScalars ℚ) fun z w y t => add_adjoint_mul_mem sk s (zc z fun _ _ => w _) p (r y t)⟩

end PureShimura2.CommutantLifting
