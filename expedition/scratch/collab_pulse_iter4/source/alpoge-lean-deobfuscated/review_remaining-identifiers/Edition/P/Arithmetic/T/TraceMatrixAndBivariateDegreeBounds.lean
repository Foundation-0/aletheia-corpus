/- Reading edition
Bounds coefficient degrees of bivariate polynomials through arithmetic, determinants,
characteristic polynomials, and scaling, then uses the polynomial trace matrix, adjugate,
and multiplication matrix of a basis to establish an explicit bivariate annihilator degree
bound.
-/

module
public import P.Arithmetic.P.PlaneModelReductionChain

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves
open Polynomial IntermediateField Module
open ArithmeticResults.Curves2 (IntegralBasisData IsRegularDifferentialCoeff)

namespace BivariateAnnihilatorDegreeBound

def CoeffDegLe {R : Type*} [CommRing R] (p : R[X][X]) (b : ℕ) : Prop := ∀ i, (p.coeff i).natDegree ≤ b

variable {R : Type*} [CommRing R]

theorem CoeffDegLe.mono {p : R[X][X]} {a b : ℕ} (h : CoeffDegLe p a) (hab : a ≤ b) : CoeffDegLe p b :=
  fun i => (h i).trans hab

theorem coeff_deg_le_C (c : R[X]) : CoeffDegLe (C c) c.natDegree := by
  intro i
  rw [coeff_C]
  split_ifs <;> simp

theorem coeff_deg_le_X : CoeffDegLe (X : R[X][X]) 0 := by
  intro i
  rw [coeff_X]
  split_ifs <;> simp

theorem coeff_deg_le_zero (b : ℕ) : CoeffDegLe (0 : R[X][X]) b := fun i => by simp

theorem coeff_deg_le_intCast (z : ℤ) : CoeffDegLe (z : R[X][X]) 0 := by
  intro i
  rw [← C_eq_intCast, coeff_C]
  split_ifs <;> simp

theorem CoeffDegLe.add {p q : R[X][X]} {b : ℕ} (hp : CoeffDegLe p b) (hq : CoeffDegLe q b) :
    CoeffDegLe (p + q) b := fun i => by
  rw [coeff_add]
  exact natDegree_add_le_of_degree_le (hp i) (hq i)

theorem CoeffDegLe.sub2 {p q : R[X][X]} {b : ℕ} (hp : CoeffDegLe p b) (hq : CoeffDegLe q b) :
    CoeffDegLe (p - q) b := fun i => by
  rw [coeff_sub]
  exact (natDegree_sub_le _ _).trans (max_le (hp i) (hq i))

theorem coeff_deg_le_sum {ι : Type*} (s : Finset ι) (f : ι → R[X][X]) {b : ℕ} (h : ∀ i ∈ s, CoeffDegLe (f i) b) :
    CoeffDegLe (∑ i ∈ s, f i) b := fun e => by
  rw [finsetSum_coeff]
  exact natDegree_sum_le_of_forall_le _ _ fun i hi => h i hi e

theorem CoeffDegLe.mul {p q : R[X][X]} {a b : ℕ} (hp : CoeffDegLe p a) (hq : CoeffDegLe q b) :
    CoeffDegLe (p * q) (a + b) := fun e => by
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun x _ => natDegree_mul_le.trans (add_le_add (hp _) (hq _))

theorem coeff_deg_le_prod {ι : Type*} (s : Finset ι) (f : ι → R[X][X]) (b : ι → ℕ)
    (h : ∀ i ∈ s, CoeffDegLe (f i) (b i)) : CoeffDegLe (∏ i ∈ s, f i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (coeff_deg_le_C (1 : R[X])).mono (by simp)
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem CoeffDegLe.pow {p : R[X][X]} {a : ℕ} (hp : CoeffDegLe p a) (e : ℕ) : CoeffDegLe (p ^ e) (e * a) := by
  simpa using coeff_deg_le_prod (Finset.range e) (fun _ => p) (fun _ => a) fun _ _ => hp

theorem coeff_deg_le_det {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n R[X][X]) {b : ℕ}
    (h : ∀ i j, CoeffDegLe (A i j) b) : CoeffDegLe A.det (Fintype.card n * b) := by
  rw [Matrix.det_apply']
  refine coeff_deg_le_sum _ _ fun σ _ => ?_
  have hProdBound := coeff_deg_le_prod Finset.univ (fun i => A (σ i) i) (fun _ => b) fun i _ => h _ _
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hProdBound
  simpa using (coeff_deg_le_intCast _).mul hProdBound

theorem nat_degree_det_le_card_mul3 {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n R[X]) {b : ℕ}
    (h : ∀ i j, (A i j).natDegree ≤ b) : A.det.natDegree ≤ Fintype.card n * b := by
  have hd := coeff_deg_le_det (A.map C) fun i j => (coeff_deg_le_C (A i j)).mono (h i j)
  have he : (A.map C).det = C A.det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
  simpa [he] using hd 0

theorem coeff_deg_le_charpoly {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n R[X]) {b : ℕ}
    (h : ∀ i j, (M i j).natDegree ≤ b) : CoeffDegLe M.charpoly (Fintype.card n * b) := by
  refine coeff_deg_le_det _ fun i j => ?_
  rw [Matrix.charmatrix_apply, Matrix.diagonal_apply]
  refine CoeffDegLe.sub2 ?_ ((coeff_deg_le_C _).mono (h i j))
  split_ifs
  · exact coeff_deg_le_X.mono (Nat.zero_le _)
  · exact coeff_deg_le_zero _

theorem coeff_deg_le_comp_C_mul_X (p : R[X][X]) (c : R[X]) {b m : ℕ} (hp : CoeffDegLe p b) (hm : p.natDegree ≤ m) :
    CoeffDegLe (p.comp (C c * X)) (b + m * c.natDegree) := by
  rw [comp_eq_sum_left, Polynomial.sum_def]
  refine coeff_deg_le_sum _ _ fun e he => ?_
  have hq : CoeffDegLe (C c * X) c.natDegree := by simpa using (coeff_deg_le_C c).mul coeff_deg_le_X
  refine ((coeff_deg_le_C (p.coeff e)).mul (hq.pow e)).mono (add_le_add ?_ ?_)
  · exact (hp e)
  · exact Nat.mul_le_mul_right _ ((le_natDegree_of_mem_supp e he).trans hm)


section Reduced

variable {k K : Type} [Field k] [Field K] [Algebra k K] (𝓑 : IntegralBasisData k K)

theorem algebra_map_aeval_adjoin_gen2 (p : k[X]) :
    algebraMap k⟮𝓑.t⟯ K (aeval (AdjoinSimple.gen k 𝓑.t) p) = aeval 𝓑.t p := by
  rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

def traceMatrix2 : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) k[X] :=
  fun l l' => ((𝓑.m + 1 : ℕ) : k[X]) * 𝓑.table l l' 0

theorem trace_basis_mul_eq_aeval_traceMatrix (l l' : Fin (𝓑.m + 1)) :
    Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω l') = aeval (AdjoinSimple.gen k 𝓑.t) (traceMatrix2 𝓑 l l') := by
  rw [𝓑.mul_eq, map_sum, Finset.sum_eq_single 0]
  · rw [𝓑.atZero, mul_one, ← algebra_map_aeval_adjoin_gen2, Algebra.trace_algebraMap, finrank_eq_card_basis 𝓑.ω,
      Fintype.card_fin, traceMatrix2, map_mul, map_natCast, nsmul_eq_mul, mul_comm]
  · intro a _ ha
    rw [← algebra_map_aeval_adjoin_gen2, ← Algebra.smul_def, LinearMap.map_smul, 𝓑.traceZero a ha, smul_zero]
  · simp

def dualCoordsMatrix : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) k⟮𝓑.t⟯ := fun l l' => 𝓑.ω.repr (𝓑.dual l') l

theorem traceMatrix_mul_dualCoordsMatrix : (traceMatrix2 𝓑).map (aeval (AdjoinSimple.gen k 𝓑.t)) * dualCoordsMatrix 𝓑 = 1 := by
  refine Matrix.ext fun a l' => ?_
  have hsum : 𝓑.ω a * 𝓑.dual l' = ∑ l, dualCoordsMatrix 𝓑 l l' • (𝓑.ω a * 𝓑.ω l) := by
    conv_lhs => rw [← 𝓑.ω.sum_repr (𝓑.dual l')]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => mul_smul_comm _ _ _
  rw [Matrix.mul_apply, Matrix.one_apply, ← 𝓑.deltaBound a l', hsum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [LinearMap.map_smul, smul_eq_mul, trace_basis_mul_eq_aeval_traceMatrix, Matrix.map_apply, mul_comm]

def traceDet : k[X] := (traceMatrix2 𝓑).det

theorem adjugate_traceMatrix_eq_smul_dual :
    (traceMatrix2 𝓑).adjugate.map (aeval (AdjoinSimple.gen k 𝓑.t)) =
      aeval (AdjoinSimple.gen k 𝓑.t) (traceDet 𝓑) • dualCoordsMatrix 𝓑 := by
  set ψ := (aeval (AdjoinSimple.gen k 𝓑.t) : k[X] →ₐ[k] k⟮𝓑.t⟯).toRingHom
  have hadj : (traceMatrix2 𝓑).adjugate.map ψ = ((traceMatrix2 𝓑).map ψ).adjugate := by
    rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply]
  have hDetMap : ψ (traceDet 𝓑) = ((traceMatrix2 𝓑).map ψ).det := by
    rw [traceDet, RingHom.map_det, RingHom.mapMatrix_apply]
  change (traceMatrix2 𝓑).adjugate.map ψ = ψ (traceDet 𝓑) • dualCoordsMatrix 𝓑
  rw [hadj, hDetMap]
  calc ((traceMatrix2 𝓑).map ψ).adjugate = ((traceMatrix2 𝓑).map ψ).adjugate * ((traceMatrix2 𝓑).map ψ * dualCoordsMatrix 𝓑) := by
        rw [show (traceMatrix2 𝓑).map ψ * dualCoordsMatrix 𝓑 = 1 from traceMatrix_mul_dualCoordsMatrix 𝓑, Matrix.mul_one]
    _ = ((traceMatrix2 𝓑).map ψ).det • dualCoordsMatrix 𝓑 := by
        rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]

theorem traceDet_ne_zero : traceDet 𝓑 ≠ 0 := by
  intro h
  have h1 := congrArg Matrix.det (traceMatrix_mul_dualCoordsMatrix 𝓑)
  rw [Matrix.det_mul, Matrix.det_one, ← AlgHom.coe_toRingHom, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    show (traceMatrix2 𝓑).det = traceDet 𝓑 from rfl, h, map_zero, zero_mul] at h1
  exact zero_ne_one h1

theorem traceDet_mul_dual_eq_sum (l' : Fin (𝓑.m + 1)) :
    aeval 𝓑.t (traceDet 𝓑) * 𝓑.dual l' = ∑ l, aeval 𝓑.t ((traceMatrix2 𝓑).adjugate l l') * 𝓑.ω l := by
  conv_lhs => rw [← 𝓑.ω.sum_repr (𝓑.dual l')]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h := congrFun (congrFun (adjugate_traceMatrix_eq_smul_dual 𝓑) l) l'
  rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at h
  rw [← algebra_map_aeval_adjoin_gen2, ← algebra_map_aeval_adjoin_gen2, h, Algebra.smul_def, ← mul_assoc, ← map_mul]
  rfl

end Reduced

section Element

variable {k K : Type} [Field k] [Field K] [Algebra k K] (𝓑 : IntegralBasisData k K)

def traceAdjugateCombination (c : 𝓑.Index2 → k) (l : Fin (𝓑.m + 1)) : k[X] :=
  ∑ a : 𝓑.Index2, C (c a) * X ^ (a.2 : ℕ) * (traceMatrix2 𝓑).adjugate l a.1

theorem traceDet_mul_linComb_eq_sum (c : 𝓑.Index2 → k) :
    aeval 𝓑.t (traceDet 𝓑) * ∑ a, c a • 𝓑.s a = ∑ l, aeval 𝓑.t (traceAdjugateCombination 𝓑 c l) * 𝓑.ω l := by
  simp only [traceAdjugateCombination, map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := traceDet_mul_dual_eq_sum 𝓑 a.1
  calc aeval 𝓑.t (traceDet 𝓑) * (c a • 𝓑.s a)
      = (algebraMap k K (c a) * 𝓑.t ^ (a.2 : ℕ)) * (aeval 𝓑.t (traceDet 𝓑) * 𝓑.dual a.1) := by
        rw [ArithmeticResults.Curves2.IntegralBasisData.s, Algebra.smul_def]; ring
    _ = _ := by
        rw [h, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [map_mul, aeval_C, map_pow, aeval_X]
        ring

def mulMatrix (q : Fin (𝓑.m + 1) → k[X]) : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) k[X] :=
  fun a b => ∑ l, q l * 𝓑.table l a b

theorem linComb_mul_basis_eq_sum_mulMatrix (q : Fin (𝓑.m + 1) → k[X]) (a : Fin (𝓑.m + 1)) :
    (∑ l, aeval 𝓑.t (q l) * 𝓑.ω l) * 𝓑.ω a = ∑ b, aeval 𝓑.t (mulMatrix 𝓑 q a b) * 𝓑.ω b := by
  simp only [mulMatrix, map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_assoc, 𝓑.mul_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

end Element

theorem eval2_charpoly_eq_zero_of_eigenvector {A F : Type*} [CommRing A] [Field F] {n : Type*} [Fintype n] [DecidableEq n]
    (f : A →+* F) (M : Matrix n n A) (z : F) (w : n → F) (hw : w ≠ 0)
    (h : ∀ a, z * w a = ∑ b, f (M a b) * w b) : M.charpoly.eval₂ f z = 0 := by
  rw [← eval_map, ← Matrix.charpoly_map, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨w, hw, funext fun a => ?_⟩
  rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.scalar_apply, Matrix.mulVec_diagonal, Pi.zero_apply, sub_eq_zero, h a]
  simp [Matrix.mulVec, dotProduct]

section Degrees

variable {k K : Type} [Field k] [Field K] [Algebra k K] (𝓑 : IntegralBasisData k K) {D : ℕ}

theorem natDegree_table_le (hd : ∀ l, 𝓑.d l ≤ D) (l a b : Fin (𝓑.m + 1)) :
    (𝓑.table l a b).natDegree ≤ 2 * D := by
  by_cases h : 𝓑.table l a b = 0
  · simp [h]
  · have := 𝓑.tableIntegral l a b h
    have := hd l
    have := hd a
    omega

theorem natDegree_traceMatrix_le (hd : ∀ l, 𝓑.d l ≤ D) (l l' : Fin (𝓑.m + 1)) :
    (traceMatrix2 𝓑 l l').natDegree ≤ 2 * D := by
  refine natDegree_mul_le.trans ?_
  rw [natDegree_natCast, zero_add]
  exact natDegree_table_le 𝓑 hd l l' 0

theorem natDegree_adjugate_traceMatrix_le (hd : ∀ l, 𝓑.d l ≤ D) (l l' : Fin (𝓑.m + 1)) :
    ((traceMatrix2 𝓑).adjugate l l').natDegree ≤ (𝓑.m + 1) * (2 * D) := by
  rw [Matrix.adjugate_apply]
  refine (nat_degree_det_le_card_mul3 _ fun i j => ?_).trans (by rw [Fintype.card_fin])
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs <;> simp
  · exact natDegree_traceMatrix_le 𝓑 hd i j

theorem natDegree_traceDet_le (hd : ∀ l, 𝓑.d l ≤ D) : (traceDet 𝓑).natDegree ≤ (𝓑.m + 1) * (2 * D) :=
  (nat_degree_det_le_card_mul3 _ fun i j => natDegree_traceMatrix_le 𝓑 hd i j).trans (by rw [Fintype.card_fin])

theorem nat_degree_trace_adjugate_combination_le (hd : ∀ l, 𝓑.d l ≤ D) {J : ℕ} (hj : ∀ a : 𝓑.Index2, (a.2 : ℕ) ≤ J)
    (c : 𝓑.Index2 → k) (l : Fin (𝓑.m + 1)) : (traceAdjugateCombination 𝓑 c l).natDegree ≤ J + (𝓑.m + 1) * (2 * D) := by
  refine natDegree_sum_le_of_forall_le _ _ fun a _ => natDegree_mul_le.trans (add_le_add ?_ ?_)
  · exact (natDegree_C_mul_X_pow_le _ _).trans (hj a)
  · exact natDegree_adjugate_traceMatrix_le 𝓑 hd l a.1

theorem natDegree_mulMatrix_le (hd : ∀ l, 𝓑.d l ≤ D) {Q : ℕ} (q : Fin (𝓑.m + 1) → k[X])
    (hq : ∀ l, (q l).natDegree ≤ Q) (a b : Fin (𝓑.m + 1)) : (mulMatrix 𝓑 q a b).natDegree ≤ Q + 2 * D :=
  natDegree_sum_le_of_forall_le _ _ fun l _ =>
    natDegree_mul_le.trans (add_le_add (hq l) (natDegree_table_le 𝓑 hd l a b))

theorem hSuccDegreeLePow (l : Fin (𝓑.m + 1)) : 𝓑.d l ≤ Fintype.card 𝓑.Index2 + 1 := by
  have h : 𝓑.d l - 1 ≤ Fintype.card 𝓑.Index2 := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Finset.single_le_sum (f := fun l => 𝓑.d l - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
  omega

end Degrees

end BivariateAnnihilatorDegreeBound

theorem bivariate_annihilator_bound_spec : BivariateAnnihilatorDegreeBound := by
  intro hS hF g m
  refine ⟨m + m * (g + m * (2 * (g + 1)) + 2 * (g + 1)) + m * (m * (2 * (g + 1))), ?_⟩
  intro k K _ _ _ _ hK hg t y ht hm hy hadj
  classical
  obtain ⟨𝓑, rfl, hSpec⟩ := hS k K hK t ht
  obtain ⟨-, hGen, -, hgen, -⟩ := hF k K 𝓑
  have hcard : Fintype.card 𝓑.Index2 = g := by rw [← hg, hgen hSpec]
  have hmm : 𝓑.m + 1 = m := by rw [← hm, finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  subst hmm
  have hd : ∀ l, 𝓑.d l ≤ g + 1 := fun l => hcard ▸ BivariateAnnihilatorDegreeBound.hSuccDegreeLePow 𝓑 l
  have hj : ∀ a : 𝓑.Index2, (a.2 : ℕ) ≤ g := fun a => by
    have := a.2.isLt
    have := hd a.1
    omega
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (hGen y hy)
  set Δ := BivariateAnnihilatorDegreeBound.traceDet 𝓑 with hDeltaDef2
  set M := BivariateAnnihilatorDegreeBound.mulMatrix 𝓑 (BivariateAnnihilatorDegreeBound.traceAdjugateCombination 𝓑 c) with hMDef
  set G₀ := M.charpoly.comp (C Δ * X) with hDef11
  have hΔ : Δ ≠ 0 := BivariateAnnihilatorDegreeBound.traceDet_ne_zero 𝓑
  have hz : ∀ a, (aeval 𝓑.t Δ * y) * 𝓑.ω a = ∑ b, aeval 𝓑.t (M a b) * 𝓑.ω b := fun a => by
    rw [← hc, BivariateAnnihilatorDegreeBound.traceDet_mul_linComb_eq_sum, BivariateAnnihilatorDegreeBound.linComb_mul_basis_eq_sum_mulMatrix]
  have hχ := BivariateAnnihilatorDegreeBound.eval2_charpoly_eq_zero_of_eigenvector (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom M _ (fun a => 𝓑.ω a)
    (fun h => by simpa [𝓑.atZero] using congrFun h 0) hz
  have hEvalZero : G₀.eval₂ (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom y = 0 := by
    rw [hDef11, eval₂_comp, eval₂_mul, eval₂_C, eval₂_X]
    exact hχ
  have hG0Deg : G₀.natDegree = 𝓑.m + 1 := by
    rw [hDef11, natDegree_comp, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, natDegree_C_mul_X Δ hΔ,
      mul_one]
  have hG0Ne : G₀ ≠ 0 := fun h => by
    rw [h, natDegree_zero] at hG0Deg
    omega
  have hcont : G₀.content ≠ 0 := fun h => hG0Ne (content_eq_zero_iff.1 h)
  have hsplit := eq_C_content_mul_primPart G₀
  refine ⟨G₀.primPart, ⟨ht, hadj, ?_, ?_, ?_⟩, ⟨?_, fun i => ?_⟩, isPrimitive_primPart _⟩
  · have h1 : G₀.eval₂ (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom y =
        aeval 𝓑.t G₀.content * G₀.primPart.eval₂ (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom y := by
      conv_lhs => rw [hsplit]
      rw [eval₂_mul, eval₂_C]
      rfl
    rw [hEvalZero] at h1
    have h2 : aeval 𝓑.t G₀.content ≠ 0 := fun h => hcont (transcendental_iff.1 ht _ h)
    exact (mul_eq_zero.1 h1.symm).resolve_left h2
  · rw [natDegree_primPart, hG0Deg]
    omega
  · rw [natDegree_primPart, hG0Deg, hm]
  · rw [natDegree_primPart, hG0Deg]
    omega
  · have hCoeffEq : G₀.coeff i = G₀.content * G₀.primPart.coeff i := by
      conv_lhs => rw [hsplit]
      rw [coeff_C_mul]
    by_cases h0 : G₀.coeff i = 0
    · have : G₀.primPart.coeff i = 0 := by
        rw [h0] at hCoeffEq
        exact (mul_eq_zero.1 hCoeffEq.symm).resolve_left hcont
      simp [this]
    refine (natDegree_le_of_dvd ⟨G₀.content, by rw [hCoeffEq, mul_comm]⟩ h0).trans ?_
    have hM : ∀ a b, (M a b).natDegree ≤ g + (𝓑.m + 1) * (2 * (g + 1)) + 2 * (g + 1) := fun a b =>
      BivariateAnnihilatorDegreeBound.natDegree_mulMatrix_le 𝓑 hd _
        (BivariateAnnihilatorDegreeBound.nat_degree_trace_adjugate_combination_le 𝓑 hd hj c) a b
    have hDegBound := BivariateAnnihilatorDegreeBound.coeff_deg_le_charpoly M hM
    rw [Fintype.card_fin] at hDegBound
    have hG := BivariateAnnihilatorDegreeBound.coeff_deg_le_comp_C_mul_X M.charpoly Δ hDegBound
      (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]) i
    have hDeltaDeg : Δ.natDegree ≤ (𝓑.m + 1) * (2 * (g + 1)) := BivariateAnnihilatorDegreeBound.natDegree_traceDet_le 𝓑 hd
    calc (G₀.coeff i).natDegree
        ≤ (𝓑.m + 1) * (g + (𝓑.m + 1) * (2 * (g + 1)) + 2 * (g + 1)) + (𝓑.m + 1) * Δ.natDegree := hG
      _ ≤ (𝓑.m + 1) * (g + (𝓑.m + 1) * (2 * (g + 1)) + 2 * (g + 1)) +
            (𝓑.m + 1) * ((𝓑.m + 1) * (2 * (g + 1))) := by gcongr
      _ ≤ _ := by
        rw [add_assoc (𝓑.m + 1)]
        exact Nat.le_add_left _ _

end ArithmeticCore.HankelDeterminantsAndCurves
