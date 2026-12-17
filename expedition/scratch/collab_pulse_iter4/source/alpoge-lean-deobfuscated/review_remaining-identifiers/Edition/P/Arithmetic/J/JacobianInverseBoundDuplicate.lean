/- Reading edition
A duplicate excerpt defining the degree-shifted coefficient filtration on Witt coordinate
polynomials and using its closure properties to reduce Jacobian inverse bounds.
-/

import P.Arithmetic.W.WittStageCoefficientBoundReductions

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial evalWittPolynomial squareThickening)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)
open Fintype (card)

namespace JacobianInverseBoundReduction

variable {p : ℕ}

private def degreeWeightedFiltration (m : ℕ) (κ K : Type) [Field K] {S η : Type} [CommRing S] [Algebra K S]
    (w : η → WittVector p S) (B α : ℝ) : Submodule K (CoordPolynomial S fun _ : κ => m + 1) where
  carrier := {f | ∀ I : WittMultiIndex fun _ : κ => m + 1,
    f.coeff I ∈ evalSpace p K (m + 1) w (α + B * (I.degree : ℝ))}
  add_mem' := fun ha hb I => by rw [AddMonoidAlgebra.coeff_add]; exact Submodule.add_mem _
                                  (ha I) (hb I)
  zero_mem' := fun I => by rw [AddMonoidAlgebra.coeff_zero]; exact Submodule.zero_mem _
  smul_mem' := fun a f hf I => by rw [MvPolynomial.coeff_smul]; exact Submodule.smul_mem _ a (hf I)

section Slope
variable {m : ℕ} {κ K S η : Type} [Field K] [CommRing S] [Algebra K S] {w : η → WittVector p S}

private theorem mem_degreeWeightedFiltration {B α : ℝ} {f : CoordPolynomial S fun _ : κ => m + 1} :
    f ∈ degreeWeightedFiltration m κ K w B α ↔
      ∀ I : WittMultiIndex fun _ : κ => m + 1, f.coeff I ∈ evalSpace p K (m + 1) w (α + B * (I.degree : ℝ)) :=
  Iff.rfl

private theorem degreeWeightedFiltration_mono (hmono : Monotone (evalSpace p K (m + 1) w)) {B α α' : ℝ}
    (h : α ≤ α') {f : CoordPolynomial S fun _ : κ => m + 1} (hf : f ∈ degreeWeightedFiltration m κ K w B α) :
    f ∈ degreeWeightedFiltration m κ K w B α' := by
  rw [mem_degreeWeightedFiltration] at hf ⊢
  exact fun I => hmono (by linarith) (hf I)

private theorem mul_mem_degreeWeightedFiltration
    (hmul : ∀ a b y z, y ∈ evalSpace p K (m + 1) w a → z ∈ evalSpace p K (m + 1) w b →
      y * z ∈ evalSpace p K (m + 1) w (a + b))
    {B α β : ℝ} {f f' : CoordPolynomial S fun _ : κ => m + 1} (hf : f ∈ degreeWeightedFiltration m κ K w B α)
    (hf' : f' ∈ degreeWeightedFiltration m κ K w B β) : f * f' ∈ degreeWeightedFiltration m κ K w B (α + β) := by
  classical
  rw [mem_degreeWeightedFiltration] at hf hf' ⊢
  intro I
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  have h := hmul _ _ _ _ (hf q.1) (hf' q.2)
  have he : α + B * (q.1.degree : ℝ) + (β + B * (q.2.degree : ℝ)) =
      α + β + B * (I.degree : ℝ) := by
    rw [← hq, map_add]; push_cast; ring
  rwa [he] at h

private theorem C_mem_degreeWeightedFiltration {B α : ℝ} {s : S} (hs : s ∈ evalSpace p K (m + 1) w α) :
    (C s : CoordPolynomial S fun _ : κ => m + 1) ∈ degreeWeightedFiltration m κ K w B α := by
  classical
  rw [mem_degreeWeightedFiltration]
  intro I
  rw [coeff_C]
  split_ifs with h
  · subst h; simpa using hs
  · exact Submodule.zero_mem _

private theorem one_mem_degreeWeightedFiltration (hBase4 : (1 : S) ∈ evalSpace p K (m + 1) w 0) (B : ℝ) :
    (1 : CoordPolynomial S fun _ : κ => m + 1) ∈ degreeWeightedFiltration m κ K w B 0 := by
  rw [← C_1]; exact C_mem_degreeWeightedFiltration hBase4

private theorem X_mem_degreeWeightedFiltration_neg (hBase4 : (1 : S) ∈ evalSpace p K (m + 1) w 0) (B : ℝ)
    (v : CoordIndex fun _ : κ => m + 1) : (X v : CoordPolynomial S fun _ : κ => m + 1) ∈ degreeWeightedFiltration m κ K w B (-B) := by
  classical
  rw [mem_degreeWeightedFiltration]
  intro I
  rw [coeff_X]
  split_ifs with h
  · subst h; simpa using hBase4
  · exact Submodule.zero_mem _

private theorem pow_mem_degreeWeightedFiltration (hBase4 : (1 : S) ∈ evalSpace p K (m + 1) w 0)
    (hmul : ∀ a b y z, y ∈ evalSpace p K (m + 1) w a → z ∈ evalSpace p K (m + 1) w b →
      y * z ∈ evalSpace p K (m + 1) w (a + b))
    {B α : ℝ} {f : CoordPolynomial S fun _ : κ => m + 1} (hf : f ∈ degreeWeightedFiltration m κ K w B α) (n : ℕ) :
    f ^ n ∈ degreeWeightedFiltration m κ K w B (n * α) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; exact one_mem_degreeWeightedFiltration hBase4 B
  | succ n ih =>
    rw [pow_succ]
    have e : ((n + 1 : ℕ) : ℝ) * α = n * α + α := by push_cast; ring
    rw [e]
    exact mul_mem_degreeWeightedFiltration hmul ih hf

private theorem prod_mem_degreeWeightedFiltration (hBase4 : (1 : S) ∈ evalSpace p K (m + 1) w 0)
    (hmul : ∀ a b y z, y ∈ evalSpace p K (m + 1) w a → z ∈ evalSpace p K (m + 1) w b →
      y * z ∈ evalSpace p K (m + 1) w (a + b))
    {B : ℝ} {ι : Type} (s : Finset ι) (f : ι → CoordPolynomial S fun _ : κ => m + 1) (α : ι → ℝ)
    (h : ∀ i ∈ s, f i ∈ degreeWeightedFiltration m κ K w B (α i)) :
    ∏ i ∈ s, f i ∈ degreeWeightedFiltration m κ K w B (∑ i ∈ s, α i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact one_mem_degreeWeightedFiltration hBase4 B
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_degreeWeightedFiltration hmul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem eval2_mem_degreeWeightedFiltration (hmono : Monotone (evalSpace p K (m + 1) w))
    (hBase4 : (1 : S) ∈ evalSpace p K (m + 1) w 0)
    (hmul : ∀ a b y z, y ∈ evalSpace p K (m + 1) w a → z ∈ evalSpace p K (m + 1) w b →
      y * z ∈ evalSpace p K (m + 1) w (a + b))
    {A ι : Type} [CommRing A] (h : A →+* CoordPolynomial S fun _ : κ => m + 1) (v : ι → CoordPolynomial S fun _ : κ => m + 1)
    (P : MvPolynomial ι A) {B γ β δ : ℝ}
    (hP : ∀ a, h (P.coeff a) ∈ degreeWeightedFiltration m κ K w B (γ * (a.degree : ℝ)))
    (hWitness : ∀ i, v i ∈ degreeWeightedFiltration m κ K w B β) (hδ : ∀ a ∈ P.support, (γ + β) * (a.degree : ℝ) ≤ δ) :
    eval₂ h v P ∈ degreeWeightedFiltration m κ K w B δ := by
  classical
  rw [eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  have h1 := prod_mem_degreeWeightedFiltration hBase4 hmul a.support (fun i => v i ^ a i) (fun i => (a i : ℝ) * β)
    fun i _ => pow_mem_degreeWeightedFiltration hBase4 hmul (hWitness i) (a i)
  have h2 := mul_mem_degreeWeightedFiltration hmul (hP a) h1
  refine degreeWeightedFiltration_mono hmono ?_ h2
  have e : γ * (a.degree : ℝ) + ∑ i ∈ a.support, (a i : ℝ) * β = (γ + β) * (a.degree : ℝ) := by
    rw [← Finset.sum_mul, Finsupp.degree_apply, Nat.cast_sum]; ring
  rw [e]; exact hδ a ha

private theorem mem_shifted_of_constantCoeff_zero (hmono : Monotone (evalSpace p K (m + 1) w)) {B α : ℝ}
    (hα : 0 ≤ α) {f : CoordPolynomial S fun _ : κ => m + 1} (hf : f ∈ degreeWeightedFiltration m κ K w B α)
    (h0 : constantCoeff f = 0) : f ∈ degreeWeightedFiltration m κ K w (B + α) 0 := by
  rw [mem_degreeWeightedFiltration] at hf ⊢
  intro I
  by_cases hI : I = 0
  · subst hI
    have hc : f.coeff 0 = 0 := by rw [← constantCoeff_eq]; exact h0
    rw [hc]; exact Submodule.zero_mem _
  · have h1 : (1 : ℝ) ≤ I.degree := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (mt (Finsupp.degree_eq_zero_iff I).1 hI)
    refine hmono ?_ (hf I)
    nlinarith
end Slope

private theorem total_degree_pderiv_le {ι R : Type} [CommRing R] (i : ι) (f : MvPolynomial ι R) :
    (pderiv i f).totalDegree ≤ f.totalDegree := by
  classical
  refine Finset.sup_le fun a ha => ?_
  rw [mem_support_iff, coeff_pderiv] at ha
  have h1 : a + Finsupp.single i 1 ∈ f.support := mem_support_iff.2 (left_ne_zero_of_mul ha)
  refine le_trans ?_ (le_totalDegree h1)
  show a.degree ≤ (a + Finsupp.single i 1).degree
  rw [map_add]; exact Nat.le_add_right _ _

private theorem totalDegree_jacobianDet_le {σ ν R : Type} [Fintype ν] [DecidableEq ν] [CommRing R]
    (ρ : ν → MvPolynomial (σ ⊕ ν) R) {k : ℕ} (hρ : ∀ i, (ρ i).totalDegree ≤ k) :
    (jacobianDet9 ρ).totalDegree ≤ card ν * k := by
  rw [jacobianDet9, Matrix.det_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun π _ => ?_)
  have hPowEq28 : (∏ i, (Matrix.of fun i j => pderiv (Sum.inr j) (ρ i)) (π i) i).totalDegree ≤
      card ν * k := by
    refine (totalDegree_finsetProd _ _).trans ?_
    rw [← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i _ => (total_degree_pderiv_le _ _).trans (hρ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h]
  · rwa [one_smul]
  · rwa [Units.neg_smul, one_smul, totalDegree_neg]

private theorem two_mul_degree_le_index [Fact p.Prime] {m Γ : ℕ} {κ : Type} (hΓ : 2 * m + 2 ≤ Γ)
    (I : WittMultiIndex fun _ : κ => m + 1) : 2 * I.degree ≤ index p m Γ I := by
  rw [index, Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have hWitness : v.1.2 < m + 1 := v.2
  have hp1 : 1 ≤ p ^ v.1.2 := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have h2 : 2 ≤ p ^ v.1.2 * (Γ - 2 * v.1.2) :=
    le_trans (by omega) (Nat.mul_le_mul hp1 (le_refl (Γ - 2 * v.1.2)))
  rw [smul_eq_mul, mul_comm 2]
  exact Nat.mul_le_mul_left _ h2

private theorem le_degree_of_mem_support_pow {m : ℕ} {κ S : Type} [CommRing S]
    {f : CoordPolynomial S fun _ : κ => m + 1} (hf : constantCoeff f = 0) (n : ℕ) :
    ∀ a ∈ (f ^ n).support, n ≤ a.degree := by
  classical
  induction n with
  | zero => intro a _; exact Nat.zero_le _
  | succ n ih =>
    intro a ha
    rw [pow_succ] at ha
    obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (support_mul _ _ ha)
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [mem_support_iff, ← constantCoeff_eq] at hc
      exact hc hf
    have h1 := ih b hb
    have h2 : 1 ≤ c.degree := Nat.one_le_iff_ne_zero.2 (mt (Finsupp.degree_eq_zero_iff c).1 hc0)
    rw [map_add]; omega

private theorem weighted_sum_le_mul_fifth_power (c k : ℕ) :
    k * c + ((c + k + 2) ^ 4 + (k * k + 1) * c) * k ≤ (c + k + 1) * (c + k + 2) ^ 5 := by
  have hKLe : k ≤ c + k + 2 := by omega
  have hcs : c ≤ c + k + 2 := by omega
  have hs1 : 1 ≤ c + k + 2 := by omega
  have h1 : k * c ≤ (c + k + 2) ^ 4 :=
    calc k * c ≤ (c + k + 2) * (c + k + 2) := Nat.mul_le_mul hKLe hcs
      _ = (c + k + 2) ^ 2 := by ring
      _ ≤ (c + k + 2) ^ 4 := Nat.pow_le_pow_right hs1 (by norm_num)
  have h2 : k * k * k ≤ (c + k + 2) ^ 4 :=
    calc k * k * k ≤ (c + k + 2) * (c + k + 2) * (c + k + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul hKLe hKLe) hKLe
      _ = (c + k + 2) ^ 3 := by ring
      _ ≤ (c + k + 2) ^ 4 := Nat.pow_le_pow_right hs1 (by norm_num)
  calc k * c + ((c + k + 2) ^ 4 + (k * k + 1) * c) * k
      = 2 * (k * c) + (c + k + 2) ^ 4 * k + k * k * k * c := by ring
    _ ≤ 2 * (c + k + 2) ^ 4 + (c + k + 2) ^ 4 * k + (c + k + 2) ^ 4 * c := by
        have h3 := Nat.mul_le_mul_right c h2
        omega
    _ = 1 * (c + k + 2) ^ 5 := by ring
    _ ≤ (c + k + 1) * (c + k + 2) ^ 5 := Nat.mul_le_mul_right _ (by omega)

private theorem aeval_coeff_zero_map_constant_coeff {p : ℕ} [Fact p.Prime] {K S α : Type} [Field K]
    [CommRing S] [Algebra K S] (x : α → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    aeval (fun l => (x l).coeff 0) (P.map (WittVector.constantCoeff (p := p) (R := K))) =
      (evalWittPolynomial p K x P).coeff 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [evalWittPolynomial, WittVector.map_coeff]
  | add P Q hP hQ => simp only [map_add, hP, hQ, WittVector.add_coeff_zero]
  | mul_X P i h => simp only [map_X, map_mul, aeval_X, h,
      WittVector.mul_coeff_zero, evalWittPolynomial, coe_eval₂Hom, eval₂_X]

private theorem constantCoeff_eval2_of_vanishing {A ι κ R : Type} [CommRing A] [CommRing R]
    (h : A →+* MvPolynomial κ R) (v : ι → MvPolynomial κ R) (hWitness : ∀ i, constantCoeff (v i) = 0)
    (P : MvPolynomial ι A) : constantCoeff (eval₂ h v P) = constantCoeff (h (constantCoeff P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [hWitness]

private theorem constantCoeff_algebraMap_eq {m : ℕ} {κ K S : Type} [Field K] [CommRing S] [Algebra K S]
    (r : K) : constantCoeff (algebraMap K (CoordPolynomial S fun _ : κ => m + 1) r) = algebraMap K S r := by
  rw [MvPolynomial.algebraMap_apply, MvPolynomial.constantCoeff_C]

private theorem one_add_mul_alternating_geom_sum {R : Type} [CommRing R] (u : R) (n : ℕ) :
    (1 + u) * ∑ i ∈ Finset.range n, (-u) ^ i = 1 - (-u) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

end JacobianInverseBoundReduction

open JacobianInverseBoundReduction in
theorem jacobian_inverse_bound_reduction : JacobianInverseBoundReduction := by
  intro hSup hSub p _ m Γ c k T E K S σ ν η _ _ _ _ _ _ _ _ ρ x g w hΓ hk hT hE hρ hx hu hg
  obtain ⟨hmono, hBase4, hmul, -⟩ := hSup p K (m + 1) η S w
  obtain ⟨-, a', ha', haProp⟩ := hu
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set e : ℝ := ((p : ℝ) ^ m)⁻¹ with he
  have he0 : 0 ≤ e := by positivity
  have hpe : (p : ℝ) ^ m * e = 1 := mul_inv_cancel₀ (pow_ne_zero _ hp0.ne')
  have hStep : ∀ (r : ℕ) (b : WittVector p S), WittWeightBound p K (m + 1) w r b →
      b.coeff 0 ∈ evalSpace p K (m + 1) w (r * e) := by
    intro r b hb
    refine hmono (le_of_eq ?_) (hb 0 (Nat.succ_pos m))
    rw [he, zero_add, pow_one, pow_succ]
    field_simp
  set z := perturbedWittFamily p m x g with hz
  set d : ℕ := (c + k + 2) ^ 4 with hd
  set constCoeff := (evalWittPolynomial p K z (jacobianDet9 ρ)).coeff 0 with hLogSumAddOneNonneg
  set y : σ ⊕ ν → CoordPolynomial S fun _ : σ ⊕ ν => m + 1 := fun l =>
    (eval₂Hom (WittVector.map C) (wittVariables p (fun _ : σ ⊕ ν => m + 1) S) (g l)).coeff 0 with hy
  have hZCoeff : ∀ l, (z l).coeff 0 = C ((x l).coeff 0) + y l := by
    intro l
    simp only [hz, hy, perturbedWittFamily, WittVector.add_coeff_zero, WittVector.map_coeff]
  have huni : ∀ i : σ ⊕ ν, (wittVariables p (fun _ : σ ⊕ ν => m + 1) S i).coeff 0 =
      X ⟨(i, 0), Nat.succ_pos m⟩ := by
    intro i
    simp only [wittVariables, WittVector.coeff_mk]
    rw [dif_pos (Nat.succ_pos m)]
  have hy0 : ∀ l, y l ∈ degreeWeightedFiltration m (σ ⊕ ν) K w (d * e) 0 := by
    intro l
    have h1 : y l = eval₂ (WittVector.constantCoeff.comp (WittVector.map C))
        (fun i => (wittVariables p (fun _ : σ ⊕ ν => m + 1) S i).coeff 0) (g l) := by
      simp only [hy, coe_eval₂Hom]
      rw [← WittVector.constantCoeff_apply, eval₂_comp_left]
      rfl
    rw [h1]
    refine eval2_mem_degreeWeightedFiltration hmono hBase4 hmul _ _ _ (γ := d * e) (β := -(d * e)) (fun a => ?_)
      (fun i => ?_) (fun a _ => by simp)
    · rw [RingHom.comp_apply, WittVector.constantCoeff_apply, WittVector.map_coeff]
      refine C_mem_degreeWeightedFiltration (hmono (le_of_eq ?_) (hStep _ _ ((hg l).2.1 a)))
      push_cast; ring
    · rw [huni]; exact X_mem_degreeWeightedFiltration_neg hBase4 _ _
  have hce : 0 ≤ (c : ℝ) * e := mul_nonneg (Nat.cast_nonneg _) he0
  have hYEq : ∀ l, y l = eval₂ (WittVector.constantCoeff.comp (WittVector.map C))
      (fun i => (wittVariables p (fun _ : σ ⊕ ν => m + 1) S i).coeff 0) (g l) := by
    intro l
    simp only [hy, coe_eval₂Hom]
    rw [← WittVector.constantCoeff_apply, eval₂_comp_left]
    rfl
  have hyc : ∀ l, constantCoeff (y l) = 0 := by
    intro l
    have hg0 : constantCoeff (g l) = 0 := by
      have h1 := (hg l).1
      rwa [← constantCoeff_eq] at h1
    have hConstZero : ∀ i : σ ⊕ ν,
        constantCoeff ((wittVariables p (fun _ : σ ⊕ ν => m + 1) S i).coeff 0) = 0 := by
      intro i
      rw [huni]
      exact MvPolynomial.constantCoeff_X (R := S) _
    rw [hYEq l, constantCoeff_eval2_of_vanishing _ _ hConstZero, hg0, map_zero, map_zero]
  set P0 : MvPolynomial (σ ⊕ ν) K :=
    (jacobianDet9 ρ).map (WittVector.constantCoeff (p := p) (R := K)) with hP0
  have hDataEq : constCoeff = aeval (fun l => (z l).coeff 0) P0 := (aeval_coeff_zero_map_constant_coeff z _).symm
  have hJx : (evalWittPolynomial p K x (jacobianDet9 ρ)).coeff 0 = aeval (fun l => (x l).coeff 0) P0 :=
    (aeval_coeff_zero_map_constant_coeff x _).symm
  have ha0 : aeval (fun l => (x l).coeff 0) P0 * a'.coeff 0 = 1 := by
    have h1 := congrArg (fun b : WittVector p S => b.coeff 0) ha'
    simpa only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero, hJx] using h1
  have hZc : constantCoeff constCoeff = aeval (fun l => (x l).coeff 0) P0 := by
    rw [hDataEq, aeval_def, eval₂_comp_left, aeval_def]
    congr 1
    · exact RingHom.ext fun r => by rw [RingHom.comp_apply]; exact constantCoeff_algebraMap_eq r
    · funext l
      simp only [Function.comp_apply, hZCoeff, map_add, MvPolynomial.constantCoeff_C, hyc, add_zero]
  set u : CoordPolynomial S fun _ : σ ⊕ ν => m + 1 := C (a'.coeff 0) * constCoeff - 1 with huDef
  have huc : constantCoeff u = 0 := by
    rw [huDef, map_sub, map_mul, MvPolynomial.constantCoeff_C, hZc, map_one]
    linear_combination ha0
  have hWitness : ∀ l, (z l).coeff 0 ∈ degreeWeightedFiltration m (σ ⊕ ν) K w (d * e) (c * e) := by
    intro l
    rw [hZCoeff]
    exact Submodule.add_mem _ (C_mem_degreeWeightedFiltration (hStep c (x l) (hx l)))
      (degreeWeightedFiltration_mono hmono hce (hy0 l))
  have hDataMem : constCoeff ∈ degreeWeightedFiltration m (σ ⊕ ν) K w (d * e) (((k * k : ℕ) : ℝ) * (c * e)) := by
    rw [hDataEq, aeval_def]
    refine eval2_mem_degreeWeightedFiltration hmono hBase4 hmul _ _ _ (γ := 0) (β := c * e) (fun a => ?_) hWitness
      (fun a ha => ?_)
    · rw [zero_mul, MvPolynomial.algebraMap_apply]
      refine C_mem_degreeWeightedFiltration ?_
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ hBase4
    · have h2 : a.degree ≤ (jacobianDet9 ρ).totalDegree := le_totalDegree (support_map_subset _ _ ha)
      have h3 := totalDegree_jacobianDet_le ρ hρ
      have h4 : card ν ≤ k := by
        have h5 := hk
        rw [Fintype.card_sum] at h5
        omega
      have h5 : a.degree ≤ k * k := h2.trans (h3.trans (Nat.mul_le_mul_right _ h4))
      have hDegLe : (a.degree : ℝ) ≤ ((k * k : ℕ) : ℝ) := by exact_mod_cast h5
      rw [zero_add, mul_comm]
      exact mul_le_mul_of_nonneg_right hDegLe hce
  have hα : 0 ≤ (c : ℝ) * e + ((k * k : ℕ) : ℝ) * (c * e) :=
    add_nonneg hce (mul_nonneg (Nat.cast_nonneg _) hce)
  have hus : u ∈ degreeWeightedFiltration m (σ ⊕ ν) K w (d * e) (c * e + ((k * k : ℕ) : ℝ) * (c * e)) :=
    Submodule.sub_mem _ (mul_mem_degreeWeightedFiltration hmul (C_mem_degreeWeightedFiltration (hStep c a' haProp)) hDataMem)
      (degreeWeightedFiltration_mono hmono hα (one_mem_degreeWeightedFiltration hBase4 _))
  have hMono := mem_shifted_of_constantCoeff_zero hmono hα hus huc
  set N := E * p ^ m with hN
  set W : CoordPolynomial S fun _ : σ ⊕ ν => m + 1 :=
    C (a'.coeff 0) * ∑ n ∈ Finset.range (T + 1), (-u) ^ n with hW
  have hWs : W ∈ degreeWeightedFiltration m (σ ⊕ ν) K w (d * e + (c * e + ((k * k : ℕ) : ℝ) * (c * e)))
      (c * e + 0) := by
    rw [hW]
    refine mul_mem_degreeWeightedFiltration hmul (C_mem_degreeWeightedFiltration (hStep c a' haProp))
      (Submodule.sum_mem _ fun n _ => ?_)
    have h1 := pow_mem_degreeWeightedFiltration hBase4 hmul (Submodule.neg_mem _ hMono) n
    rwa [mul_zero] at h1
  refine ⟨W ^ N, fun I hI => ?_, ?_⟩
  · refine hmono ?_ (pow_mem_degreeWeightedFiltration hBase4 hmul hWs N I)
    have hIDeg : I.degree ≤ k * p ^ m := by
      have h1 := (two_mul_degree_le_index (p := p) hΓ I).trans (hI.trans hT)
      rw [mul_assoc] at h1
      exact Nat.le_of_mul_le_mul_left h1 (by norm_num)
    have hIDegE : (I.degree : ℝ) * e ≤ k := by
      have h1 : (I.degree : ℝ) ≤ k * (p : ℝ) ^ m := by exact_mod_cast hIDeg
      calc (I.degree : ℝ) * e ≤ k * (p : ℝ) ^ m * e := mul_le_mul_of_nonneg_right h1 he0
        _ = k := by rw [mul_assoc, hpe, mul_one]
    have key : (N : ℝ) * (c * e + 0) +
        (d * e + (c * e + ((k * k : ℕ) : ℝ) * (c * e))) * (I.degree : ℝ) =
        E * c + (d + (k * k + 1) * c) * ((I.degree : ℝ) * e) := by
      rw [hN]; push_cast
      linear_combination ((E : ℝ) * c) * hpe
    have hA : (E : ℝ) * c ≤ k * c := mul_le_mul_of_nonneg_right (by exact_mod_cast hE)
      (Nat.cast_nonneg c)
    have hB : ((d : ℝ) + (k * k + 1) * c) * ((I.degree : ℝ) * e) ≤ (d + (k * k + 1) * c) * k :=
      mul_le_mul_of_nonneg_left hIDegE (by positivity)
    have hBound : k * c + (d + (k * k + 1) * c) * k ≤ (c + k + 1) * (c + k + 2) ^ 5 := by
      rw [hd]; exact weighted_sum_le_mul_fifth_power c k
    have hbd' : (k : ℝ) * c + ((d : ℝ) + (k * k + 1) * c) * k ≤
        (((c + k + 1) * (c + k + 2) ^ 5 : ℕ) : ℝ) := by exact_mod_cast hBound
    linarith [key, hA, hB, hbd']
  · have hUnitEq : C (a'.coeff 0) * constCoeff = 1 + u := by rw [huDef]; ring
    have hPowEq28 : W ^ N * constCoeff ^ N = (1 - (-u) ^ (T +  1)) ^ N := by
      rw [← mul_pow, hW, ← one_add_mul_alternating_geom_sum, ←                      hUnitEq]; ring
    rw [hPowEq28]
    have hq : (-u) ^ (T + 1) ∈ highIndexIdeal2 p m                 Γ T (σ ⊕ ν) S := by
      show ∀ a ∈ ((-u) ^ (T + 1)).support, T < index p m Γ a
      intro a ha
      have h1 := le_degree_of_mem_support_pow (by rw [map_neg, huc, neg_zero]) (T + 1) a ha
      have h2 := two_mul_degree_le_index (p := p) hΓ a
      omega
    obtain ⟨r, hr⟩ := sub_dvd_pow_sub_pow (1 - (-u) ^ (T + 1)) 1 N
    rw [one_pow] at hr
    rw [hr, show (1 - (-u) ^ (T + 1) - 1 : CoordPolynomial S fun _ : σ ⊕ ν => m + 1) = -(-u) ^ (T + 1) by ring]
    exact Ideal.mul_mem_right _ _ (neg_mem hq)

end ArithmeticCore.FixedDegree2
