import Mathlib
import AbelianVarieties.IsogenyEstimate.AuxiliaryPolynomial.Statements
import AbelianVarieties.IsogenyEstimate.Multiplicity.GenericPointStatements
import AbelianVarieties.IsogenyEstimate.AuxiliaryPolynomial.Height
import AbelianVarieties.IsogenyEstimate.Elimination.Shears
import AbelianVarieties.IsogenyEstimate.AuxiliaryPolynomial.Places
import AbelianVarieties.IsogenyEstimate.Elimination.Derivations
import AbelianVarieties.IsogenyEstimate.Elimination.GenericPoint
import AbelianVarieties.IsogenyEstimate.Elimination.AlgebraicRelation
import AbelianVarieties.IsogenyEstimate.AuxiliaryPolynomial.ShearTransformation
import AbelianVarieties.IsogenyEstimate.AuxiliaryPolynomial.TaylorBound
import AbelianVarieties.IsogenyEstimate.AuxiliaryPolynomial.Generic
import AbelianVarieties.IsogenyEstimate.AuxiliaryPolynomial.BoundedRelation
import AbelianVarieties.IsogenyEstimate.Multiplicity.VectorDenominator
import AbelianVarieties.IsogenyEstimate.Multiplicity.GenericDerivation
import AbelianVarieties.IsogenyEstimate.Multiplicity.VectorExistence

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.X.RelationValuationBound

open MvPolynomial NumberField IsDedekindDomain IsogenyEstimate.G IsogenyEstimate.E

noncomputable section

theorem val_aeval_le_one {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))
    {ι : Type} (x : ι → F) (hx : ∀ i, w.valuation F (x i) ≤ 1) (P : MvPolynomial ι ℤ) :
    w.valuation F (aeval x P) ≤ 1 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    have h := w.valuation_le_one (K := F) (a : 𝓞 F)
    exact_mod_cast h
  | add p r hp hr =>
    rw [map_add]
    exact (Valuation.map_add _ _ _).trans (max_le hp hr)
  | mul_X p i hp =>
    rw [map_mul, aeval_X, Valuation.map_mul]
    exact mul_le_one' hp (hx i)

theorem inv_shear (hE1b : E1b) (j : Fin 10) (c : Fin 10 → ℕ) (P : IntPolynomialTenVariables) :
    bind₁ (shearInv j c) (bind₁ (shear j c) P) = P :=
  (hE1b 10 j c (Finset.univ.sup c) (fun i => Finset.le_sup (Finset.mem_univ i)) P).2.2.2.2.2.1

theorem shear_inv (hE1b : E1b) (j : Fin 10) (c : Fin 10 → ℕ) (P : IntPolynomialTenVariables) :
    bind₁ (shear j c) (bind₁ (shearInv j c) P) = P :=
  (hE1b 10 j c (Finset.univ.sup c) (fun i => Finset.le_sup (Finset.mem_univ i)) P).2.2.2.2.1

theorem ev_sh (hE1b : E1b) {R : Type} [CommRing R] (η : Fin 10 → R) (j : Fin 10)
    (c : Fin 10 → ℕ) (P : IntPolynomialTenVariables) :
    aeval (fun i => aeval η (shearInv j c i)) (bind₁ (shear j c) P) = aeval η P := by
  have h := aeval_bind₁ η (shearInv j c) (bind₁ (shear j c) P)
  rw [inv_shear hE1b] at h
  exact h.symm

theorem ev_shInv {R : Type} [CommRing R] (η : Fin 10 → R) (j : Fin 10)
    (c : Fin 10 → ℕ) (P : IntPolynomialTenVariables) :
    aeval η (bind₁ (shearInv j c) P) = aeval (fun i => aeval η (shearInv j c i)) P :=
  aeval_bind₁ η (shearInv j c) P

theorem transfer {F : Type} [Field F] [CharZero F] {Kf : Type} [Field Kf] [CharZero Kf]
    {z δ : ℕ} {ξ : Fin 10 → F} {m : Fin 10 → IntPolynomialTenVariables} {η : Fin 10 → Kf} (hG : GenPt z δ ξ m η)
    (P : IntPolynomialTenVariables) (hP : aeval η P = 0) : aeval ξ P = 0 := by
  have h := hG.2.2.2.2.2.2 (MvPolynomial.map (algebraMap ℤ ℚ) P)
    (by rw [MvPolynomial.aeval_map_algebraMap]; exact hP)
  rwa [MvPolynomial.aeval_map_algebraMap] at h

theorem poly_eval {R : Type} [CommRing R] (η : Fin 10 → R) (N : Polynomial IntPolynomialTenVariables) (u : IntPolynomialTenVariables) :
    (N.map (ev η)).eval (aeval η u) = aeval η (N.eval u) := by
  rw [Polynomial.eval_map]
  exact Polynomial.eval₂_hom (ev η) u

theorem homEval_eq {R : Type} [CommRing R] (Pp : Polynomial IntPolynomialTenVariables) (η : Fin 10 → R) (U V : IntPolynomialTenVariables) :
    homEval Pp η (aeval η U) (aeval η V) =
      aeval η (∑ n ∈ Finset.range (Pp.natDegree + 1),
        Pp.coeff n * U ^ n * V ^ (Pp.natDegree - n)) := by
  simp [homEval, ev, map_sum, map_mul, map_pow]

theorem x_int {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (y q : Fin 5 → F)
    (hy : ∀ i, w.valuation F (y i) ≤ 1) (hq : ∀ i, w.valuation F (q i) ≤ 1) :
    ∀ i, w.valuation F (xOf y q i) ≤ 1 := by
  have key : ∀ i : Fin (5 + 5), w.valuation F (Fin.append y q i) ≤ 1 := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact hy j
    · rw [Fin.append_right]; exact hq j
  exact key

theorem xi_eq {F : Type} [Field F] {δ : ℕ} {lam mu : Fin 10 → IntPolynomialTenVariables} (hLP : LinPair δ lam mu)
    (ξ x : Fin 10 → F) (hlam : ∀ i, aeval ξ (lam i) = x i) : ∀ i, ξ i = aeval x (mu i) := by
  intro i
  have h := congrArg (aeval ξ) (hLP.2.2.1 i)
  rw [aeval_X, aeval_bind₁] at h
  rw [show (fun j => aeval ξ (lam j)) = x from funext hlam] at h
  exact h.symm

theorem ev_lam {F : Type} [Field F] (ξ x : Fin 10 → F) (lam : Fin 10 → IntPolynomialTenVariables)
    (hlam : ∀ i, aeval ξ (lam i) = x i) (P : IntPolynomialTenVariables) : aeval ξ (bind₁ lam P) = aeval x P := by
  rw [aeval_bind₁, show (fun j => aeval ξ (lam j)) = x from funext hlam]

theorem t_xOf {F : Type} [Field F] (y q : Fin 5 → F) : aeval (xOf y q) tPoly = q 0 - y 0 := by
  simp only [tPoly, qVar, yVar, map_sub, aeval_X, xOf, Fin.append_left, Fin.append_right]

theorem tAt_eq {Kf : Type} [Field Kf] [CharZero Kf] (lam : Fin 10 → IntPolynomialTenVariables) (η : Fin 10 → Kf) :
    tAt lam η = aeval η (bind₁ lam tPoly) := by
  simp [tAt, genericQ, yAt, tPoly, qVar, yVar]

theorem leaf_mono {F : Type} [Field F] [NumberField F] (y : Fin 5 → F) (M M' : ℕ) (h : M ≤ M')
    (hL : Core.Leaf y M) : Core.Leaf y M' := by
  intro i hi
  obtain ⟨G, hG, hdeg, hD⟩ := hL i hi
  exact ⟨G, hG, hdeg.trans h, hD⟩

theorem vars_shear_sub (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) :
    (shear j c i).vars ⊆ {i, j} := by
  unfold shear
  split_ifs
  · refine (vars_add_subset _ _).trans ?_
    intro a ha
    rcases Finset.mem_union.mp ha with h | h
    · rw [vars_X] at h
      simp [Finset.mem_singleton.mp h]
    · have h2 := vars_mul (C (c i : ℤ)) (X j : IntPolynomialTenVariables) h
      rw [vars_C, vars_X, Finset.empty_union] at h2
      simp [Finset.mem_singleton.mp h2]
  · intro a ha
    rw [vars_X] at ha
    simp [Finset.mem_singleton.mp ha]

theorem vars_shearInv_sub (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) :
    (shearInv j c i).vars ⊆ {i, j} := by
  unfold shearInv
  split_ifs
  · intro a ha
    have hs : (X i - C (c i : ℤ) * X j : IntPolynomialTenVariables).vars ⊆ (X i : IntPolynomialTenVariables).vars ∪ (C (c i : ℤ) * X j : IntPolynomialTenVariables).vars :=
      vars_sub_subset ..
    rcases Finset.mem_union.mp (hs ha) with h | h
    · rw [vars_X] at h
      simp [Finset.mem_singleton.mp h]
    · have h2 := vars_mul (C (c i : ℤ)) (X j : IntPolynomialTenVariables) h
      rw [vars_C, vars_X, Finset.empty_union] at h2
      simp [Finset.mem_singleton.mp h2]
  · intro a ha
    rw [vars_X] at ha
    simp [Finset.mem_singleton.mp ha]

theorem bind_vars (f : Fin 10 → IntPolynomialTenVariables) (z : ℕ) (j : Fin 10) (hj : j.val < z)
    (hf : ∀ i, (f i).vars ⊆ {i, j}) (P : IntPolynomialTenVariables) (hP : P.vars ⊆ sVars z) :
    (bind₁ f P).vars ⊆ sVars z := by
  classical
  refine (vars_bind₁ f P).trans ?_
  intro a ha
  rw [Finset.mem_biUnion] at ha
  obtain ⟨i, hi, hai⟩ := ha
  have h1 := hf i hai
  rcases Finset.mem_insert.mp h1 with h | h
  · rw [h]; exact hP hi
  · rw [Finset.mem_singleton.mp h]
    simp [sVars, hj]

theorem combinedRelationPoly_coeff_zero (lam : Fin 10 → IntPolynomialTenVariables) (μ T' c : ℕ) (N Pp : Polynomial IntPolynomialTenVariables) (α β' : IntPolynomialTenVariables) :
    (CombinedRelationPoly lam μ T' c N Pp α β').coeff 0 =
      C (((T' + μ).factorial ^ Pp.natDegree : ℕ) : ℤ) * (α * N.coeff 0 + β' * Pp.leadingCoeff) := by
  unfold CombinedRelationPoly
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.finsetSum_coeff, Finset.sum_range_succ']
  have h0 : ∀ i ∈ Finset.range Pp.natDegree,
      (Polynomial.C (Pp.coeff (Pp.natDegree - (i + 1)) *
          C (((T' + μ).factorial ^ (Pp.natDegree - (i + 1)) : ℕ) : ℤ)) *
        (Polynomial.X * (taylorTailPolynomial μ (T' + μ) c).map (bind₁ lam)) ^ (i + 1)).coeff 0 = 0 := by
    intro i _
    rw [Polynomial.coeff_C_mul, mul_pow, Polynomial.coeff_X_pow_mul', if_neg (by omega), mul_zero]
  rw [Finset.sum_eq_zero h0, zero_add, pow_zero, Polynomial.coeff_C_mul, Polynomial.coeff_one_zero,
    mul_one, Nat.sub_zero, Polynomial.leadingCoeff]
  ring

theorem pow_le_Mc (K δ e : ℕ) (hK : 1 ≤ K) (hδ : δ ≤ K ^ (50000 ^ 10)) (he : e ≤ 50000) :
    δ ^ e ≤ Core.PowerBoundConstant K := by
  unfold Core.PowerBoundConstant
  calc δ ^ e ≤ (K ^ (50000 ^ 10)) ^ e := Nat.pow_le_pow_left hδ e
    _ = K ^ (50000 ^ 10 * e) := (pow_mul K _ e).symm
    _ ≤ K ^ (50000 ^ 10 * 50000) := Nat.pow_le_pow_right hK (Nat.mul_le_mul_left _ he)
    _ = K ^ (50000 ^ 11) := by rw [← pow_succ]

theorem two_mul_pow_le (δ a : ℕ) (hδ : 2 ≤ δ) : 2 * δ ^ a ≤ δ ^ (a + 1) := by
  rw [pow_succ, mul_comm]
  exact Nat.mul_le_mul_left _ hδ

theorem fin_of_n0 (I H d Kr : ℝ) (n0 : ℤ) (E M : ℕ) (hI : I ≤ Real.log |(n0 : ℝ)|)
    (hn : n0.natAbs ≤ 2 ^ E) (hE : E ≤ M) (hn0 : n0 ≠ 0) (hH : 0 ≤ H) (hd : 0 < d)
    (hK : 0 < Kr) : I ≤ H / d / Kr + M := by
  have h1 : (1 : ℝ) ≤ (n0.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hn0
  have h2 : Real.log |(n0 : ℝ)| = Real.log (n0.natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have h3 : Real.log (n0.natAbs : ℝ) ≤ Real.log ((2 ^ E : ℕ) : ℝ) :=
    Real.log_le_log (by linarith) (by exact_mod_cast hn)
  have h4 := log_two_pow_le E
  have h5 : (E : ℝ) ≤ M := by exact_mod_cast hE
  have h6 : 0 ≤ H / d / Kr := div_nonneg (div_nonneg hH hd.le) hK.le
  linarith

end

end IsogenyEstimate.X.RelationValuationBound

namespace IsogenyEstimate.X

open MvPolynomial NumberField IsDedekindDomain IsogenyEstimate.G IsogenyEstimate.E Height

attribute [local irreducible] IsogenyEstimate.Core.PowerBoundConstant

theorem X5_of (hE3a : E3a) (hE3b : E3b) (hE6a : E6a) (hE5d : E5d) (hE6e : E6e) (hXS : ShearedStateBound)
    (hX0a : X0a) (hX0c : X0c) (hDerivationCoordExistsUnique : IsogenyEstimate.M.DerivationCoordExistsUnique) (hM4 : IsogenyEstimate.M.M4) (hM5 : IsogenyEstimate.M.M5)
    (hX1 : X1) (hX2 : X2) (hX3 : X3) (hX4a : X4a) (hX4b : X4b) (hX4c : X4c) : X5 := by
  intro F _ _ y q hy hq ht K hK z δ ξ lam mu m hKδ hδK hS hGen hlm hm
  classical
  have hE1b := IsogenyEstimate.E.E1b_holds
  have hX0b := IsogenyEstimate.X.X0b_holds
  have hδ : 1024 ≤ δ := hK.trans hKδ
  have hK1 : 1 ≤ K := by omega
  have hMc : ∀ e, e ≤ 50000 → δ ^ e ≤ Core.PowerBoundConstant K := fun e he =>
    RelationValuationBound.pow_le_Mc K δ e hK1 hδK he
  have hpow : ∀ a b : ℕ, a ≤ b → δ ^ a ≤ δ ^ b := fun a b h => Nat.pow_le_pow_right (by omega) h
  have h2pow : ∀ a : ℕ, 2 * δ ^ a ≤ δ ^ (a + 1) := fun a => RelationValuationBound.two_mul_pow_le δ a (by omega)
  have hdpos : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hH0 : 0 ≤ Height.logHeight (Core.v11 y q) := logHeight_nonneg _
  have hξx : ∀ i, ξ i = aeval (xOf y q) (mu i) := RelationValuationBound.xi_eq hS.2.1 ξ (xOf y q) hS.2.2.1
  have hξint : ∀ w : HeightOneSpectrum (𝓞 F), (∀ i, w.valuation F (y i) ≤ 1) →
      (∀ i, w.valuation F (q i) ≤ 1) → ∀ i, w.valuation F (ξ i) ≤ 1 := by
    intro w hy' hq' i
    rw [hξx i]
    exact RelationValuationBound.val_aeval_le_one w _ (RelationValuationBound.x_int w y q hy' hq') _
  have htξ : aeval ξ (bind₁ lam tPoly) = q 0 - y 0 := by
    rw [RelationValuationBound.ev_lam ξ (xOf y q) lam hS.2.2.1, RelationValuationBound.t_xOf]
  obtain ⟨Kf, _, _, η, hη⟩ := hE3a F (xOf y q) z δ ξ lam mu m hδ hS
  obtain ⟨hr0y, hr0q, htη, hD2y, hD2q, -⟩ := hE5d F y q hy hq ht z δ ξ lam mu m hδ hS hGen Kf η hη
  have hdual : ∀ i : Fin 10, i.val < z → ∃! d : Derivation ℚ Kf Kf, IsDual z η d i :=
    hE6a F Kf z δ ξ m η hη
  let d : Fin 10 → Derivation ℚ Kf Kf := fun i =>
    if h : i.val < z then (hdual i h).exists.choose else 0
  have hd : ∀ i : Fin 10, i.val < z → IsDual z η (d i) i := by
    intro i h
    simp only [d, dif_pos h]
    exact (hdual i h).exists.choose_spec
  by_cases hcase : ∀ i : Fin 10, i.val < z → d i (yAt lam η 0) = 0
  · left
    have h := hE6e F y q z δ ξ lam mu m Kf η d hδ hS hη hd hcase
    have hΘ : Theta δ ≤ Core.PowerBoundConstant K := by
      unfold Theta
      exact hMc 20000 (by norm_num)
    exact h.trans (by exact_mod_cast hΘ)
  push Not at hcase
  obtain ⟨i0, hi0, hdi0⟩ := hcase
  have hz10 : z ≤ 10 := hS.1
  have hz1 : 1 ≤ z := by omega
  let w : Fin 10 := ⟨z - 1, by omega⟩
  have hw : w.val + 1 = z := by simp [w]; omega
  have hwz : w.val < z := by omega
  obtain ⟨N, hN0, hNdeg, hNc, hNη⟩ := hX0a F y q ht z δ ξ lam mu m hδ hS Kf η hη
  have hNξ : (N.map (ev ξ)).eval (q 0 - y 0) = 0 := by
    rw [← htξ, RelationValuationBound.poly_eval]
    apply RelationValuationBound.transfer hη
    rw [← RelationValuationBound.poly_eval, ← RelationValuationBound.tAt_eq]
    exact hNη

  by_cases hc0 : (N.coeff 0).totalDegree = 0
  · right; right
    intro S hSt
    have hC := totalDegree_eq_zero_iff_eq_C.mp hc0
    set n0 : ℤ := (N.coeff 0).coeff 0 with hn0def
    have hn0 : n0 ≠ 0 := by
      intro h
      apply hN0
      rw [hC, h, map_zero]
    have hI := hX0b F S ξ (q 0 - y 0) N n0 hn0 hC (fun w' hw' => by
      obtain ⟨hy', hq', ht', -⟩ := hSt w' hw' 0 (Nat.zero_le _)
      refine ⟨hξint w' hy' hq', ht', ?_⟩
      rw [hNξ]
      simp only [Core.finitePlaceAbs, map_zero]
      exact AbsoluteValue.nonneg _ _)
    have hn : n0.natAbs ≤ 2 ^ (δ ^ 312) := by
      have h := (hNc 0).2.2
      rw [hC, PolynomialNormAndLatticeGenerators.mvNorm_C] at h
      exact h
    rw [← Finset.sum_div] at hI ⊢
    exact RelationValuationBound.fin_of_n0 _ _ _ _ n0 (δ ^ 312) (Core.PowerBoundConstant K) hI hn (hMc 312 (by norm_num)) hn0
      hH0 hdpos hKpos

  have hc0' : 0 < (N.coeff 0).totalDegree := Nat.pos_of_ne_zero hc0
  obtain ⟨c1, hc1b, -, hLead1, hdual1⟩ := hX0c F z δ ξ m Kf η hη w hw (yAt lam η 0) d hd
    ⟨i0, hi0, hdi0⟩ (N.coeff 0) (hNc 0).1 hc0'
  have hc1 : ∀ i, c1 i ≤ δ ^ 14 + 1 := fun i => (hc1b i).trans (by have := (hNc 0).2.1; omega)
  let ξ1 := shXi w c1 ξ
  let lam1 := shPol w c1 lam
  let mu1 := shMu w c1 mu
  let m1 := shPol w c1 m
  let η1 : Fin 10 → Kf := fun i => aeval η (shearInv w c1 i)
  have hS1 : IsState (xOf y q) z δ ξ1 lam1 mu1 m1 :=
    (hXS F (xOf y q) z δ ξ lam mu m hδ hS hlm hm w w c1 0 hwz hwz hc1 (fun _ => Nat.zero_le _)).1
  have hl1 : ∀ i, aeval ξ1 (lam1 i) = xOf y q i := hS1.2.2.1
  have hη1 : GenPt z δ ξ1 m1 η1 := hE3b F Kf z δ ξ m η w c1 hwz hη
  have hev1 : ∀ P : IntPolynomialTenVariables, aeval η1 (bind₁ (shear w c1) P) = aeval η P := fun P =>
    RelationValuationBound.ev_sh hE1b η w c1 P
  have hevξ1 : ∀ P : IntPolynomialTenVariables, aeval ξ1 (bind₁ (shear w c1) P) = aeval ξ P := fun P =>
    RelationValuationBound.ev_sh hE1b ξ w c1 P
  have hy1 : yAt lam1 η1 = yAt lam η := funext fun i => hev1 _
  have hq1 : genericQ lam1 η1 = genericQ lam η := funext fun i => hev1 _
  have ht1 : tAt lam1 η1 = tAt lam η := by simp only [tAt, hy1, hq1]
  have hdualA : ∀ i : Fin 10, i.val < z → ∃! d : Derivation ℚ Kf Kf, IsDual z η1 d i :=
    hE6a F Kf z δ ξ1 m1 η1 hη1
  let d1 : Fin 10 → Derivation ℚ Kf Kf := fun i =>
    if h : i.val < z then (hdualA i h).exists.choose else 0
  have hd1 : ∀ i : Fin 10, i.val < z → IsDual z η1 (d1 i) i := by
    intro i h
    simp only [d1, dif_pos h]
    exact (hdualA i h).exists.choose_spec
  have hd1w : d1 w (yAt lam1 η1 0) ≠ 0 := by
    rw [hy1]
    exact hdual1 (d1 w) (hd1 w hwz)
  by_cases hall : ∀ i : Fin 10, i.val < z → IsogenyEstimate.M.IsDerivationDefectVector (d1 i) (yAt lam1 η1) 0
  · right; left
    exact RelationValuationBound.leaf_mono y _ _ (hMc 14 (by norm_num))
      (hM4 F y q hy hq ht z δ ξ1 lam1 mu1 m1 hδ hz1 hS1 Kf η1 d1 hη1 (by rw [hy1]; exact hr0y)
        hd1 w hw hd1w hall)
  push Not at hall
  obtain ⟨i1, hi1, hni1⟩ := hall
  obtain ⟨n, hn, -⟩ := hDerivationCoordExistsUnique Kf (d1 i1) (yAt lam1 η1) (by rw [hy1]; exact hD2y)
  obtain ⟨n', hn', -⟩ := hDerivationCoordExistsUnique Kf (d1 i1) (genericQ lam1 η1) (by rw [hq1]; exact hD2q)
  have hnn : n ≠ 0 := by
    rintro rfl
    exact hni1 hn
  have hM5' := hM5 F y q hy hq ht z δ ξ1 lam1 mu1 m1 hδ hz1 hS1 Kf η1 d1 hη1
    ⟨by rw [hy1]; exact hr0y, by rw [hq1]; exact hr0q⟩ hd1 w hw hd1w i1 hi1 n n' hn hn' hnn
  let sh1 : IntPolynomialTenVariables →+* IntPolynomialTenVariables := (bind₁ (shear w c1)).toRingHom
  let N' := N.map sh1
  have hN'c : ∀ i, N'.coeff i = bind₁ (shear w c1) (N.coeff i) := fun i => Polynomial.coeff_map _ _
  have hE1 := fun H => hE1b 10 w c1 (δ ^ 14 + 1) hc1 H
  have hN'deg : ∀ i, (N'.coeff i).totalDegree ≤ δ ^ 14 := fun i => by
    rw [hN'c, (hE1 _).1]
    exact (hNc i).2.1
  have hN'norm : ∀ i, mvNorm (N'.coeff i) ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14) := fun i => by
    rw [hN'c]
    calc _ ≤ mvNorm (N.coeff i) * (δ ^ 14 + 1 + 1) ^ (N.coeff i).totalDegree := (hE1 _).2.2.1
      _ ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14) := by
          apply Nat.mul_le_mul (hNc i).2.2
          calc (δ ^ 14 + 1 + 1) ^ (N.coeff i).totalDegree
              ≤ (δ ^ 14 + 2) ^ (N.coeff i).totalDegree := Nat.pow_le_pow_left (by omega) _
            _ ≤ (δ ^ 14 + 2) ^ (δ ^ 14) := Nat.pow_le_pow_right (by omega) (hNc i).2.1
  have hN'vars : ∀ i, (N'.coeff i).vars ⊆ sVars z := fun i => by
    rw [hN'c]
    exact RelationValuationBound.bind_vars _ z w hwz (RelationValuationBound.vars_shear_sub w c1) _ (hNc i).1
  have hLead' : Lead w (N'.coeff 0) := by
    rw [hN'c]
    exact hLead1
  have hN'nat : N'.natDegree ≤ kRel δ := Polynomial.natDegree_map_le.trans hNdeg
  have hN'ξ1 : (N'.map (ev ξ1)).eval (q 0 - y 0) = 0 := by
    rw [Polynomial.map_map]
    have : (ev ξ1).comp sh1 = ev ξ := RingHom.ext fun P => hevξ1 P
    rw [this]
    exact hNξ
  have htη1 : tAt lam1 η1 ≠ 0 := by
    rw [ht1]
    exact htη
  obtain ⟨c, hc, hv0, hcnu⟩ := hX1 F z δ ξ1 lam1 m1 hδ Kf η1 hη1 w hw (N'.coeff 0) hLead'
    (hN'deg 0) htη1 hM5'
  obtain ⟨Pp, hPv, hPdeg, hPnorm, hPhom, hcop⟩ := hX2 F y q z δ ξ1 lam1 mu1 m1 hδ hS1 Kf η1 hη1
    w hw (N'.coeff 0) hLead' (hN'deg 0) c hc htη1 hv0 (fun nu π hp h0 => (hcnu nu π hp h0).2)
  have hb0deg : Pp.leadingCoeff.totalDegree ≤ δ ^ 43 := by
    have := hPdeg Pp.natDegree le_rfl
    unfold Polynomial.leadingCoeff
    omega
  have hb0norm : mvNorm Pp.leadingCoeff ≤ 2 ^ (δ ^ 892) :=
    (Finset.single_le_sum (f := fun n => mvNorm (Pp.coeff n)) (fun n _ => Nat.zero_le _)
      (Finset.self_mem_range_succ Pp.natDegree)).trans hPnorm
  obtain ⟨α, β', hαv, hβv, hb'0, hb'v, hαdeg, hβdeg, hb'deg, hαn, hβn, hb'n⟩ :=
    hX3 z δ w hw hδ (N'.coeff 0) Pp.leadingCoeff hLead' (hN'deg 0) (hN'norm 0) (hPv _) hb0deg
      hb0norm hcop
  have hhom1 : homEval Pp ξ1 ((q 0 - y 0) ^ muE δ) (aeval (xOf y q) (vPoly (muE δ) c)) = 0 := by
    have e1 : (q 0 - y 0) ^ muE δ = aeval ξ1 ((bind₁ lam1 tPoly) ^ muE δ) := by
      rw [map_pow, RelationValuationBound.ev_lam ξ1 _ lam1 hl1, RelationValuationBound.t_xOf]
    have e2 : aeval (xOf y q) (vPoly (muE δ) c) = aeval ξ1 (bind₁ lam1 (vPoly (muE δ) c)) :=
      (RelationValuationBound.ev_lam ξ1 _ lam1 hl1 _).symm
    rw [e1, e2, RelationValuationBound.homEval_eq]
    apply RelationValuationBound.transfer hη1
    rw [← RelationValuationBound.homEval_eq, map_pow, ← RelationValuationBound.tAt_eq]
    exact hPhom

  have hξ1int : ∀ w' : HeightOneSpectrum (𝓞 F), (∀ i, w'.valuation F (y i) ≤ 1) →
      (∀ i, w'.valuation F (q i) ≤ 1) → ∀ i, w'.valuation F (ξ1 i) ≤ 1 := by
    intro w' hy' hq' i
    exact RelationValuationBound.val_aeval_le_one w' ξ (hξint w' hy' hq') _
  have hR : ∀ S : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ w' ∈ S, ∀ T ≤ Core.PowerBoundConstant K, Core.Taylor w' y q T) → ∀ T', 1 ≤ T' →
      T' + muE δ ≤ Core.PowerBoundConstant K → ∀ w' ∈ S,
      Core.finitePlaceAbs w' (((CombinedRelationPoly lam1 (muE δ) T' c N' Pp α β').map (ev ξ1)).eval (q 0 - y 0)) ≤
        Core.finitePlaceAbs w' (q 0 - y 0) ^ T' := by
    intro S hSt T' hT' hTM w' hw'
    obtain ⟨hy', hq', -, -⟩ := hSt w' hw' 0 (Nat.zero_le _)
    exact hX4b F w' y q ξ1 lam1 hl1 (hξ1int w' hy' hq') (muE δ) T' c N' Pp α β' ht hN'ξ1 hhom1
      (hX4a F w' y q (muE δ) T' c hT' ht (hSt w' hw' _ hTM))
  have hμ29 : 1 + muE δ ≤ δ ^ 29 := by
    unfold muE
    have h1 : 1 ≤ δ ^ 28 := Nat.one_le_pow _ _ (by omega)
    have : 2 * δ ^ 28 ≤ δ ^ 29 := h2pow 28
    omega
  have hk43 : Pp.natDegree ≤ δ ^ 43 := by
    have := hPdeg Pp.natDegree le_rfl
    omega
  by_cases hb'c : (α * N'.coeff 0 + β' * Pp.leadingCoeff).totalDegree = 0
  ·
    right; right
    intro S hSt
    have hC := totalDegree_eq_zero_iff_eq_C.mp hb'c
    set nb : ℤ := (α * N'.coeff 0 + β' * Pp.leadingCoeff).coeff 0 with hnbdef
    have hnb : nb ≠ 0 := by
      intro h
      apply hb'0
      rw [hC, h, map_zero]
    set n0 : ℤ := (((1 + muE δ).factorial ^ Pp.natDegree : ℕ) : ℤ) * nb with hn0def
    have hn0 : n0 ≠ 0 :=
      mul_ne_zero (by exact_mod_cast (pow_pos (Nat.factorial_pos _) _).ne') hnb
    have hcoef : (CombinedRelationPoly lam1 (muE δ) 1 c N' Pp α β').coeff 0 = C n0 := by
      rw [RelationValuationBound.combinedRelationPoly_coeff_zero, hC, hn0def, map_mul]
    have hT1 : 1 + muE δ ≤ Core.PowerBoundConstant K := hμ29.trans (hMc 29 (by norm_num))
    have hI := hX0b F S ξ1 (q 0 - y 0) (CombinedRelationPoly lam1 (muE δ) 1 c N' Pp α β') n0 hn0 hcoef
      (fun w' hw' => by
        obtain ⟨hy', hq', ht', -⟩ := hSt w' hw' 0 (Nat.zero_le _)
        refine ⟨hξ1int w' hy' hq', ht', ?_⟩
        have h := hR S hSt 1 le_rfl hT1 w' hw'
        rwa [pow_one] at h)
    have hnbA : nb.natAbs ≤ 2 ^ (δ ^ 1530) := by
      have h := hb'n
      rw [hC, PolynomialNormAndLatticeGenerators.mvNorm_C] at h
      exact h
    have hfact : (1 + muE δ).factorial ≤ 2 ^ ((1 + muE δ) * (1 + muE δ)) := by
      calc (1 + muE δ).factorial ≤ (1 + muE δ) ^ (1 + muE δ) := Nat.factorial_le_pow _
        _ ≤ (2 ^ (1 + muE δ)) ^ (1 + muE δ) :=
            Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
        _ = 2 ^ ((1 + muE δ) * (1 + muE δ)) := (pow_mul 2 _ _).symm
    have hE : (1 + muE δ) * (1 + muE δ) * Pp.natDegree + δ ^ 1530 ≤ Core.PowerBoundConstant K := by
      have h1 : (1 + muE δ) * (1 + muE δ) * Pp.natDegree ≤ δ ^ 29 * δ ^ 29 * δ ^ 43 :=
        Nat.mul_le_mul (Nat.mul_le_mul hμ29 hμ29) hk43
      have h2 : δ ^ 29 * δ ^ 29 * δ ^ 43 ≤ δ ^ 1530 := by
        rw [← pow_add, ← pow_add]
        exact hpow _ _ (by norm_num)
      have h3 : 2 * δ ^ 1530 ≤ δ ^ 1531 := h2pow 1530
      exact le_trans (by omega) (hMc 1531 (by norm_num))
    have hn : n0.natAbs ≤ 2 ^ ((1 + muE δ) * (1 + muE δ) * Pp.natDegree + δ ^ 1530) := by
      rw [hn0def, Int.natAbs_mul, Int.natAbs_natCast, pow_add, pow_mul]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hfact _) hnbA
    rw [← Finset.sum_div] at hI ⊢
    exact RelationValuationBound.fin_of_n0 _ _ _ _ n0 _ (Core.PowerBoundConstant K) hI hn hE hn0 hH0 hdpos hKpos
  have hb'pos : 0 < (α * N'.coeff 0 + β' * Pp.leadingCoeff).totalDegree := Nat.pos_of_ne_zero hb'c
  obtain ⟨T', D0, hD0, hT', hT'b, Fx, hFx0, hFxv, hFxdeg, hCx, hFxp⟩ :=
    hX4c F y q z δ K ξ1 lam1 mu1 m1 hK hKδ hS1 w hw c1 hc1 c N' Pp α β' hc hLead' hN'nat
      (fun i => ⟨hN'vars i, hN'deg i, hN'norm i⟩) hPv hPdeg hPnorm hαv hβv hαdeg hβdeg hαn hβn
      hb'v hb'pos hb'deg hN'ξ1
  right; right
  intro S hSt
  have hFx0deg : (bind₁ (shearInv w c1) Fx).totalDegree ≤ D0 := by
    rw [(hE1 Fx).2.1]
    exact hFxdeg
  have hFx0ne : bind₁ (shearInv w c1) Fx ≠ 0 := by
    intro h
    apply hFx0
    rw [← RelationValuationBound.shear_inv hE1b w c1 Fx, h, map_zero]
  have hFx0v : (bind₁ (shearInv w c1) Fx).vars ⊆ sVars z :=
    RelationValuationBound.bind_vars _ z w hwz (RelationValuationBound.vars_shearInv_sub w c1) _ hFxv
  have hval : aeval ξ (bind₁ (shearInv w c1) Fx) = aeval ξ1 Fx := RelationValuationBound.ev_shInv ξ w c1 Fx
  have hne : aeval ξ (bind₁ (shearInv w c1) Fx) ≠ 0 := hGen _ hFx0ne hFx0v hCx
  have hT1' : 1 ≤ T' := by
    rw [hT']
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hTM : T' + muE δ ≤ Core.PowerBoundConstant K := by
    have h1 : muE δ ≤ δ ^ 673 := by
      unfold muE
      exact hpow _ _ (by norm_num)
    have h2 : 2 * δ ^ 673 ≤ δ ^ 674 := h2pow 673
    exact le_trans (by omega) (hMc 674 (by norm_num))
  have hSF : ∀ w' ∈ S, Core.finitePlaceAbs w' (aeval ξ (bind₁ (shearInv w c1) Fx)) ≤
      Core.finitePlaceAbs w' (q 0 - y 0) ^ T' := by
    intro w' hw'
    obtain ⟨hy', hq', -, -⟩ := hSt w' hw' 0 (Nat.zero_le _)
    rw [hval]
    exact hFxp w' (hξ1int w' hy' hq') (hR S hSt T' hT1' hTM w' hw')
  have h5 := X5a_holds F y q ξ δ lam mu hS.2.1 hS.2.2.1 K D0 T' _ S hK1 hKδ hD0 hT' hFx0deg hCx
    hne hSF
  have hΘ2 : 2 * Theta δ ≤ Core.PowerBoundConstant K := by
    unfold Theta
    have h : 2 * δ ^ 20000 ≤ δ ^ 20001 := h2pow 20000
    exact h.trans (hMc 20001 (by norm_num))
  have hΘ2r : 2 * (Theta δ : ℝ) ≤ (Core.PowerBoundConstant K : ℝ) := by exact_mod_cast hΘ2
  linarith


theorem X5_of_M5_X2_X4c (hM5 : IsogenyEstimate.M.M5) (hX2 : X2) (hX4c : X4c) : X5 :=
  X5_of IsogenyEstimate.E.E3a_holds IsogenyEstimate.E.E3b_holds IsogenyEstimate.E.E6a_holds IsogenyEstimate.E.E5d_holds IsogenyEstimate.E.E6e_holds
    IsogenyEstimate.X.shearTransformation_holds IsogenyEstimate.X.X0a_holds IsogenyEstimate.X.X0c_holds IsogenyEstimate.M.derivationCoordExistsUnique_holds IsogenyEstimate.M.M4_holds hM5
    IsogenyEstimate.X.X1_holds hX2 IsogenyEstimate.X.X3_holds IsogenyEstimate.X.X4a_holds IsogenyEstimate.X.X4b_holds hX4c

end IsogenyEstimate.X
