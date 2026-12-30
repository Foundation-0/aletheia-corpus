import PCurvature.Units.Diagonal.GeometricOperators
import PCurvature.Units.OperatorAction.Main
import PCurvature.Units.Residue.Main
import PCurvature.Units.SymbolFiltration.Main

namespace PCurvatureTheory.Diag
open MvPolynomial Finset Theta
open scoped PowerSeries
variable {p : ℕ} [Fact p.Prime] [Fact (p ≠ 2)] {k s : ℕ}
local notation "𝓡" => MvPolynomial (Fin k × Fin s) ℂ_[p]

theorem Theta.exists_column {D : Nodes p s} {l : Fin k × Fin s → ℂ_[p]} {ρ : 𝓡 →ₐ[ℂ_[p]] Module.End ℂ_[p] 𝓡} (ν : Fin k × Fin s) {Y₀ Y}
    (h₀ : IsFund (D.system l ν.2) Y₀) (hF : HasFrobenius Y₀) (hY : IsFund (D.system (centred l) ν.2) Y)
    (hρ : ∀ a b, Y a b ∈ series ρ ∧ Y⁻¹ a b ∈ series ρ) :
    ∃ (r : Fin k × Fin s → ℕ → 𝓡) (z : ℕ → 𝓡), (∀ i, ∃ c : ℤ, ∀ m : ℕ, Low wt ((2 * wt ν - 1) * m + c) (r i m)) ∧
      (∃ c : ℤ, ∀ m : ℕ, Low wt ((2 * wt ν - 1) * m + c) (z m)) ∧ z 0 = 1 ∧ (∀ m, ∑ i, X i * r i m = z (m + 1) + X ν * z m) ∧
      ∀ i, (fun N => (dworkPi p ^ wt ν)⁻¹ ^ N • ∑ m ∈ range (N + 1), N.choose m • (X ν ^ (N - m) * r i m)) ∈ arrays ρ ℕ := by
  obtain ⟨g, hg, hd, he⟩ := hF
  let a (M : Matrix (Fin k) (Fin k) ℂ_[p]⟦X⟧) : Matrix (Fin k) (Fin k) 𝓡⟦X⟧ := up p Y⁻¹ * M.map (PowerSeries.map C)
  let E (i : Fin k × Fin s) := lin p g (term D ν.2 i)
  have slow_a (M x y) : Slow wt (a M x y) := sum_mem (S := slow ℂ_[p] wt) fun m _ =>
    mul_mem (let ⟨_, h⟩ := low_fund hY x m; slow_expand (Fact.out : p.Prime).two_le fun n => (h n).2) (slow_map _)
  have geo_a {M : Matrix (Fin k) (Fin k) ℂ_[p]⟦X⟧} (hM : ∀ x y, GeoSeries (M x y)) (x y) : (a M * Y) x y ∈ series ρ := by
    simp only [a, Matrix.mul_apply]
    exact sum_mem fun m _ => mul_mem (sum_mem fun n _ => mul_mem (expand_mem (hρ x n).2) (map_mem ρ (hM n m))) (hρ m y).1
  have der : (a g * Y).map (PowerSeries.derivative (R := 𝓡)) = ∑ i, (X i : 𝓡) • (a (E i) * Y) := by
    rw [deriv_theta p hY, system_centred, map_add, lin_map, deriv_map, ← add_assoc, ← Matrix.map_add _ (map_add _), horizontal p h₀ he]
    simp [lin_map, mul_sum, sum_mul, a, E]
  let c := (g.map PowerSeries.constantCoeff).det⁻¹
  obtain ⟨K, hK⟩ := exists_ell (R := ℂ_[p]) ν.1
  refine ⟨fun i m => ∑ x, pair ((a g * Y).updateRow x ((a (E i) * Y) x)) ((C c * K x).map C * (ell 𝓡 ν.1 - C (X ν)) ^ m),
    fun m => pair (a g * Y) (C (C c) * (ell 𝓡 ν.1 - C (X ν)) ^ m), fun i => ?_, low_pair hY (slow_a g) _ ν.1, ?_, fun m => ?_, fun i => ?_⟩
  · choose d h using fun x => low_pair hY (a := (a g).updateRow x (a (E i) x))
      (fun _ _ => by rw [Matrix.updateRow_apply]; split_ifs <;> apply slow_a) ((C c * K x).map C) ν.1
    obtain ⟨e, he⟩ := Finite.exists_le d
    refine ⟨e, fun m => sum_induction _ (Low wt _) (fun _ _ => low_add) low_zero fun x _ => ?_⟩
    have := h x m
    rw [Matrix.updateRow_mul] at this
    exact low_mono this (by linarith [he x])
  · have h1 : (up p Y⁻¹).det.constantCoeff = 1 := by
      have := congrArg PowerSeries.constantCoeff (Matrix.det_nonsing_inv_mul_det Y (isUnit_det hY))
      rw [map_mul, RingHom.map_det _ Y, RingHom.mapMatrix_apply, hY.initial, Matrix.det_one, mul_one] at this
      rwa [up, ← AlgHom.map_det, PowerSeries.constantCoeff_expand]
    have h2 : (a g * Y).det.constantCoeff = C (g.map PowerSeries.constantCoeff).det := by
      rw [Matrix.det_mul, Matrix.det_mul, map_mul, map_mul, h1, RingHom.map_det _ Y, RingHom.mapMatrix_apply, hY.initial, Matrix.det_one, mul_one,
        one_mul, RingHom.map_det, RingHom.map_det]; rfl
    beta_reduce
    rw [pow_zero, mul_one, C_apply (a := (C c : 𝓡)), pair_monomial, ← C_1, ← inv_mul_cancel₀ hd, C_mul, ← h2, RingHom.map_det]
    congr 2; ext x y : 1; simp
  · beta_reduce
    rw [← smul_eq_mul (X ν), ← map_smul, ← map_add]
    simp only [mul_sum]
    rw [sum_comm, ← sum_congr rfl fun x _ => pair_mul_X (a g * Y) (a := x) (fun b => by simpa [Matrix.sum_apply] using congrFun₂ der x b) _, ← map_sum]
    congr 1
    have := congrArg (map (C : ℂ_[p] →+* 𝓡)) hK
    simp only [map_ell, map_sum, map_mul, map_X] at this
    rw [pow_succ, smul_eq_C_mul]
    generalize (ell 𝓡 ν.1 - C (X ν)) ^ m = P
    trans C (C c) * P * ell 𝓡 ν.1
    · rw [← this, mul_sum]; exact sum_congr rfl fun x _ => by rw [map_mul, map_C]; ring
    · ring
  · convert sum_mem (t := univ) fun x _ => pair_mem (ρ := ρ) (θ := (a g * Y).updateRow x ((a (E i) * Y) x)) (fun _ _ => by
      rw [Matrix.updateRow_apply]; split_ifs; exacts [geo_a (lin_geo hg (term_geo D _ _)) .., geo_a hg ..]) ν.1 (C c * K x) using 2 with N
    rw [Finset.sum_apply, ← smul_sum]
    congr 1
    simp only [mul_sum, smul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_pair ..

theorem Theta.geo_of_formula {ι : Type} [Fintype ι] {ρ : MvPolynomial ι ℂ_[p] →ₐ[ℂ_[p]] Module.End ℂ_[p] (MvPolynomial ι ℂ_[p])} {w : ι → ℕ}
    {J : ℕ → MvPolynomial ι ℂ_[p]} {c : ℕ}
    (hc : ∀ (f : MvPolynomial ι ℂ_[p]) (d : ℕ), Low w d f → constantCoeff f = ∑ N ∈ range (c * d + c),
      (-1) ^ N * ((c * d + c).choose (N + 1) : ℂ_[p]) * (ρ (f * J N) 1).coeff (Finsupp.equivFunOnFinite.symm fun _ => N))
    (hJ : J ∈ arrays ρ ℕ) {f : (MvPolynomial ι ℂ_[p])⟦X⟧} (hf : f ∈ series ρ) {d : ℤ} (hd : ∀ n : ℕ, Low w (2 * n + d) (PowerSeries.coeff n f)) :
    GeoSeries (f.map constantCoeff) := by
  have (n : ℕ) := hc (PowerSeries.coeff n f) (2 * n + d.toNat) (low_mono (hd n) (by omega))
  simp only [GeoSeries, PowerSeries.coeff_map, this]
  exact lagrange_geo hf hJ c d.toNat

theorem Theta.special {D : Nodes p s} {l : Fin k × Fin s → ℂ_[p]} {j Y U} (hY : IsFund (D.system l j) Y) (hU : IsFund (D.system (centred l) j) U)
    (a b) : Y a b = (U a b).map constantCoeff ∧ Y⁻¹ a b = (U⁻¹ a b).map constantCoeff := by
  have h := isFund_map constantCoeff hU
  rw [system_map] at h
  obtain rfl := Theta.unique hY h
  rw [Matrix.inv_eq_left_inv (B := U⁻¹.map (PowerSeries.map constantCoeff))]
  · exact ⟨Matrix.map_apply, Matrix.map_apply⟩
  · rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ (isUnit_det hU)]; simp

theorem Theta.exists_centred (D : Nodes p s) (l : Fin k × Fin s → ℂ_[p]) : ∃ ρ : 𝓡 →ₐ[ℂ_[p]] Module.End ℂ_[p] 𝓡,
    (∀ ν, Raises wt ν (dworkPi p ^ wt ν) (ρ (X ν))) ∧
      ∀ j Y, IsFund (D.system (centred l) j) Y → ∀ a b, Y a b ∈ series ρ ∧ Y⁻¹ a b ∈ series ρ := by
  obtain ⟨ρ, hρ, geo⟩ := exists_action D k
  obtain ⟨φ, hφ⟩ : ∃ φ : 𝓡 →ₐ[ℂ_[p]] 𝓡, ∀ ν, φ (X ν) = X ν - C (l ν) := ⟨aeval _, aeval_X _⟩
  refine ⟨ρ.comp φ, fun ν => ?_, fun j Y hY a b => ?_⟩
  · rw [Raises, AlgHom.comp_apply, hφ, map_sub, sub_right_comm, algHom_C, Algebra.algebraMap_eq_smul_one]
    refine sub_mem (hρ ν) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, 0, by simp [wt], (basisMonomials _ _).ext fun m => ?_⟩))
    rw [diffOp, Module.Basis.constr_basis]; simp
  · have h := isFund_map (φ : 𝓡 →+* 𝓡) hY
    have e : (D.system (centred l) j).map (PowerSeries.map (φ : 𝓡 →+* 𝓡)) = D.system (X : _ → 𝓡) j := by
      ext x y : 1
      simp only [Nodes.system, companion, Matrix.map_apply, Matrix.of_apply]
      split_ifs
      · have (ν : Fin k × Fin s) : φ (centred l ν) = X ν := by simp [centred, hφ]
        ext n : 1; simp [this]
      all_goals simp
    obtain ⟨h1, h2⟩ := geo j _ (e ▸ h) a b
    rw [Matrix.inv_eq_left_inv (B := Y⁻¹.map (PowerSeries.map (φ : 𝓡 →+* 𝓡)))
      (by rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ (isUnit_det hY)]; simp)] at h2
    exact ⟨mem_series.2 (h1.congr (by simp)), mem_series.2 (h2.congr (by simp))⟩

theorem geo_fund (D : Nodes p s) (l : Fin k × Fin s → ℂ_[p]) (Y : Fin s → Matrix (Fin k) (Fin k) (PowerSeries ℂ_[p]))
    (hY : ∀ j, IsFund (D.system l j) (Y j)) (hF : ∀ j, HasFrobenius (Y j)) (j a b) :
    GeoSeries (Y j a b) ∧ GeoSeries ((Y j)⁻¹ a b) := by
  obtain ⟨ρ, hρ, geo⟩ := exists_centred D l
  choose U hU using fun j => Theta.exists_isFund (D.system (centred l) j)
  choose r z hr hz z0 rel hI using fun ν => exists_column (ρ := ρ) ν (hY ν.2) (hF ν.2) (hU ν.2) (geo _ _ (hU ν.2))
  obtain ⟨c, hc⟩ := residue (ι := Fin k × Fin s) (w := wt) (u := fun ν => dworkPi p ^ wt ν) (r := fun i ν => r ν i)
    (fun _ => Nat.succ_pos _) (fun _ => pow_ne_zero _ (dworkPi_ne_zero p)) hρ
    (fun i ν => hr ν i) hz z0 rel
  have hJ := Theta.det_mem (ρ := ρ) (X := ℕ) (M := fun N => .of fun i ν : Fin k × Fin s =>
    (dworkPi p ^ wt ν)⁻¹ ^ N • ∑ m ∈ range (N + 1), N.choose m • (X ν ^ (N - m) * r ν i m)) fun i ν => hI ν i
  obtain ⟨d, hd⟩ := low_fund (hU j) a b
  obtain ⟨e, e'⟩ := special (hY j) (hU j) a b
  rw [e, e']
  exact ⟨geo_of_formula hc hJ (geo j _ (hU j) a b).1 fun n => (hd n).1,
    geo_of_formula hc hJ (geo j _ (hU j) a b).2 fun n => (hd n).2⟩

end PCurvatureTheory.Diag
