import Mathlib
import ZilberPink.Siegel.ModularFormStatements
import ZilberPink.Siegel.AuxiliaryStatements
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink
open Matrix
variable {g : ℕ}

private theorem val_mul_val_inv (c : Sp g) : c.1 * (c⁻¹).1 = 1 := by
  exact congrArg Subtype.val (mul_inv_cancel c)

private theorem val_inv_mul_val (c : Sp g) : (c⁻¹).1 * c.1 = 1 := by
  exact congrArg Subtype.val (inv_mul_cancel c)

private theorem toR_mul (x y : Mat g ℚ) : toR (x * y) = toR x * toR y :=
  Matrix.map_mul (f := Rat.castHom ℝ)

private theorem toQ_mul (x y : Mat g ℤ) : toQ (x * y) = toQ x * toQ y :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

private theorem toR_toQ_mul (x y : Mat g ℤ) : toR (toQ (x * y)) = toR (toQ x) * toR (toQ y) := by
  rw [toQ_mul, toR_mul]

private theorem exists_int_smul (z : Mat g ℚ) : ∃ (D : ℕ) (w : Mat g ℤ), 0 < D ∧ toQ w = (D : ℚ) • z := by
  set D := ∏ i, ∏ j, (z i j).den
  have hD : 0 < D := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (z i j).den_pos
  have h : ∀ i j, ∃ m : ℤ, (m : ℚ) = D * z i j := by
    intro i j
    obtain ⟨k, hk⟩ : (z i j).den ∣ D :=
      (Finset.dvd_prod_of_mem (fun j => (z i j).den) (Finset.mem_univ j)).trans
        (Finset.dvd_prod_of_mem (fun i => ∏ j, (z i j).den) (Finset.mem_univ i))
    refine ⟨k * (z i j).num, ?_⟩
    rw [hk]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  choose w hw using h
  exact ⟨D, Matrix.of w, hD, by ext i j; simp [toQ, hw]⟩

private theorem finite_trace_le {P : Mat g ℝ} (hP : P.PosDef) (c : ℝ) :
    {w : Mat g ℤ | (toR (toQ w) * (P⁻¹ * (toR (toQ w))ᵀ * P)).trace ≤ c}.Finite := by
  have hH := hP.isHermitian
  set U : Mat g ℝ := ↑hH.eigenvectorUnitary with hU
  set s : SymplecticIndex g → ℝ := fun i => Real.sqrt (hH.eigenvalues i) with hs
  have hd : ∀ i, 0 < hH.eigenvalues i := hP.eigenvalues_pos
  have hs0 : ∀ i, 0 < s i := fun i => Real.sqrt_pos.2 (hd i)
  have hss : ∀ i, s i * s i = hH.eigenvalues i := fun i => Real.mul_self_sqrt (hd i).le
  have hUU : Uᵀ * U = 1 := by
    have := Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have hUU' : U * Uᵀ = 1 := by
    have := Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have hPs : P = U * diagonal hH.eigenvalues * Uᵀ := by
    have := hH.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at this
    simpa using this
  set R : Mat g ℝ := diagonal s * Uᵀ with hR
  set Ri : Mat g ℝ := U * diagonal (fun i => (s i)⁻¹) with hRi
  have hRRi : R * Ri = 1 := by
    rw [hR, hRi, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hUU, Matrix.one_mul, diagonal_mul_diagonal]
    rw [← diagonal_one]; congr 1; funext i; exact mul_inv_cancel₀ (hs0 i).ne'
  have hRiR : Ri * R = 1 := by
    rw [hR, hRi, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal]
    have : (fun i => (s i)⁻¹ * s i) = fun _ => (1 : ℝ) := by
      funext i; exact inv_mul_cancel₀ (hs0 i).ne'
    rw [this, diagonal_one, Matrix.one_mul, hUU']
  have hRtR : Rᵀ * R = P := by
    rw [hR, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (diagonal s), diagonal_mul_diagonal, hPs, Matrix.mul_assoc]
    congr 3; funext i; exact hss i
  have hPinv : P⁻¹ = Ri * Riᵀ := by
    apply inv_eq_right_inv
    rw [← hRtR, Matrix.mul_assoc, ← Matrix.mul_assoc R, hRRi, Matrix.one_mul, ← transpose_mul,
      hRiR, transpose_one]
  clear_value R Ri
  have hQ : ∀ W : Mat g ℝ, (W * (P⁻¹ * Wᵀ * P)).trace =
      ((R * W * Ri) * (R * W * Ri)ᵀ).trace := by
    intro W
    rw [hPinv, ← hRtR, transpose_mul, transpose_mul]
    have e1 : W * (Ri * Riᵀ * Wᵀ * (Rᵀ * R)) = (W * (Ri * Riᵀ * Wᵀ * Rᵀ)) * R := by
      simp only [Matrix.mul_assoc]
    have e2 : R * W * Ri * (Riᵀ * (Wᵀ * Rᵀ)) = R * (W * (Ri * Riᵀ * Wᵀ * Rᵀ)) := by
      simp only [Matrix.mul_assoc]
    rw [e1, e2, trace_mul_comm]
  have hsq : ∀ X : Mat g ℝ, ∀ a b, |X a b| ≤ 1 + (X * Xᵀ).trace := by
    intro X a b
    have htr : (X * Xᵀ).trace = ∑ i, ∑ j, X i j * X i j := by
      simp [trace, mul_apply]
    have hle : X a b * X a b ≤ ∑ i, ∑ j, X i j * X i j := by
      have h1 : X a b * X a b ≤ ∑ j, X a j * X a j :=
        Finset.single_le_sum (f := fun j => X a j * X a j) (fun j _ => mul_self_nonneg _)
          (Finset.mem_univ b)
      have h2 : ∑ j, X a j * X a j ≤ ∑ i, ∑ j, X i j * X i j :=
        Finset.single_le_sum (f := fun i => ∑ j, X i j * X i j)
          (fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _) (Finset.mem_univ a)
      linarith
    rw [htr]
    nlinarith [sq_abs (X a b), sq_nonneg (|X a b| - 1)]
  set bd : SymplecticIndex g → SymplecticIndex g → ℝ := fun i j => (1 + c) * ∑ a, ∑ b, |Ri i a| * |R b j| with hbd
  refine (Set.finite_Icc (fun i j => -⌈bd i j⌉) (fun i j => ⌈bd i j⌉) :
    (Set.Icc _ _ : Set (SymplecticIndex g → SymplecticIndex g → ℤ)).Finite).subset ?_
  intro w hw
  set W := toR (toQ w) with hW
  set X := R * W * Ri with hX
  have hWX : W = Ri * X * R := by
    rw [hX, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hRiR, Matrix.one_mul, Matrix.mul_assoc,
      hRiR, Matrix.mul_one]
  have hXc : (X * Xᵀ).trace ≤ c := by rw [hX, ← hQ]; exact hw
  have hent : ∀ i j, |(w i j : ℝ)| ≤ bd i j := by
    intro i j
    have hwij : (w i j : ℝ) = W i j := by rw [hW]; exact (Rat.cast_intCast _).symm
    rw [hwij, hWX]
    simp only [mul_apply]
    calc |∑ b, (∑ a, Ri i a * X a b) * R b j|
        ≤ ∑ b, |(∑ a, Ri i a * X a b) * R b j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b, (∑ a, |Ri i a| * (1 + c)) * |R b j| := by
          gcongr with b _
          rw [abs_mul]
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          rw [abs_mul]
          gcongr
          exact (hsq X a b).trans (by linarith)
      _ = bd i j := by
          rw [hbd]
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · have h := (abs_le.1 (hent i j)).1
    have : -(⌈bd i j⌉ : ℝ) ≤ w i j := le_trans (neg_le_neg (Int.le_ceil _)) h
    exact_mod_cast this
  · have h := (abs_le.1 (hent i j)).2
    exact Int.cast_le.1 (h.trans (Int.le_ceil _))

private theorem dvd_conj_sub_one (β : Sp g) (h : Cong 4 β.1 1 ∨ Cong 4 β.1 (-1)) (p q : SymplecticIndex g × SymplecticIndex g) :
    (4 : ℤ) ∣ ((Matrix.of fun p q : SymplecticIndex g × SymplecticIndex g => β.1 p.1 q.1 * (β⁻¹ : Sp g).1 q.2 p.2) - 1) p q := by
  have hmod : ∀ A B : Mat g ℤ, Cong 4 A B →
      A.map (Int.castRingHom (ZMod 4)) = B.map (Int.castRingHom (ZMod 4)) := by
    intro A B hAB
    ext i j
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd ((A - B) i j) 4).2 (by exact_mod_cast hAB i j)
    simpa [sub_eq_zero] using this
  obtain ⟨s, hs, hss⟩ : ∃ s : ZMod 4, β.1.map (Int.castRingHom (ZMod 4)) = s • 1 ∧ s * s = 1 := by
    rcases h with h | h
    · exact ⟨1, by simpa using hmod _ _ h, by decide⟩
    · refine ⟨-1, ?_, by decide⟩
      rw [hmod _ _ h]
      ext i j
      by_cases hij : i = j <;> simp [hij]
  have hinv : (β⁻¹ : Sp g).1.map (Int.castRingHom (ZMod 4)) = s • 1 := by
    have h1 := congrArg (Matrix.map · (Int.castRingHom (ZMod 4))) (val_inv_mul_val β)
    simp only [Matrix.map_mul, hs, Matrix.mul_smul, Matrix.mul_one, Matrix.map_one,
      map_zero, map_one] at h1
    calc (β⁻¹ : Sp g).1.map (Int.castRingHom (ZMod 4))
        = (s * s) • (β⁻¹ : Sp g).1.map (Int.castRingHom (ZMod 4)) := by rw [hss, one_smul]
      _ = s • 1 := by rw [mul_smul, h1]
  have he : ∀ (A : Mat g ℤ), A.map (Int.castRingHom (ZMod 4)) = s • 1 → ∀ i j,
      (A i j : ZMod 4) = s * (1 : Mat g (ZMod 4)) i j := by
    intro A hA i j
    simpa using congrFun (congrFun hA i) j
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  simp only [Matrix.sub_apply, Matrix.of_apply, Int.cast_sub, Int.cast_mul, he _ hs, he _ hinv,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : p1 = q1 <;> by_cases h2 : p2 = q2
  · simp [h1, h2, hss]
  · simp [h1, h2, Ne.symm h2]
  · simp [h1, h2]
  · simp [h1, h2, Ne.symm h2]

private theorem conj_mulVec (β : Sp g) (m : Mat g ℤ) :
    (Matrix.of fun p q : SymplecticIndex g × SymplecticIndex g => β.1 p.1 q.1 * (β⁻¹ : Sp g).1 q.2 p.2) *ᵥ
      (fun p => m p.1 p.2) = fun p => (β.1 * m * (β⁻¹).1) p.1 p.2 := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, Matrix.mul_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

private theorem conj_pow_mulVec (β : Sp g) (w : Mat g ℤ) (n : ℕ) :
    (Matrix.of fun p q : SymplecticIndex g × SymplecticIndex g => β.1 p.1 q.1 * (β⁻¹ : Sp g).1 q.2 p.2) ^ n *ᵥ
      (fun p => w p.1 p.2) = fun p => ((β ^ n).1 * w * ((β ^ n)⁻¹).1) p.1 p.2 := by
  induction n with
  | zero => funext p; simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, conj_mulVec, pow_succ', _root_.mul_inv_rev]
    simp only [Submonoid.coe_mul, Matrix.mul_assoc]

private theorem siegelQuadForm_act (hL2 : L2) (β : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) :
    qf (act β.1 τ) = (toR (toQ (β⁻¹).1))ᵀ * qf τ * toR (toQ (β⁻¹).1) := by
  have hα := ((hL2 g).2.1 β).1
  have hcx := (((hL2 g).2.2.2 _ hα).2 τ hτ).2.1
  have hBBi : toR (toQ β.1) * toR (toQ (β⁻¹).1) = 1 := by
    rw [← toR_toQ_mul, val_mul_val_inv]; simp [toR, toQ]
  have hinv : (toR (toQ β.1))⁻¹ = toR (toQ (β⁻¹).1) := Matrix.inv_eq_right_inv hBBi
  have hsp : (toR (toQ β.1))ᵀ * J (Fin g) ℝ * toR (toQ β.1) = J (Fin g) ℝ := by
    have h' := congrArg (fun m => toR (toQ m)) (SymplecticGroup.mem_iff'.1 β.2)
    have hJ : toR (toQ (J (Fin g) ℤ)) = J (Fin g) ℝ := by
      exact (congrArg (Matrix.map · (Rat.cast : ℚ → ℝ)) (Matrix.map_J (Fin g) (Int.castRingHom ℚ))).trans
        (Matrix.map_J (Fin g) (Rat.castHom ℝ))
    have hT : toR (toQ β.1ᵀ) = (toR (toQ β.1))ᵀ := by simp [toR, toQ, Matrix.transpose_map]
    simpa only [toR_toQ_mul, hJ, hT] using h'
  have hJ : J (Fin g) ℝ * toR (toQ β.1) = (toR (toQ (β⁻¹).1))ᵀ * J (Fin g) ℝ := by
    calc J (Fin g) ℝ * toR (toQ β.1)
        = (toR (toQ β.1) * toR (toQ (β⁻¹).1))ᵀ * J (Fin g) ℝ * toR (toQ β.1) := by
          rw [hBBi, Matrix.transpose_one, Matrix.one_mul]
      _ = (toR (toQ (β⁻¹).1))ᵀ * ((toR (toQ β.1))ᵀ * J (Fin g) ℝ * toR (toQ β.1)) := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (toR (toQ (β⁻¹).1))ᵀ * J (Fin g) ℝ := by rw [hsp]
  rw [qf, qf, (hL2 g).1, hcx, hinv]
  calc -(J (Fin g) ℝ * (toR (toQ β.1) * cx τ * toR (toQ (β⁻¹).1)))
      = -(J (Fin g) ℝ * toR (toQ β.1) * cx τ * toR (toQ (β⁻¹).1)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hJ]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

private theorem conj_commute {𝔩 : Lie g} {β : Sp g} (h : IsConjugateLieAlgebra (toQ β.1) 𝔩 𝔩) {W : Mat g ℝ}
    (hW : ∀ A ∈ 𝔩, W * toR A = toR A * W) (A : Mat g ℚ) (hA : A ∈ 𝔩) :
    toR (toQ β.1) * W * toR (toQ (β⁻¹).1) * toR A = toR A * (toR (toQ β.1) * W * toR (toQ (β⁻¹).1)) := by
  have hQ1 : toQ β.1 * toQ (β⁻¹).1 = 1 := by rw [← toQ_mul, val_mul_val_inv]; simp [toQ]
  have hA' : toQ (β⁻¹).1 * A * toQ β.1 ∈ 𝔩 := by
    apply (h _).2
    rw [Matrix.inv_eq_right_inv hQ1]
    rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ1, Matrix.one_mul, Matrix.mul_assoc, hQ1, Matrix.mul_one]
  have hc := hW _ hA'
  simp only [toR_mul] at hc
  have hR1 : toR (toQ β.1) * toR (toQ (β⁻¹).1) = 1 := by rw [← toR_mul, hQ1]; simp [toR]
  calc toR (toQ β.1) * W * toR (toQ (β⁻¹).1) * toR A
      = toR (toQ β.1) * (W * (toR (toQ (β⁻¹).1) * toR A * toR (toQ β.1))) * toR (toQ (β⁻¹).1) := by
        simp only [Matrix.mul_assoc, hR1, Matrix.mul_one]
    _ = toR (toQ β.1) * (toR (toQ (β⁻¹).1) * toR A * toR (toQ β.1) * W) * toR (toQ (β⁻¹).1) := by
        rw [hc]
    _ = toR A * (toR (toQ β.1) * W * toR (toQ (β⁻¹).1)) := by
        simp only [← Matrix.mul_assoc, hR1, Matrix.one_mul]

private theorem trace_conj (hL1 : L1) (hL2 : L2) (hS8 : S8) {𝔩 : Lie g} {τ : Pt g} {β : Sp g}
    (hN : Nor 𝔩 τ) (hβτ : act β.1 τ ∈ ws 𝔩 τ) {W : Mat g ℝ}
    (hW : ∀ A ∈ 𝔩, toR (toQ β.1) * W * toR (toQ (β⁻¹).1) * toR A =
      toR A * (toR (toQ β.1) * W * toR (toQ (β⁻¹).1))) :
    (toR (toQ β.1) * W * toR (toQ (β⁻¹).1) * ((qf τ)⁻¹ *
      (toR (toQ β.1) * W * toR (toQ (β⁻¹).1))ᵀ * qf τ)).trace = (W * ((qf τ)⁻¹ * Wᵀ * qf τ)).trace := by
  have h8 := (hS8 g 𝔩 τ _ hN hW).2 _ hβτ
  rw [siegelQuadForm_act hL2 β hN.1] at h8
  set B := toR (toQ β.1) with hB
  set Bi := toR (toQ (β⁻¹).1) with hBi
  set P := qf τ with hP
  have hR1 : B * Bi = 1 := by rw [hB, hBi, ← toR_toQ_mul, val_mul_val_inv]; simp [toR, toQ]
  have hR2 : Bi * B = 1 := by rw [hB, hBi, ← toR_toQ_mul, val_inv_mul_val]; simp [toR, toQ]
  have hT2 : Bᵀ * Biᵀ = 1 := by rw [← Matrix.transpose_mul, hR2, Matrix.transpose_one]
  have hdet : IsUnit P.det := by rw [((hL1 g).1 τ hN.1).2.2.2.1]; exact isUnit_one
  have hPP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hdet
  have hinv : (Biᵀ * P * Bi)⁻¹ = B * P⁻¹ * Bᵀ := by
    apply Matrix.inv_eq_left_inv
    calc B * P⁻¹ * Bᵀ * (Biᵀ * P * Bi) = B * (P⁻¹ * (Bᵀ * Biᵀ) * P) * Bi := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hT2, Matrix.mul_one, hPP, Matrix.mul_one, hR1]
  rw [hinv] at h8
  rw [← h8]
  have hR2' : ∀ M : Mat g ℝ, Bi * (B * M) = M := fun M => by
    rw [← Matrix.mul_assoc, hR2, Matrix.one_mul]
  have hT2' : ∀ M : Mat g ℝ, Bᵀ * (Biᵀ * M) = M := fun M => by
    rw [← Matrix.mul_assoc, hT2, Matrix.one_mul]
  have key : B * W * Bi * (B * P⁻¹ * Bᵀ * (B * W * Bi)ᵀ * (Biᵀ * P * Bi)) =
      B * (W * (P⁻¹ * Wᵀ * P)) * Bi := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc, hR2', hT2']
  rw [key, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hR2, Matrix.one_mul]

theorem WeaklySpecialDomains.C2_of : L1 → L2 → L3 → L9 → TightHullExists → LieTransportOfStructure → S8 → C2a → C2 := by
  intro hL1 hL2 _ _ tightHullExists₂ lieTransportOfStructure₃ hS8 firstComplexityImplication g 𝔩 τ β hT hws
  have hα : toQ β.1 ∈ symplecticGroup (Fin g) ℚ := ((hL2 g).2.1 β).1
  have hτ : τ ∈ siegel g := hT.1.1
  have hact : act β.1 = rationalSiegelAction (toQ β.1) := funext ((hL2 g).1 β.1)
  obtain ⟨𝔩', hCj⟩ := (lieTransportOfStructure₃ g _ hα).1 𝔩
  obtain ⟨-, -, hrest⟩ := (lieTransportOfStructure₃ g _ hα).2.2 𝔩 𝔩' hCj
  obtain ⟨-, hT', -, himg, -⟩ := hrest τ hτ
  have hT'' := hT' hT
  have hws' : ws 𝔩' (rationalSiegelAction (toQ β.1) τ) = ws 𝔩 τ := by rw [← himg, ← hact, hws]
  have h1 : 𝔩 ≤ 𝔩' := ((tightHullExists₂ g 𝔩 τ).2 hT).2.2 𝔩' _ hT''.1 hws'.ge
  have h2 : 𝔩' ≤ 𝔩 := ((tightHullExists₂ g 𝔩' _).2 hT'').2.2 𝔩 τ hT.1 hws'.le
  have hCj' : IsConjugateLieAlgebra (toQ β.1) 𝔩 𝔩 := by rwa [le_antisymm h2 h1] at hCj
  refine ⟨hCj', fun hβ z hz => ?_⟩
  have hττ : τ ∈ ws 𝔩 τ := ⟨hτ, by simp⟩
  have hβτ : act β.1 τ ∈ ws 𝔩 τ := hws ▸ ⟨τ, hττ, rfl⟩
  obtain ⟨D, w, hD, hw⟩ := exists_int_smul z
  have hwc : ∀ A ∈ 𝔩, toR (toQ w) * toR A = toR A * toR (toQ w) := by
    intro A hA
    rw [← toR_mul, ← toR_mul, hw, Matrix.smul_mul, Matrix.mul_smul, hz A hA]
  set Q : Mat g ℝ → ℝ := fun W => (W * ((qf τ)⁻¹ * Wᵀ * qf τ)).trace with hQ
  set f : ℕ → Mat g ℤ := fun n => (β ^ n).1 * w * ((β ^ n)⁻¹).1 with hf
  have horb : ∀ n, (∀ A ∈ 𝔩, toR (toQ (f n)) * toR A = toR A * toR (toQ (f n))) ∧
      Q (toR (toQ (f n))) = Q (toR (toQ w)) := by
    intro n
    induction n with
    | zero => simpa [hf] using hwc
    | succ n ih =>
      have hfs : f (n + 1) = β.1 * f n * (β⁻¹).1 := by
        simp only [hf, pow_succ', _root_.mul_inv_rev, Submonoid.coe_mul, Matrix.mul_assoc]
      have hc := conj_commute hCj' ih.1
      rw [hfs, toR_toQ_mul, toR_toQ_mul]
      exact ⟨hc, (trace_conj hL1 hL2 hS8 hT.1 hβτ hc).trans ih.2⟩
  obtain ⟨a, b, hab, hfab⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := f)
    (t := {w' : Mat g ℤ | Q (toR (toQ w')) ≤ Q (toR (toQ w))}) (fun n => (horb n).2.le)
    (finite_trace_le ((hL1 g).1 τ hτ).2.2.1 _)
  have hcancel : ∀ (c : Sp g) (x y : Mat g ℤ), c.1 * x * (c⁻¹).1 = c.1 * y * (c⁻¹).1 → x = y := by
    intro c x y h
    have := congrArg (fun m => (c⁻¹).1 * m * c.1) h
    simpa only [Matrix.mul_assoc, val_inv_mul_val, Matrix.mul_one, ← Matrix.mul_assoc (c⁻¹).1,
      Matrix.one_mul] using this
  have hfix : (β ^ (b - a)).1 * w * ((β ^ (b - a))⁻¹).1 = w := by
    apply hcancel (β ^ a)
    have hb : β ^ b = β ^ a * β ^ (b - a) := by rw [← pow_add, Nat.add_sub_cancel' hab.le]
    have := hfab.symm
    simp only [hf, hb, _root_.mul_inv_rev, Submonoid.coe_mul] at this
    simpa only [Matrix.mul_assoc] using this
  have hv := conj_pow_mulVec β w (b - a)
  rw [hfix] at hv
  have h1v := firstComplexityImplication (SymplecticIndex g × SymplecticIndex g) _ (fun p => w p.1 p.2) (b - a) (dvd_conj_sub_one β hβ)
    (Nat.sub_pos_of_lt hab) hv
  rw [← pow_one (Matrix.of _), conj_pow_mulVec, pow_one] at h1v
  have hβw : β.1 * w * (β⁻¹).1 = w := by
    ext i j
    exact congrFun h1v (i, j)
  have hβw' : β.1 * w = w * β.1 := by
    calc β.1 * w = β.1 * w * ((β⁻¹).1 * β.1) := by rw [val_inv_mul_val, Matrix.mul_one]
      _ = w * β.1 := by rw [← Matrix.mul_assoc, hβw]
  have hq := congrArg toQ hβw'
  rw [toQ_mul, toQ_mul, hw, Matrix.smul_mul, Matrix.mul_smul] at hq
  exact smul_right_injective _ (by exact_mod_cast hD.ne') hq

end SiegelZilberPink
