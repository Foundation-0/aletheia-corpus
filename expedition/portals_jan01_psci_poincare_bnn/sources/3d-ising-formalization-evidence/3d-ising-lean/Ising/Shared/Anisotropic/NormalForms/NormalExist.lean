import Ising.Shared.Anisotropic.NormalForms.NormalStep

/-!
# Existence of the resonant normal form (Lemma `aniso:normal`)

Let `ζ` be a primitive `r`-th root of unity, `(Ω, 𝔅)` a transverse grid and `N = 2m`,
`m = 2r - 1`. The normal form is built by induction over the degree, as in the manuscript:
a list of generators `S_d, …, S_1` defines the gauge `A = exp S_d ⋯ exp S_1`, its approximate
inverse `exp(-S_1) ⋯ exp(-S_d)` and

`U = D⁻¹ A D exp(W₀) A⁻¹ = exp(D⁻¹ S_d D) ⋯ exp(D⁻¹ S_1 D) exp W₀ exp(-S_1) ⋯ exp(-S_d)`

(`combAN_U`). The invariant at stage `d` (`combAN_Stage`) is `U ≡ exp W` modulo degree `> d`,
where `W` and all generators are local, have connected support and no constant term, are regular
at `ζ`, and `W` only has resonant entries. The degree-`(d + 1)` part `Y` of `U - exp W` is local
and regular, and it has connected support by the cluster property
(`combAN_coeff_eq_of_not_connected`); its resonant part is added to `W` and the homological
solution of its non-resonant part is the next generator (`combAN_step`). At stage `N`, `A` is
inverted exactly (its determinant has constant term `1`) and `A (D exp W₀) A⁻¹ ≡ D exp W`.
-/

open Finset
open scoped Matrix

namespace Ising3D

variable {Ω : Finset Site}

/-! ### Generators -/

/-- Rescaling preserves orders. -/
theorem combAN_ord_scale {j : ℕ} {N : combA_Mat Ω} (h : combAN_Ord j N) (g : ℤ → RatFunc ℚ) :
    combAN_Ord j (combAN_scale g N) :=
  fun S' S μ hμ ↦ by rw [combAN_coeff_scale, h S' S μ hμ, mul_zero]

/-- The conjugate of a generator is a generator. -/
theorem combAN_gen_conj {𝔅 : Finset Bond} {S : combA_Mat Ω} (h : combAN_Gen 𝔅 S) :
    combAN_Gen 𝔅 (combAN_conj S) := by
  rw [combAN_conj_eq_scale]
  exact ⟨combAN_loc_scale h.1 _, combAN_conn_scale h.2.1 _, combAN_ord_scale h.2.2 _⟩

/-- The negative of a generator is a generator. -/
theorem combAN_gen_neg {𝔅 : Finset Bond} {S : combA_Mat Ω} (h : combAN_Gen 𝔅 S) :
    combAN_Gen 𝔅 (-S) :=
  ⟨combAN_loc_neg h.1, combAN_conn_neg h.2.1, combAN_ord_neg h.2.2⟩

/-- `W₀` is a generator. -/
theorem combAN_gen_W0 (Ω : Finset Site) (𝔅 : Finset Bond) : combAN_Gen 𝔅 (combA_W0 Ω 𝔅) :=
  ⟨combAN_loc_W0 Ω 𝔅, combAN_conn_W0 Ω 𝔅,
    combAN_ord_one_of_noConst (combAN_noConst_W0 Ω 𝔅)⟩

/-- The conjugate of a regular matrix is regular at `ζ ≠ 0`. -/
theorem combAN_reg_conj {ζ : ℂ} (hζ : ζ ≠ 0) {S : combA_Mat Ω} (h : combAN_Reg ζ S) :
    combAN_Reg ζ (combAN_conj S) := by
  rw [combAN_conj_eq_scale]
  exact combAN_reg_scale h fun δ ↦ (combAN_zpow_regAt hζ δ).1

/-- Products of exponentials of local matrices are local. -/
theorem combAN_loc_prodExp {𝔅 : Finset Bond} (h𝔅 : 𝔅 ⊆ bonds Ω) (N : ℕ)
    {L : List (combA_Mat Ω)} (h : ∀ X ∈ L, combAN_Loc 𝔅 X) :
    combAN_Loc 𝔅 (combAN_prodExp N L) := by
  induction L with
  | nil => exact combAN_loc_one 𝔅
  | cons X L ih =>
    rw [combAN_prodExp_cons]
    exact combAN_loc_mul h𝔅 (combAN_loc_expTrunc h𝔅 (h X (List.mem_cons_self ..)) N)
      (ih fun Y hY ↦ h Y (List.mem_cons_of_mem X hY))

/-- Products of exponentials of regular matrices are regular. -/
theorem combAN_reg_prodExp {ζ : ℂ} (N : ℕ) {L : List (combA_Mat Ω)}
    (h : ∀ X ∈ L, combAN_Reg ζ X) : combAN_Reg ζ (combAN_prodExp N L) := by
  induction L with
  | nil => exact combAN_reg_one ζ
  | cons X L ih =>
    rw [combAN_prodExp_cons]
    exact combAN_reg_mul (combAN_reg_expTrunc (h X (List.mem_cons_self ..)) N)
      (ih fun Y hY ↦ h Y (List.mem_cons_of_mem X hY))

/-! ### The conjugated transfer matrix -/

/-- `U = exp(D⁻¹ S_d D) ⋯ exp(D⁻¹ S_1 D) exp W₀ exp(-S_1) ⋯ exp(-S_d)` for the generators
`gs = [S_d, …, S_1]`. -/
noncomputable def combAN_U (Ω : Finset Site) (𝔅 : Finset Bond) (N : ℕ)
    (gs : List (combA_Mat Ω)) : combA_Mat Ω :=
  combAN_prodExp N (gs.map combAN_conj ++ combA_W0 Ω 𝔅 :: gs.reverse.map Neg.neg)

/-- A product of one exponential. -/
theorem combAN_prodExp_singleton (N : ℕ) (X : combA_Mat Ω) :
    combAN_prodExp N [X] = combA_expTrunc X N := by
  rw [combAN_prodExp_cons, combAN_prodExp_nil, Matrix.mul_one]

/-- Adding a generator. -/
theorem combAN_U_cons (Ω : Finset Site) (𝔅 : Finset Bond) (N : ℕ) (S : combA_Mat Ω)
    (gs : List (combA_Mat Ω)) : combAN_U Ω 𝔅 N (S :: gs) =
      combA_expTrunc (combAN_conj S) N * combAN_U Ω 𝔅 N gs * combA_expTrunc (-S) N := by
  simp only [combAN_U, List.map_cons, List.reverse_cons, List.map_append, List.map_nil]
  rw [show (combAN_conj S :: gs.map combAN_conj) ++ combA_W0 Ω 𝔅 ::
      (gs.reverse.map Neg.neg ++ [-S]) = combAN_conj S :: ((gs.map combAN_conj ++
        combA_W0 Ω 𝔅 :: gs.reverse.map Neg.neg) ++ [-S]) by simp, combAN_prodExp_cons,
    combAN_prodExp_append, combAN_prodExp_singleton, Matrix.mul_assoc]

/-- `D U = A (D exp W₀) A⁻¹` with `A = ∏ exp S_i` and the approximate inverse
`∏ exp(-S_i)`. -/
theorem combAN_D_mul_U (Ω : Finset Site) (𝔅 : Finset Bond) (N : ℕ)
    (gs : List (combA_Mat Ω)) : combA_diagD Ω * combAN_U Ω 𝔅 N gs =
      combAN_prodExp N gs * (combA_diagD Ω * combA_expTrunc (combA_W0 Ω 𝔅) N) *
        combAN_prodExp N (gs.reverse.map Neg.neg) := by
  rw [combAN_U, combAN_prodExp_append, combAN_prodExp_cons, ← combAN_conj_prodExp, combAN_conj]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (combA_diagD Ω) (combAN_diagDinv Ω), combAN_D_mul_Dinv, Matrix.one_mul]

/-- The membership in the list of factors of `U`. -/
theorem combAN_mem_U_list {𝔅 : Finset Bond} {gs : List (combA_Mat Ω)} {X : combA_Mat Ω}
    (h : X ∈ gs.map combAN_conj ++ combA_W0 Ω 𝔅 :: gs.reverse.map Neg.neg) :
    (∃ S ∈ gs, X = combAN_conj S) ∨ X = combA_W0 Ω 𝔅 ∨ ∃ S ∈ gs, X = -S := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨S, hS, rfl⟩ := List.mem_map.mp h
    exact Or.inl ⟨S, hS, rfl⟩
  · rcases List.mem_cons.mp h with h | h
    · exact Or.inr (Or.inl h)
    · obtain ⟨S, hS, rfl⟩ := List.mem_map.mp h
      exact Or.inr (Or.inr ⟨S, List.mem_reverse.mp hS, rfl⟩)

/-! ### The stages of the construction -/

/-- Stage `d` of the construction: the generators `gs` and the exponent `W` are local, have
connected support, no constant term and are regular at `ζ`; `W` only has resonant entries; and
`U ≡ exp W` modulo degree `> d`. -/
def combAN_Stage (ζ : ℂ) (r : ℕ) (Ω : Finset Site) (𝔅 : Finset Bond) (N d : ℕ)
    (gs : List (combA_Mat Ω)) (W : combA_Mat Ω) : Prop :=
  (∀ S ∈ gs, combAN_Gen 𝔅 S ∧ combAN_Reg ζ S) ∧ combAN_Gen 𝔅 W ∧ combAN_Reg ζ W ∧
    (∀ S' S ν, MvPowerSeries.coeff ν (W S' S) ≠ 0 → combAN_Res r S' S) ∧
    combA_EqModDeg d (combAN_U Ω 𝔅 N gs) (combA_expTrunc W N)

/-- The factors of `U` are generators. -/
theorem combAN_gen_U_list {ζ : ℂ} {r : ℕ} {𝔅 : Finset Bond} {N d : ℕ}
    {gs : List (combA_Mat Ω)} {W : combA_Mat Ω} (h : combAN_Stage ζ r Ω 𝔅 N d gs W) :
    ∀ X ∈ gs.map combAN_conj ++ combA_W0 Ω 𝔅 :: gs.reverse.map Neg.neg, combAN_Gen 𝔅 X := by
  intro X hX
  rcases combAN_mem_U_list hX with ⟨S, hS, rfl⟩ | rfl | ⟨S, hS, rfl⟩
  · exact combAN_gen_conj (h.1 S hS).1
  · exact combAN_gen_W0 Ω 𝔅
  · exact combAN_gen_neg (h.1 S hS).1

/-- The factors of `U` are regular. -/
theorem combAN_reg_U_list {ζ : ℂ} (hζ : ζ ≠ 0) {r : ℕ} {𝔅 : Finset Bond} {N d : ℕ}
    {gs : List (combA_Mat Ω)} {W : combA_Mat Ω} (h : combAN_Stage ζ r Ω 𝔅 N d gs W) :
    ∀ X ∈ gs.map combAN_conj ++ combA_W0 Ω 𝔅 :: gs.reverse.map Neg.neg, combAN_Reg ζ X := by
  intro X hX
  rcases combAN_mem_U_list hX with ⟨S, hS, rfl⟩ | rfl | ⟨S, hS, rfl⟩
  · exact combAN_reg_conj hζ (h.1 S hS).2
  · exact combAN_reg_W0 ζ Ω 𝔅
  · exact combAN_reg_neg (h.1 S hS).2

/-- Stage `0`: no generator and `W = 0`. -/
theorem combAN_stage_zero (ζ : ℂ) (r : ℕ) (Ω : Finset Site) (𝔅 : Finset Bond) (N : ℕ) :
    combAN_Stage ζ r Ω 𝔅 N 0 [] 0 := by
  refine ⟨fun S hS ↦ absurd hS (List.not_mem_nil), ⟨combAN_loc_zero 𝔅, fun S' S ν hν ↦ ?_,
    combAN_ord_zero 1⟩, fun S' S ν ↦ ?_, fun S' S ν hν ↦ ?_, fun S' S μ hμ ↦ ?_⟩
  · simp at hν
  · simp only [Matrix.zero_apply, map_zero]
    exact Subring.zero_mem _
  · simp at hν
  · have hμ0 : μ = 0 := (Finsupp.degree_eq_zero_iff μ).mp (by omega)
    subst hμ0
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply, combAN_U, List.map_nil, List.nil_append,
      List.reverse_nil, List.map_nil, combAN_prodExp_cons, combAN_prodExp_nil, Matrix.mul_one,
      combAN_constantCoeff_expTrunc (combAN_noConst_W0 Ω 𝔅),
      combAN_constantCoeff_expTrunc (fun _ _ ↦ by simp)]

/-- **The inductive step**: stage `d` gives stage `d + 1` for `d < N`. -/
theorem combAN_stage_succ {ζ : ℂ} {r : ℕ} (hr : 1 ≤ r) (hζ : IsPrimitiveRoot ζ r)
    {𝔅 : Finset Bond} (h𝔅 : 𝔅 ⊆ bonds Ω) {N d : ℕ} (hd : d + 1 ≤ N)
    {gs : List (combA_Mat Ω)} {W : combA_Mat Ω} (h : combAN_Stage ζ r Ω 𝔅 N d gs W) :
    ∃ gs' W', combAN_Stage ζ r Ω 𝔅 N (d + 1) gs' W' := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  obtain ⟨hgs, hWg, hWr, hWres, hEq⟩ := h
  set V := combAN_U Ω 𝔅 N gs - combA_expTrunc W N with hV
  have hVo : combAN_Ord (d + 1) V := combAN_eqModDeg_iff_ord.mp hEq
  set Y := combAN_hom (d + 1) V with hY
  have hVloc : combAN_Loc 𝔅 V :=
    combAN_loc_sub (combAN_loc_prodExp h𝔅 N fun X hX ↦ (combAN_gen_U_list
      ⟨hgs, hWg, hWr, hWres, hEq⟩ X hX).1) (combAN_loc_expTrunc h𝔅 hWg.1 N)
  have hVreg : combAN_Reg ζ V :=
    combAN_reg_sub (combAN_reg_prodExp N (combAN_reg_U_list hζ0 ⟨hgs, hWg, hWr, hWres, hEq⟩))
      (combAN_reg_expTrunc hWr N)
  have hYloc : combAN_Loc 𝔅 Y := combAN_loc_hom hVloc (d + 1)
  have hYreg : combAN_Reg ζ Y := combAN_reg_hom hVreg (d + 1)
  have hYord : combAN_Ord (d + 1) Y := combAN_ord_hom (d + 1) V
  -- connectedness of the new terms
  have hYconn : combAN_Conn Y := by
    intro S' S ν hν
    rw [hY, combAN_coeff_hom] at hν
    split_ifs at hν with hdeg
    · by_contra hc
      have hW1 : ∀ X ∈ [W], combAN_Gen 𝔅 X := fun X hX ↦ by
        rw [List.mem_singleton.mp hX]
        exact hWg
      have hEq' : combA_EqModDeg d (combAN_prodExp N
          (gs.map combAN_conj ++ combA_W0 Ω 𝔅 :: gs.reverse.map Neg.neg))
          (combAN_prodExp N [W]) := by
        rw [combAN_prodExp_cons, combAN_prodExp_nil, Matrix.mul_one]
        exact hEq
      have e := combAN_coeff_eq_of_not_connected h𝔅 hd
        (combAN_gen_U_list ⟨hgs, hWg, hWr, hWres, hEq⟩) hW1 hEq' hdeg hc S' S
      rw [combAN_prodExp_cons, combAN_prodExp_nil, Matrix.mul_one] at e
      apply hν
      rw [hV, Matrix.sub_apply, map_sub]
      exact sub_eq_zero.mpr e
    · exact absurd rfl hν
  set Z := combAN_resProj r Y with hZ
  set S := combAN_homSolve r Y with hS
  have hSgen : combAN_Gen 𝔅 S :=
    ⟨combAN_loc_scale hYloc _, combAN_conn_scale hYconn _,
      combAN_ord_mono (by omega) (combAN_ord_scale hYord _)⟩
  have hSreg : combAN_Reg ζ S := combAN_reg_scale hYreg (combAN_homGain_mem_regAt hr hζ)
  have hZgen : combAN_Gen 𝔅 Z :=
    ⟨combAN_loc_scale hYloc _, combAN_conn_scale hYconn _,
      combAN_ord_mono (by omega) (combAN_ord_scale hYord _)⟩
  have hZreg : combAN_Reg ζ Z := combAN_reg_scale hYreg fun δ ↦ by
    split_ifs
    · exact Subring.one_mem _
    · exact Subring.zero_mem _
  refine ⟨S :: gs, W + Z, ⟨?_, ⟨combAN_loc_add hWg.1 hZgen.1, combAN_conn_add hWg.2.1 hZgen.2.1,
    combAN_ord_add hWg.2.2 hZgen.2.2⟩, combAN_reg_add hWr hZreg, ?_, ?_⟩⟩
  · intro X hX
    rcases List.mem_cons.mp hX with rfl | hX
    · exact ⟨hSgen, hSreg⟩
    · exact hgs X hX
  · intro S' S'' ν hν
    rw [Matrix.add_apply, map_add] at hν
    by_cases h0 : MvPowerSeries.coeff ν (W S' S'') = 0
    · rw [h0, zero_add] at hν
      exact combAN_resProj_res r Y S' S'' ν hν
    · exact hWres S' S'' ν h0
  · rw [combAN_U_cons]
    have hS' : combAN_Ord (d + 1) (combAN_conj S) := by
      rw [combAN_conj_eq_scale]
      exact combAN_ord_scale (combAN_ord_scale hYord _) _
    exact combAN_step hd hWg.2.2 (combAN_ord_scale hYord _) (combAN_ord_scale hYord _) hS'
      hYord (combAN_ord_sub_hom hVo) (combAN_homological hr hζ Y)

/-- All stages up to `N` exist. -/
theorem combAN_stage_exists {ζ : ℂ} {r : ℕ} (hr : 1 ≤ r) (hζ : IsPrimitiveRoot ζ r)
    {𝔅 : Finset Bond} (h𝔅 : 𝔅 ⊆ bonds Ω) (N : ℕ) :
    ∀ d ≤ N, ∃ gs W, combAN_Stage ζ r Ω 𝔅 N d gs W := by
  intro d
  induction d with
  | zero => exact fun _ ↦ ⟨[], 0, combAN_stage_zero ζ r Ω 𝔅 N⟩
  | succ d ih =>
    intro hd
    obtain ⟨gs, W, h⟩ := ih (by omega)
    exact combAN_stage_succ hr hζ h𝔅 hd h

/-! ### The exact inverse and the final identity -/

/-- `∏ exp S_i ∏ exp(-S_i) ≡ 1` modulo degree `> j`, `j ≤ N`. -/
theorem combAN_prodExp_mul_inv {j N : ℕ} (hjN : j ≤ N) {gs : List (combA_Mat Ω)}
    (h : ∀ S ∈ gs, combAN_Ord 1 S) :
    (combAN_prodExp N gs * combAN_prodExp N (gs.reverse.map Neg.neg)).map (combAN_degMk j) =
      1 := by
  induction gs with
  | nil => simp [combAN_prodExp_nil, Matrix.map_one]
  | cons S gs ih =>
    have hS := h S (List.mem_cons_self ..)
    rw [List.reverse_cons, List.map_append, combAN_prodExp_append, List.map_cons, List.map_nil,
      combAN_prodExp_singleton, combAN_prodExp_cons]
    have e : combA_expTrunc S N * combAN_prodExp N gs *
        (combAN_prodExp N (gs.reverse.map Neg.neg) * combA_expTrunc (-S) N) =
        combA_expTrunc S N * (combAN_prodExp N gs * combAN_prodExp N (gs.reverse.map Neg.neg)) *
          combA_expTrunc (-S) N := by
      simp only [Matrix.mul_assoc]
    rw [e, Matrix.map_mul, Matrix.map_mul, ih fun T hT ↦ h T (List.mem_cons_of_mem S hT),
      Matrix.mul_one, combAN_map_expTrunc hjN hS, combAN_map_expTrunc hjN (combAN_ord_neg hS),
      Matrix.map_neg _ (map_neg _), IsNilpotent.exp_mul_exp_neg_self (combAN_isNilpotent_map hS)]

/-- **Resonant normal form (Lemma `aniso:normal`).** -/
theorem combAN_resonant_normal_form {ζ : ℂ} {r : ℕ} (hr : 2 ≤ r) (hζ : IsPrimitiveRoot ζ r)
    (Ω : Finset Site) (𝔅 : Finset Bond) (h𝔅 : 𝔅 ⊆ bonds Ω) :
    ∃ A B W : combA_Mat Ω, combA_IsNormalForm ζ r Ω 𝔅 A B W := by
  classical
  set N := 2 * (2 * r - 1) with hN
  obtain ⟨gs, W, hgs, hWg, hWr, hWres, hEq⟩ := combAN_stage_exists (by omega) hζ h𝔅 N N le_rfl
  set A := combAN_prodExp N gs with hA
  set Ainv := combAN_prodExp N (gs.reverse.map Neg.neg) with hAinv
  have hAc : ∀ S' S, MvPowerSeries.constantCoeff (A S' S) = if S' = S then 1 else 0 := by
    intro S' S
    have := combAN_ord_prodExp_sub_one N (L := gs) (fun X hX ↦ (hgs X hX).1.2.2) S' S 0
      (by rw [map_zero]; omega)
    rw [Matrix.sub_apply, map_sub, sub_eq_zero, MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply, Matrix.one_apply] at this
    rw [this]
    split_ifs <;> simp
  have hdet : IsUnit A.det := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, RingHom.map_det]
    have h1 : (MvPowerSeries.constantCoeff).mapMatrix A = 1 := by
      ext S' S
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, hAc, Matrix.one_apply]
    rw [h1, Matrix.det_one]
    exact isUnit_one
  have hAB : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  have hBA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
  refine ⟨A, A⁻¹, W, hAB, hBA, hAc, combAN_reg_prodExp N fun X hX ↦ (hgs X hX).2,
    ⟨hWr, fun S' S ↦ ?_, hWg.1.grading, hWres, hWg.2.1, hWg.1.localized⟩, ?_⟩
  · rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact hWg.2.2 S' S 0 (by rw [map_zero]; omega)
  · -- the final identity in the quotient modulo degree `> N`
    rw [combAN_eqModDeg_iff]
    have hinv : (A * Ainv).map (combAN_degMk N) = 1 :=
      combAN_prodExp_mul_inv le_rfl fun X hX ↦ (hgs X hX).1.2.2
    have hB : A⁻¹.map (combAN_degMk N) = Ainv.map (combAN_degMk N) := by
      calc A⁻¹.map (combAN_degMk N) = (A⁻¹ * (A * Ainv)).map (combAN_degMk N) := by
            rw [Matrix.map_mul, hinv, Matrix.mul_one]
        _ = Ainv.map (combAN_degMk N) := by rw [← Matrix.mul_assoc, hBA, Matrix.one_mul]
    have hU := (combAN_eqModDeg_iff.mp hEq)
    rw [Matrix.map_mul, hB, ← Matrix.map_mul, ← combAN_D_mul_U, Matrix.map_mul, hU,
      ← Matrix.map_mul]

end Ising3D
