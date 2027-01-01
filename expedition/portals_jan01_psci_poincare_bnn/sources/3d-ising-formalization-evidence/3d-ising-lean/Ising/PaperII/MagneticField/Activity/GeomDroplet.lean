import Ising.PaperII.MagneticField.Activity.GeomSlice
import Ising.Shared.MagneticField.Isotropic.GasBasic

/-!
# Stage ExAO, geometry: the droplet inequality and its equality case (field:droplet)

Paper `manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`, tex 4116-4120
(inventory J130): a finite nonempty `S ⊆ ℤ³` of size `s` with projection sizes `P_1, P_2, P_3`
and cut size `b(S)` satisfies `b(S) ≥ 2 (P_1 + P_2 + P_3) ≥ 6 s^{2/3}`, with
`s² ≤ P_1 P_2 P_3`, and equality holds exactly for the translates of the cubes `[0, ℓ)³`.

The inequalities are those of the library (`isoFldG_card_image_le_exits`,
`isoFldG_loomis_whitney`, `isoFldG_amgm`). The equality case is new:

* equality forces equality in the projection inequality, so `S` is the product of its
  coordinate sets `A_0 × A_1 × A_2` (`exAO_product_of_eq`);
* for a product, the exits in the direction `i` are the product of the exits of `A_i` with the
  two other factors (`exAO_exits_pi`), so the equality of the three inequalities forces every
  `A_i` to have a single exit, hence to be an interval, and the three lengths to be equal
  (`exAO_num_eq`, equality in the inequality of arithmetic and geometric means);
* conversely the translates of the cube `[0, ℓ)³` have `6ℓ²` cut edges and `ℓ³` sites.

Final statements: `exAO_droplet` (integer form) and `exAO_droplet_real` (the paper's form with
`s^{2/3}`).
-/

set_option autoImplicit false

namespace Ising3D

/-! ### Arithmetic -/

/-- `(6 n^{2/3})³ = 216 n²`. -/
theorem exAO_six_rpow_cube (n : ℕ) :
    (6 * (n : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = 216 * (n : ℝ) ^ 2 := by
  rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((2 : ℝ) / 3)) 3,
    ← Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num

/-- `6 n^{2/3} ≤ m` iff `216 n² ≤ m³`, for natural numbers. -/
theorem exAO_six_rpow_le_iff (m n : ℕ) :
    6 * (n : ℝ) ^ ((2 : ℝ) / 3) ≤ m ↔ 216 * n ^ 2 ≤ m ^ 3 := by
  have h0 : (0 : ℝ) ≤ 6 * (n : ℝ) ^ ((2 : ℝ) / 3) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  rw [← pow_le_pow_iff_left₀ h0 (Nat.cast_nonneg m) (by norm_num : (3 : ℕ) ≠ 0),
    exAO_six_rpow_cube]
  exact_mod_cast Iff.rfl

/-- `m < 6 n^{2/3}` iff `m³ < 216 n²`, for natural numbers. -/
theorem exAO_lt_six_rpow_iff (m n : ℕ) :
    (m : ℝ) < 6 * (n : ℝ) ^ ((2 : ℝ) / 3) ↔ m ^ 3 < 216 * n ^ 2 := by
  rw [← not_le, exAO_six_rpow_le_iff, not_le]

/-- `m = 6 n^{2/3}` iff `m³ = 216 n²`, for natural numbers. -/
theorem exAO_eq_six_rpow_iff (m n : ℕ) :
    (m : ℝ) = 6 * (n : ℝ) ^ ((2 : ℝ) / 3) ↔ m ^ 3 = 216 * n ^ 2 := by
  have h0 : (0 : ℝ) ≤ 6 * (n : ℝ) ^ ((2 : ℝ) / 3) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  rw [← pow_left_inj₀ (Nat.cast_nonneg m) h0 (by norm_num : (3 : ℕ) ≠ 0), exAO_six_rpow_cube]
  exact_mod_cast Iff.rfl

/-- Equality in the inequality of arithmetic and geometric means for three natural numbers:
if `(a + b + c)³ = 27 a b c`, then `a = b = c`. -/
theorem exAO_amgm_eq (a b c : ℕ) (h : (a + b + c) ^ 3 = 27 * (a * b * c)) : a = b ∧ b = c := by
  have hz : ((a : ℤ) + b + c) ^ 3 = 27 * (a * b * c) := by exact_mod_cast h
  have ha : (0 : ℤ) ≤ a := Int.natCast_nonneg a
  have hb : (0 : ℤ) ≤ b := Int.natCast_nonneg b
  have hc : (0 : ℤ) ≤ c := Int.natCast_nonneg c
  have key : ((a : ℤ) + b + c) * (((a : ℤ) - b) ^ 2 + ((b : ℤ) - c) ^ 2 + ((c : ℤ) - a) ^ 2)
      ≤ 0 := by
    nlinarith [mul_nonneg ha (sq_nonneg ((b : ℤ) - c)), mul_nonneg hb (sq_nonneg ((c : ℤ) - a)),
      mul_nonneg hc (sq_nonneg ((a : ℤ) - b))]
  have hall : ((a : ℤ) - b) ^ 2 + ((b : ℤ) - c) ^ 2 + ((c : ℤ) - a) ^ 2 = 0 := by
    rcases (add_nonneg (add_nonneg ha hb) hc).eq_or_lt with h0 | hpos
    · have ha0 : (a : ℤ) = 0 := by linarith
      have hb0 : (b : ℤ) = 0 := by linarith
      have hc0 : (c : ℤ) = 0 := by linarith
      rw [ha0, hb0, hc0]
      norm_num
    · have hnn : (0 : ℤ) ≤ ((a : ℤ) - b) ^ 2 + ((b : ℤ) - c) ^ 2 + ((c : ℤ) - a) ^ 2 := by
        positivity
      rcases hnn.eq_or_lt with h1 | h1
      · exact h1.symm
      · exact absurd (mul_pos hpos h1) (not_lt.2 key)
  have h1 : ((a : ℤ) - b) ^ 2 = 0 := by
    nlinarith [sq_nonneg ((a : ℤ) - b), sq_nonneg ((b : ℤ) - c), sq_nonneg ((c : ℤ) - a)]
  have h2 : ((b : ℤ) - c) ^ 2 = 0 := by
    nlinarith [sq_nonneg ((a : ℤ) - b), sq_nonneg ((b : ℤ) - c), sq_nonneg ((c : ℤ) - a)]
  have h3 : (a : ℤ) = b := by
    have := pow_eq_zero_iff (two_ne_zero) |>.1 h1
    linarith
  have h4 : (b : ℤ) = c := by
    have := pow_eq_zero_iff (two_ne_zero) |>.1 h2
    linarith
  exact ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩

/-- The arithmetic of the equality case for a product `A_0 × A_1 × A_2` with `x_d = |A_d| ≥ 1`
points and `e_d ≥ 1` exits in the factor `d`: if
`(e_0 x_1 x_2 + x_0 e_1 x_2 + x_0 x_1 e_2)³ = 27 (x_0 x_1 x_2)²`, then every `e_d = 1` and
`x_0 = x_1 = x_2`. -/
theorem exAO_num_eq (x0 x1 x2 e0 e1 e2 : ℕ) (hx0 : 1 ≤ x0) (hx1 : 1 ≤ x1) (hx2 : 1 ≤ x2)
    (he0 : 1 ≤ e0) (he1 : 1 ≤ e1) (he2 : 1 ≤ e2)
    (h : (e0 * x1 * x2 + x0 * e1 * x2 + x0 * x1 * e2) ^ 3 = 27 * (x0 * x1 * x2) ^ 2) :
    (e0 = 1 ∧ e1 = 1 ∧ e2 = 1) ∧ x0 = x1 ∧ x1 = x2 := by
  have hpos : 0 < x1 * x2 * (x0 * x2) * (x0 * x1) := by positivity
  have h1 : 27 * (e0 * e1 * e2 * (x1 * x2 * (x0 * x2) * (x0 * x1))) ≤
      27 * (1 * (x1 * x2 * (x0 * x2) * (x0 * x1))) := by
    calc 27 * (e0 * e1 * e2 * (x1 * x2 * (x0 * x2) * (x0 * x1)))
        = 27 * (e0 * x1 * x2 * (x0 * e1 * x2) * (x0 * x1 * e2)) := by ring
      _ ≤ (e0 * x1 * x2 + x0 * e1 * x2 + x0 * x1 * e2) ^ 3 := isoFldG_amgm _ _ _
      _ = 27 * (x0 * x1 * x2) ^ 2 := h
      _ = 27 * (1 * (x1 * x2 * (x0 * x2) * (x0 * x1))) := by ring
  have h2 : e0 * e1 * e2 ≤ 1 :=
    Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_left h1 (by norm_num)) hpos
  have h12 : 1 ≤ e1 * e2 := Nat.mul_pos he1 he2
  have h01 : 1 ≤ e0 * e1 := Nat.mul_pos he0 he1
  have h02 : 1 ≤ e0 * e2 := Nat.mul_pos he0 he2
  have e0le : e0 ≤ 1 := by nlinarith
  have e1le : e1 ≤ 1 := by nlinarith
  have e2le : e2 ≤ 1 := by nlinarith
  have e0eq : e0 = 1 := le_antisymm e0le he0
  have e1eq : e1 = 1 := le_antisymm e1le he1
  have e2eq : e2 = 1 := le_antisymm e2le he2
  subst e0eq e1eq e2eq
  refine ⟨⟨rfl, rfl, rfl⟩, ?_⟩
  have h3 : (x1 * x2 + x0 * x2 + x0 * x1) ^ 3 = 27 * (x1 * x2 * (x0 * x2) * (x0 * x1)) := by
    calc (x1 * x2 + x0 * x2 + x0 * x1) ^ 3
        = (1 * x1 * x2 + x0 * 1 * x2 + x0 * x1 * 1) ^ 3 := by ring
      _ = 27 * (x0 * x1 * x2) ^ 2 := h
      _ = 27 * (x1 * x2 * (x0 * x2) * (x0 * x1)) := by ring
  obtain ⟨h4, h5⟩ := exAO_amgm_eq _ _ _ h3
  exact ⟨(Nat.eq_of_mul_eq_mul_right hx2 h4).symm, (Nat.eq_of_mul_eq_mul_left hx0 h5).symm⟩

/-! ### Products of three finite sets of integers -/

/-- The coordinates of `v + e_i`. -/
theorem exAO_add_unitVec_apply (v : Site) (i d : Fin 3) :
    (v + unitVec i) d = if d = i then v d + 1 else v d := by
  by_cases h : d = i
  · subst h
    simp [unitVec]
  · simp [unitVec, h]

/-- The exits of a product in the direction `i` are the product of the exits of the factor `i`
with the other factors. -/
theorem exAO_exits_pi (A : Fin 3 → Finset ℤ) (i : Fin 3) :
    lowTG_exits (unitVec i) (Fintype.piFinset A) =
      Fintype.piFinset (Function.update A i (lowTG_exits (1 : ℤ) (A i))) := by
  ext v
  simp only [lowTG_exits, Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨hv, hnot⟩ d
    by_cases hd : d = i
    · subst hd
      rw [Function.update_self, Finset.mem_filter]
      refine ⟨hv d, fun h1 ↦ hnot fun d' ↦ ?_⟩
      rw [exAO_add_unitVec_apply]
      split_ifs with h2
      · subst h2
        exact h1
      · exact hv d'
    · rw [Function.update_of_ne hd]
      exact hv d
  · intro hv
    have hi := hv i
    rw [Function.update_self, Finset.mem_filter] at hi
    refine ⟨fun d ↦ ?_, fun hall ↦ hi.2 ?_⟩
    · by_cases hd : d = i
      · subst hd
        exact hi.1
      · have := hv d
        rwa [Function.update_of_ne hd] at this
    · have := hall i
      simpa only [exAO_add_unitVec_apply, ↓reduceIte] using this

/-- A nonempty finite set of integers has an exit (its largest element). -/
theorem exAO_exits_int_pos (Y : Finset ℤ) (hY : Y.Nonempty) :
    1 ≤ (lowTG_exits (1 : ℤ) Y).card := by
  refine Finset.card_pos.2 ⟨Y.max' hY, Finset.mem_filter.2 ⟨Y.max'_mem hY, fun h ↦ ?_⟩⟩
  have := Y.le_max' _ h
  omega

/-- **The equality case for a product.** If the product `A_0 × A_1 × A_2` of three nonempty
finite sets of integers satisfies `(|∂S|/2)³ = 27 |S|²`, it is a translate of a cube
`[0, ℓ)³`. -/
theorem exAO_cube_of_pi (A : Fin 3 → Finset ℤ) (hA : ∀ d, (A d).Nonempty)
    (h : isoFld_half (Fintype.piFinset A) ^ 3 = 27 * (Fintype.piFinset A).card ^ 2) :
    ∃ (l : ℕ) (a : Site), 1 ≤ l ∧ Fintype.piFinset A = (lowT_cube l).image (· + a) := by
  have hs : (Fintype.piFinset A).card = (A 0).card * (A 1).card * (A 2).card := by
    rw [Fintype.card_piFinset, Fin.prod_univ_three]
  have hE0 : (lowTG_exits (unitVec 0) (Fintype.piFinset A)).card =
      (lowTG_exits (1 : ℤ) (A 0)).card * (A 1).card * (A 2).card := by
    rw [exAO_exits_pi, Fintype.card_piFinset, Fin.prod_univ_three]
    simp [Function.update]
  have hE1 : (lowTG_exits (unitVec 1) (Fintype.piFinset A)).card =
      (A 0).card * (lowTG_exits (1 : ℤ) (A 1)).card * (A 2).card := by
    rw [exAO_exits_pi, Fintype.card_piFinset, Fin.prod_univ_three]
    simp [Function.update]
  have hE2 : (lowTG_exits (unitVec 2) (Fintype.piFinset A)).card =
      (A 0).card * (A 1).card * (lowTG_exits (1 : ℤ) (A 2)).card := by
    rw [exAO_exits_pi, Fintype.card_piFinset, Fin.prod_univ_three]
    simp [Function.update]
  rw [isoFldG_half_eq_exits, hE0, hE1, hE2, hs] at h
  obtain ⟨⟨he0, he1, he2⟩, h01, h12⟩ := exAO_num_eq _ _ _ _ _ _
    (Finset.card_pos.2 (hA 0)) (Finset.card_pos.2 (hA 1)) (Finset.card_pos.2 (hA 2))
    (exAO_exits_int_pos _ (hA 0)) (exAO_exits_int_pos _ (hA 1)) (exAO_exits_int_pos _ (hA 2)) h
  have hx : ∀ d, (A d).card = (A 0).card := by
    intro d
    fin_cases d
    exacts [rfl, h01.symm, (h01.trans h12).symm]
  have he : ∀ d, (lowTG_exits (1 : ℤ) (A d)).card ≤ 1 := by
    intro d
    fin_cases d
    exacts [he0.le, he1.le, he2.le]
  refine ⟨(A 0).card, fun d ↦ (A d).min' (hA d), Finset.card_pos.2 (hA 0), ?_⟩
  ext v
  rw [mem_image_add_iff, isoFldG_mem_cube, Fintype.mem_piFinset]
  refine forall_congr' fun d ↦ ?_
  rw [lowTG_interval_of_exits (A d) (hA d) (he d), Finset.mem_Ico, hx d, Pi.sub_apply]
  omega

/-! ### The equality case -/

/-- The translates of the cube `[0, ℓ)³` are extremal: `(|∂S|/2)³ = 27 |S|²`. -/
theorem exAO_half_cube_image (l : ℕ) (a : Site) :
    isoFld_half ((lowT_cube l).image (· + a)) ^ 3 =
      27 * ((lowT_cube l).image (· + a)).card ^ 2 := by
  rw [isoFldM_half_image_add, isoFld_cube_half,
    Finset.card_image_of_injective _ (add_left_injective a), isoFld_cube_card]
  ring

/-- The cube `[0, ℓ)³` has `6ℓ²` cut edges (paper, tex 870: "boundary `6ℓ²`, volume `ℓ³`";
the volume is `isoFld_cube_card`). -/
theorem exAO_cut_cube (l : ℕ) : exAO_cut (lowT_cube l) = 6 * l ^ 2 := by
  rw [exAO_cut_eq, isoFld_cube_half]
  ring

/-- **Equality case of the isoperimetric inequality of the library.** A nonempty finite
`S ⊆ ℤ³` satisfies `(|∂S|/2)³ = 27 |S|²` iff it is a translate of a cube `[0, ℓ)³`, `ℓ ≥ 1`. -/
theorem exAO_half_eq_iff (S : Finset Site) (hS : S.Nonempty) :
    isoFld_half S ^ 3 = 27 * S.card ^ 2 ↔
      ∃ (l : ℕ) (a : Site), 1 ≤ l ∧ S = (lowT_cube l).image (· + a) := by
  constructor
  · intro h
    have h0 := isoFldG_card_image_le_exits 0 (fun v ↦ (v 1, v 2)) (fun v ↦ by simp [unitVec]) S
    have h1 := isoFldG_card_image_le_exits 1 (fun v ↦ (v 0, v 2)) (fun v ↦ by simp [unitVec]) S
    have h2 := isoFldG_card_image_le_exits 2 (fun v ↦ (v 0, v 1)) (fun v ↦ by simp [unitVec]) S
    have hLW : (S.image fun v ↦ (v 1, v 2)).card * (S.image fun v ↦ (v 0, v 2)).card *
        (S.image fun v ↦ (v 0, v 1)).card ≤ S.card ^ 2 := by
      have h27 : 27 * ((S.image fun v ↦ (v 1, v 2)).card * (S.image fun v ↦ (v 0, v 2)).card *
          (S.image fun v ↦ (v 0, v 1)).card) ≤ 27 * S.card ^ 2 := by
        calc 27 * ((S.image fun v ↦ (v 1, v 2)).card * (S.image fun v ↦ (v 0, v 2)).card *
              (S.image fun v ↦ (v 0, v 1)).card)
            ≤ 27 * ((lowTG_exits (unitVec 0) S).card * (lowTG_exits (unitVec 1) S).card *
              (lowTG_exits (unitVec 2) S).card) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2)
          _ ≤ ((lowTG_exits (unitVec 0) S).card + (lowTG_exits (unitVec 1) S).card +
              (lowTG_exits (unitVec 2) S).card) ^ 3 := isoFldG_amgm _ _ _
          _ = 27 * S.card ^ 2 := by rw [← isoFldG_half_eq_exits, h]
      exact Nat.le_of_mul_le_mul_left h27 (by norm_num)
    have hprod := exAO_product_of_eq S hLW
    have hSA : S = Fintype.piFinset fun d : Fin 3 ↦ S.image fun w ↦ w d := by
      ext v
      rw [Fintype.mem_piFinset]
      exact hprod v
    have h' : isoFld_half (Fintype.piFinset fun d : Fin 3 ↦ S.image fun w ↦ w d) ^ 3 =
        27 * (Fintype.piFinset fun d : Fin 3 ↦ S.image fun w ↦ w d).card ^ 2 := by
      rw [← hSA]
      exact h
    obtain ⟨l, a, hl, hEq⟩ := exAO_cube_of_pi _ (fun d ↦ hS.image _) h'
    exact ⟨l, a, hl, hSA.trans hEq⟩
  · rintro ⟨l, a, -, rfl⟩
    exact exAO_half_cube_image l a

/-! ### The droplet inequality -/

/-- **The droplet inequality (field:droplet)**, paper tex 4116-4120, inventory J130. For every
nonempty finite set `S ⊆ ℤ³` of `s = |S|` sites, with cut size `b(S) = exAO_cut S` (the number
of nearest-neighbour bonds with exactly one end in `S`) and coordinate projections of sizes
`P_i = exAO_P i S`:

* `b(S) ≥ 2 (P_1 + P_2 + P_3)` (two cut edges in each occupied coordinate fibre);
* `2 (P_1 + P_2 + P_3) ≥ 6 s^{2/3}`, in the form `216 s² ≤ (2 (P_1 + P_2 + P_3))³`;
* `s² ≤ P_1 P_2 P_3` (the discrete projection inequality);
* `b(S) ≥ 6 s^{2/3}`, in the form `216 s² ≤ b(S)³`;
* equality `b(S) = 6 s^{2/3}`, that is `b(S)³ = 216 s²`, holds iff `S` is a translate of a
  cube `[0, ℓ)³` of integer side `ℓ ≥ 1`.

The form with the real number `s^{2/3}` is `exAO_droplet_real`. -/
theorem exAO_droplet (S : Finset Site) (hS : S.Nonempty) :
    2 * (exAO_P 0 S + exAO_P 1 S + exAO_P 2 S) ≤ exAO_cut S ∧
    216 * S.card ^ 2 ≤ (2 * (exAO_P 0 S + exAO_P 1 S + exAO_P 2 S)) ^ 3 ∧
    S.card ^ 2 ≤ exAO_P 0 S * exAO_P 1 S * exAO_P 2 S ∧
    216 * S.card ^ 2 ≤ exAO_cut S ^ 3 ∧
    (exAO_cut S ^ 3 = 216 * S.card ^ 2 ↔
      ∃ (l : ℕ) (a : Site), 1 ≤ l ∧ S = (lowT_cube l).image (· + a)) := by
  have hLW : S.card ^ 2 ≤ exAO_P 0 S * exAO_P 1 S * exAO_P 2 S := by
    rw [exAO_P_zero, exAO_P_one, exAO_P_two]
    exact isoFldG_loomis_whitney S
  have h1 : 2 * (exAO_P 0 S + exAO_P 1 S + exAO_P 2 S) ≤ exAO_cut S := by
    rw [exAO_cut_eq_exits]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add (exAO_P_le_exits 0 S)
      (exAO_P_le_exits 1 S)) (exAO_P_le_exits 2 S))
  have h2 : 216 * S.card ^ 2 ≤ (2 * (exAO_P 0 S + exAO_P 1 S + exAO_P 2 S)) ^ 3 := by
    calc 216 * S.card ^ 2 ≤ 216 * (exAO_P 0 S * exAO_P 1 S * exAO_P 2 S) :=
          Nat.mul_le_mul_left _ hLW
      _ = 8 * (27 * (exAO_P 0 S * exAO_P 1 S * exAO_P 2 S)) := by ring
      _ ≤ 8 * (exAO_P 0 S + exAO_P 1 S + exAO_P 2 S) ^ 3 :=
          Nat.mul_le_mul_left _ (isoFldG_amgm _ _ _)
      _ = (2 * (exAO_P 0 S + exAO_P 1 S + exAO_P 2 S)) ^ 3 := by ring
  refine ⟨h1, h2, hLW, h2.trans (Nat.pow_le_pow_left h1 3), ?_⟩
  rw [← exAO_half_eq_iff S hS, exAO_cut_eq]
  constructor
  · intro h
    rw [mul_pow] at h
    omega
  · intro h
    rw [mul_pow, h]
    ring

/-- **The droplet inequality in the paper's form** (field:droplet), tex 4116-4120, inventory
J130: for a nonempty finite `S ⊆ ℤ³` with `s = |S|`,
`b(S) ≥ 2 (P_1 + P_2 + P_3) ≥ 6 s^{2/3}`, and `b(S) = 6 s^{2/3}` iff `S` is a translate of a
cube `[0, ℓ)³` of integer side `ℓ ≥ 1`. -/
theorem exAO_droplet_real (S : Finset Site) (hS : S.Nonempty) :
    (2 * (exAO_P 0 S + exAO_P 1 S + exAO_P 2 S : ℕ) : ℝ) ≤ exAO_cut S ∧
    6 * (S.card : ℝ) ^ ((2 : ℝ) / 3) ≤ (2 * (exAO_P 0 S + exAO_P 1 S + exAO_P 2 S : ℕ) : ℝ) ∧
    ((exAO_cut S : ℝ) = 6 * (S.card : ℝ) ^ ((2 : ℝ) / 3) ↔
      ∃ (l : ℕ) (a : Site), 1 ≤ l ∧ S = (lowT_cube l).image (· + a)) := by
  obtain ⟨h1, h2, -, -, h5⟩ := exAO_droplet S hS
  refine ⟨by exact_mod_cast h1, ?_, by rw [exAO_eq_six_rpow_iff, h5]⟩
  have := (exAO_six_rpow_le_iff (2 * (exAO_P 0 S + exAO_P 1 S + exAO_P 2 S)) S.card).2 h2
  exact_mod_cast this

end Ising3D
