import Ising.PaperII.Cubic.BoundaryRecursion.Graph
import Ising.PaperII.Cubic.BoundaryRecursion.Cut
import Ising.PaperII.Cubic.FiniteGraphs.Bridge

/-!
# Real cube polynomials: dyadic increments and tiling bounds (stage AD)

`manuscript/cubic_ising_ams.tex`, Section 4 (tex 637-675, 723-755), for `t ∈ [0, 1]³`:

* `cubAD_P_eq_htPolynomial`, `cubAD_N_empty`: `P^□_L` is the library's `htPolynomial` of the
  cube, and `N_L(∅) = P^□_L`;
* `cubAD_one_le_P`, `cubAD_A_nonneg`, `cubAD_A_le`: `P^□_L(t) ≥ 1` (all denominators are
  positive, tex 647), `0 ≤ A(t) ≤ 3 log 2`;
* `cubAD_Q_bounds`, `cubAD_f_double_sub`, `cubAD_increment`: Lemma 4.1 (`bulk:increment`),
  `1 ≤ Q_L ≤ ∏_i (1 + t_i)^{4L²}` and `0 ≤ f_{2L} - f_L ≤ A(t)/(2L)`;
* `cubAD_log_P_tiling`: for `1 ≤ L ≤ N`, `q = ⌊N/L⌋`,
  `q³ log P^□_L ≤ log P^□_N ≤ q³ log P^□_L + D(N, L) A(t)`,
  `D(N, L) = N²(N - 1) - q³ L²(L - 1)` (tex 725-738);
* `cubAD_f_nonneg_le`, `cubAD_f_sandwich`: `0 ≤ f_L ≤ A(t)` and the explicit two-sided bound
  `f_L - 3L A/N ≤ f_N ≤ f_L + A/L + 3L A/N` for `1 ≤ L ≤ N`, a quantitative form of
  tex 739-755.

The helpers `cubAD_re_*` evaluate directional polynomials at the edge weights `x_e = t_{dir e}`,
specialise the repeated edge-addition bounds of `CubADGraph.lean` to them, and isolate the
elementary inequality `N³ - r³ ≤ 3 L N²` for `N - L ≤ r ≤ N`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset

/-! ### Helpers -/

/-- A point of `[0, 1]³` has all coordinates in `[0, 1]`. -/
theorem cubAD_re_coord {t : Fin 3 → ℝ} (ht : t ∈ Set.Icc (0 : Fin 3 → ℝ) 1) (i : Fin 3) :
    0 ≤ t i ∧ t i ≤ 1 :=
  ⟨ht.1 i, ht.2 i⟩

/-- The even-subgraph polynomial of the empty edge set is `1`. -/
theorem cubAD_re_P_empty : cubAA_P (∅ : Finset (Sym2 Site)) = 1 := by
  rw [cubAA_P, Finset.powerset_empty, Finset.filter_singleton]
  simp only [cubAA_bdry_empty, ↓reduceIte, Finset.sum_singleton, Finset.prod_empty]

/-- `P^□_1 = 1`: the cube `C_1` has no edges. -/
theorem cubAD_re_P_one : cubAD_P 1 = 1 := by
  rw [cubAD_P, cubAD_latticeEdges_cube_one, cubAD_re_P_empty, map_one]

/-- Repeated edge addition with directional weights `x_e = t_{dir e}`, `t ∈ [0, 1]³`: for disjoint
sets `E`, `D` of lattice edges of a box `Λ`, `P_E(t) ≤ P_{E ∪ D}(t)` and
`P_{E ∪ D}(t) ≤ P_E(t) ∏_i (1 + t_i)^{#{e ∈ D : dir e = i}}`. -/
theorem cubAD_re_union_bounds {E D : Finset (Sym2 Site)} (hED : Disjoint E D) (Λ : Finset Site)
    (hsub : E ∪ D ⊆ latticeEdges Λ) {t : Fin 3 → ℝ} (ht : t ∈ Set.Icc (0 : Fin 3 → ℝ) 1) :
    MvPolynomial.aeval t (MvPolynomial.rename cubAA_dir (cubAA_P E)) ≤
        MvPolynomial.aeval t (MvPolynomial.rename cubAA_dir (cubAA_P (E ∪ D))) ∧
      MvPolynomial.aeval t (MvPolynomial.rename cubAA_dir (cubAA_P (E ∪ D))) ≤
        MvPolynomial.aeval t (MvPolynomial.rename cubAA_dir (cubAA_P E)) *
          ∏ i, (1 + t i) ^ (D.filter fun e ↦ cubAA_dir e = i).card := by
  simp only [MvPolynomial.aeval_rename]
  rw [← cubAD_prod_dir D cubAA_dir t]
  exact cubAD_aeval_P_union_bounds hED (fun e he ↦ (latticeEdges_valid Λ e (hsub he)).1)
    (t ∘ cubAA_dir) fun e _ ↦ cubAD_re_coord ht (cubAA_dir e)

/-- For `t ∈ [0, 1]³`, `P^□_L(t) > 0`. -/
theorem cubAD_re_P_pos (L : ℕ) {t : Fin 3 → ℝ} (ht : t ∈ Set.Icc (0 : Fin 3 → ℝ) 1) :
    0 < MvPolynomial.aeval t (cubAD_P L) := by
  rw [cubAD_P, MvPolynomial.aeval_rename]
  exact zero_lt_one.trans_le
    (cubAA_one_le_aeval_P _ _ fun e _ ↦ (cubAD_re_coord ht (cubAA_dir e)).1)

/-- For `t ∈ [0, 1]³` and a constant exponent `c`, `log ∏_i (1 + t_i)^c = c A(t)`. -/
theorem cubAD_re_log_prod_pow (c : ℕ) {t : Fin 3 → ℝ} (ht : t ∈ Set.Icc (0 : Fin 3 → ℝ) 1) :
    Real.log (∏ i, (1 + t i) ^ c) = (c : ℝ) * cubAD_A t := by
  rw [Real.log_prod fun i _ ↦ (pow_pos (by linarith [(cubAD_re_coord ht i).1]) c).ne']
  simp only [Real.log_pow, cubAD_A, Finset.mul_sum]

/-- The elementary inequality `N³ - r³ ≤ 3 L N²` for real `0 ≤ r ≤ N ≤ r + L`. -/
theorem cubAD_re_cube_diff {N r L : ℝ} (hr : 0 ≤ r) (hrN : r ≤ N) (hNL : N ≤ r + L) :
    N ^ 3 - r ^ 3 ≤ 3 * L * N ^ 2 := by
  have hN : 0 ≤ N := le_trans hr hrN
  have h1 : N ^ 2 + N * r + r ^ 2 ≤ 3 * N ^ 2 := by nlinarith
  have h2 : N ^ 3 - r ^ 3 = (N - r) * (N ^ 2 + N * r + r ^ 2) := by ring
  rw [h2]
  calc (N - r) * (N ^ 2 + N * r + r ^ 2) ≤ L * (3 * N ^ 2) :=
        mul_le_mul (by linarith) h1 (by positivity) (by linarith)
    _ = 3 * L * N ^ 2 := by ring

/-! ### Basic facts -/

/-- The cube polynomial is the library's high-temperature polynomial of the cube. -/
theorem cubAD_P_eq_htPolynomial (L : ℕ) : cubAD_P L = htPolynomial (box fun _ ↦ L) :=
  cubAA_dirSpec_P_eq_htPolynomial _

/-- `N_L(∅) = P^□_L`. -/
theorem cubAD_N_empty (L : ℕ) : cubAD_N L ∅ = cubAD_P L := rfl

/-- `P^□_L(t) ≥ 1` on `[0, 1]³`; in particular all denominators of tex 639-647 are positive. -/
theorem cubAD_one_le_P (L : ℕ) {t : Fin 3 → ℝ} (ht : t ∈ Set.Icc (0 : Fin 3 → ℝ) 1) :
    1 ≤ MvPolynomial.aeval t (cubAD_P L) := by
  rw [cubAD_P, MvPolynomial.aeval_rename]
  exact cubAA_one_le_aeval_P _ _ fun e _ ↦ (cubAD_re_coord ht (cubAA_dir e)).1

/-- `A(t) ≥ 0` on `[0, 1]³`. -/
theorem cubAD_A_nonneg {t : Fin 3 → ℝ} (ht : t ∈ Set.Icc (0 : Fin 3 → ℝ) 1) :
    0 ≤ cubAD_A t :=
  Finset.sum_nonneg fun i _ ↦ Real.log_nonneg (by linarith [(cubAD_re_coord ht i).1])

/-- `A(t) ≤ 3 log 2` on `[0, 1]³`. -/
theorem cubAD_A_le {t : Fin 3 → ℝ} (ht : t ∈ Set.Icc (0 : Fin 3 → ℝ) 1) :
    cubAD_A t ≤ 3 * Real.log 2 := by
  calc cubAD_A t ≤ ∑ _i : Fin 3, Real.log 2 := Finset.sum_le_sum fun i _ ↦
        Real.log_le_log (by linarith [(cubAD_re_coord ht i).1])
          (by linarith [(cubAD_re_coord ht i).2])
    _ = 3 * Real.log 2 := by simp

/-! ### Lemma 4.1: the dyadic increment -/

/-- The ratio bound of Lemma 4.1 (eq. `bulk:ratio-bound`, tex 651-654):
`1 ≤ Q_L(t) ≤ ∏_i (1 + t_i)^{4L²}` on `[0, 1]³`. -/
theorem cubAD_Q_bounds (L : ℕ) {t : Fin 3 → ℝ} (ht : t ∈ Set.Icc (0 : Fin 3 → ℝ) 1) :
    1 ≤ cubAD_Q L t ∧ cubAD_Q L t ≤ ∏ i, (1 + t i) ^ (4 * L ^ 2) := by
  obtain ⟨hE, hdisj⟩ := cubAD_latticeEdges_double L
  have hU : cubAD_tileEdges L 2 ∪ cubAD_cut L = latticeEdges (cubAD_cube (2 * L)) := by
    rw [hE, Finset.union_comm]
  obtain ⟨h1, h2⟩ := cubAD_re_union_bounds hdisj.symm (cubAD_cube (2 * L)) hU.subset ht
  rw [hU, cubAD_rename_P_tileEdges, map_pow] at h1 h2
  simp only [cubAD_card_cut_dir] at h2
  have hpos : 0 < MvPolynomial.aeval t (cubAD_P L) ^ (2 ^ 3) := pow_pos (cubAD_re_P_pos L ht) _
  unfold cubAD_Q
  rw [show (8 : ℕ) = 2 ^ 3 by norm_num]
  exact ⟨(one_le_div hpos).2 h1, (div_le_iff₀ hpos).2 (h2.trans_eq (mul_comm _ _))⟩

/-- `f_{2L} - f_L = log Q_L / (8L³)` (tex 670-672). -/
theorem cubAD_f_double_sub (L : ℕ) (hL : 1 ≤ L) {t : Fin 3 → ℝ}
    (ht : t ∈ Set.Icc (0 : Fin 3 → ℝ) 1) :
    cubAD_f (2 * L) t - cubAD_f L t = Real.log (cubAD_Q L t) / (8 * (L : ℝ) ^ 3) := by
  have hP1 := cubAD_re_P_pos L ht
  have hP2 := cubAD_re_P_pos (2 * L) ht
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  unfold cubAD_Q cubAD_f
  rw [Real.log_div hP2.ne' (pow_pos hP1 8).ne', Real.log_pow]
  push_cast
  field_simp
  ring

/-- The dyadic increment bound (Lemma 4.1, eq. `bulk:increment-bound`, tex 655-659):
`0 ≤ f_{2L}(t) - f_L(t) ≤ A(t)/(2L)` on `[0, 1]³` for every `L ≥ 1`. -/
theorem cubAD_increment (L : ℕ) (hL : 1 ≤ L) {t : Fin 3 → ℝ}
    (ht : t ∈ Set.Icc (0 : Fin 3 → ℝ) 1) :
    0 ≤ cubAD_f (2 * L) t - cubAD_f L t ∧
      cubAD_f (2 * L) t - cubAD_f L t ≤ cubAD_A t / (2 * L) := by
  rw [cubAD_f_double_sub L hL ht]
  obtain ⟨hQ1, hQ2⟩ := cubAD_Q_bounds L ht
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hlogQ : 0 ≤ Real.log (cubAD_Q L t) := Real.log_nonneg hQ1
  have hlog2 : Real.log (cubAD_Q L t) ≤ 4 * (L : ℝ) ^ 2 * cubAD_A t := by
    calc Real.log (cubAD_Q L t) ≤ Real.log (∏ i, (1 + t i) ^ (4 * L ^ 2)) :=
          Real.log_le_log (by linarith) hQ2
      _ = 4 * (L : ℝ) ^ 2 * cubAD_A t := by rw [cubAD_re_log_prod_pow _ ht]; push_cast; ring
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hlog2 (by positivity : (0 : ℝ) ≤ 2 * L)]

/-! ### Tilings -/

/-- The tiling bounds of the proof of Theorem 4.2 (tex 725-738): for `1 ≤ L ≤ N` and
`q = ⌊N/L⌋`, `q³ log P^□_L ≤ log P^□_N ≤ q³ log P^□_L + D(N, L) A(t)` with
`D(N, L) = N²(N - 1) - q³ L²(L - 1)`. -/
theorem cubAD_log_P_tiling (L N : ℕ) (hL : 1 ≤ L) (hLN : L ≤ N) {t : Fin 3 → ℝ}
    (ht : t ∈ Set.Icc (0 : Fin 3 → ℝ) 1) :
    ((N / L : ℕ) : ℝ) ^ 3 * Real.log (MvPolynomial.aeval t (cubAD_P L)) ≤
        Real.log (MvPolynomial.aeval t (cubAD_P N)) ∧
      Real.log (MvPolynomial.aeval t (cubAD_P N)) ≤
        ((N / L : ℕ) : ℝ) ^ 3 * Real.log (MvPolynomial.aeval t (cubAD_P L)) +
          ((N : ℝ) ^ 2 * ((N : ℝ) - 1) - ((N / L : ℕ) : ℝ) ^ 3 * (L : ℝ) ^ 2 * ((L : ℝ) - 1)) *
            cubAD_A t := by
  set q := N / L with hq
  have hqL : q * L ≤ N := Nat.div_mul_le_self N L
  have hT := cubAD_tileEdges_subset hqL
  set E := latticeEdges (cubAD_cube N) with hEdef
  set T := cubAD_tileEdges L q with hTdef
  have hU : T ∪ (E \ T) = E := Finset.union_sdiff_of_subset hT
  obtain ⟨h1, h2⟩ := cubAD_re_union_bounds Finset.disjoint_sdiff (cubAD_cube N) hU.subset ht
  rw [hU, cubAD_rename_P_tileEdges, map_pow] at h1 h2
  -- the number of remaining edges in each direction
  have hsub : ∀ i : Fin 3, (T.filter fun e ↦ cubAA_dir e = i) ⊆
      (E.filter fun e ↦ cubAA_dir e = i) := fun i ↦ Finset.filter_subset_filter _ hT
  have hcardD : ∀ i : Fin 3, ((E \ T).filter fun e ↦ cubAA_dir e = i).card =
      N ^ 2 * (N - 1) - q ^ 3 * (L ^ 2 * (L - 1)) := by
    intro i
    have : ((E \ T).filter fun e ↦ cubAA_dir e = i) =
        (E.filter fun e ↦ cubAA_dir e = i) \ (T.filter fun e ↦ cubAA_dir e = i) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      tauto
    rw [this, Finset.card_sdiff_of_subset (hsub i), cubAD_card_latticeEdges_dir,
      cubAD_card_tileEdges_dir]
  have hle : q ^ 3 * (L ^ 2 * (L - 1)) ≤ N ^ 2 * (N - 1) := by
    have := Finset.card_le_card (hsub 0)
    rwa [cubAD_card_latticeEdges_dir, cubAD_card_tileEdges_dir] at this
  simp only [hcardD] at h2
  have hc : ((N ^ 2 * (N - 1) - q ^ 3 * (L ^ 2 * (L - 1)) : ℕ) : ℝ) =
      (N : ℝ) ^ 2 * ((N : ℝ) - 1) - (q : ℝ) ^ 3 * (L : ℝ) ^ 2 * ((L : ℝ) - 1) := by
    rw [Nat.cast_sub hle]
    push_cast [Nat.cast_sub (le_trans hL hLN), Nat.cast_sub hL]
    ring
  have hPL := cubAD_re_P_pos L ht
  have hpow : 0 < MvPolynomial.aeval t (cubAD_P L) ^ (q ^ 3) := pow_pos hPL _
  have hprod : 0 < ∏ i : Fin 3, (1 + t i) ^ (N ^ 2 * (N - 1) - q ^ 3 * (L ^ 2 * (L - 1))) :=
    Finset.prod_pos fun i _ ↦ pow_pos (by linarith [(cubAD_re_coord ht i).1]) _
  constructor
  · calc ((q : ℕ) : ℝ) ^ 3 * Real.log (MvPolynomial.aeval t (cubAD_P L))
        = Real.log (MvPolynomial.aeval t (cubAD_P L) ^ (q ^ 3)) := by
          rw [Real.log_pow]; push_cast; ring
      _ ≤ _ := Real.log_le_log hpow h1
  · calc Real.log (MvPolynomial.aeval t (cubAD_P N))
        ≤ Real.log (MvPolynomial.aeval t (cubAD_P L) ^ (q ^ 3) *
            ∏ i : Fin 3, (1 + t i) ^ (N ^ 2 * (N - 1) - q ^ 3 * (L ^ 2 * (L - 1)))) :=
          Real.log_le_log (cubAD_re_P_pos N ht) h2
      _ = _ := by
          rw [Real.log_mul hpow.ne' hprod.ne', Real.log_pow, cubAD_re_log_prod_pow _ ht, hc]
          push_cast
          ring

/-- `0 ≤ f_L(t) ≤ A(t)` on `[0, 1]³` for `L ≥ 1`. -/
theorem cubAD_f_nonneg_le (L : ℕ) (hL : 1 ≤ L) {t : Fin 3 → ℝ}
    (ht : t ∈ Set.Icc (0 : Fin 3 → ℝ) 1) :
    0 ≤ cubAD_f L t ∧ cubAD_f L t ≤ cubAD_A t := by
  have hlog0 : 0 ≤ Real.log (MvPolynomial.aeval t (cubAD_P L)) :=
    Real.log_nonneg (cubAD_one_le_P L ht)
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hA := cubAD_A_nonneg ht
  refine ⟨by unfold cubAD_f; positivity, ?_⟩
  obtain ⟨-, h2⟩ := cubAD_log_P_tiling 1 L le_rfl hL ht
  rw [cubAD_re_P_one, map_one, Real.log_one] at h2
  simp only [Nat.div_one, Nat.cast_one, one_pow, sub_self, mul_zero, sub_zero, zero_add] at h2
  unfold cubAD_f
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right (by nlinarith : (L : ℝ) ^ 2 * ((L : ℝ) - 1) ≤ L ^ 3) hA]

/-- The explicit sandwich: for `1 ≤ L ≤ N` and `t ∈ [0, 1]³`,
`f_L - 3L A/N ≤ f_N ≤ f_L + A/L + 3L A/N`. -/
theorem cubAD_f_sandwich (L N : ℕ) (hL : 1 ≤ L) (hLN : L ≤ N) {t : Fin 3 → ℝ}
    (ht : t ∈ Set.Icc (0 : Fin 3 → ℝ) 1) :
    cubAD_f L t - 3 * L * cubAD_A t / N ≤ cubAD_f N t ∧
      cubAD_f N t ≤ cubAD_f L t + cubAD_A t / L + 3 * L * cubAD_A t / N := by
  obtain ⟨h1, h2⟩ := cubAD_log_P_tiling L N hL hLN ht
  obtain ⟨hf0, hfA⟩ := cubAD_f_nonneg_le L hL ht
  have hA := cubAD_A_nonneg ht
  set q := N / L with hq
  set A := cubAD_A t with hAdef
  set fL := cubAD_f L t with hfL
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hN' : (0 : ℝ) < N := by exact_mod_cast (le_trans hL hLN)
  have haf : Real.log (MvPolynomial.aeval t (cubAD_P L)) = fL * (L : ℝ) ^ 3 := by
    rw [hfL, cubAD_f]; field_simp
  -- `r = qL` satisfies `N - L ≤ r ≤ N`
  have hqL : ((q : ℝ)) * L ≤ N := by exact_mod_cast Nat.div_mul_le_self N L
  have hNr : (N : ℝ) ≤ q * L + L := by
    have h3 := Nat.div_add_mod N L
    have h4 := Nat.mod_lt N (lt_of_lt_of_le Nat.zero_lt_one hL)
    have h5 : N ≤ q * L + L := by rw [hq]; nlinarith
    exact_mod_cast h5
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have key := cubAD_re_cube_diff (by positivity) hqL hNr
  have hr3 : ((q : ℝ) * L) ^ 3 ≤ (N : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hqL 3
  rw [haf] at h1 h2
  have hfN : cubAD_f N t = Real.log (MvPolynomial.aeval t (cubAD_P N)) / (N : ℝ) ^ 3 := rfl
  rw [hfN]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    have e1 : (fL - 3 * L * A / N) * (N : ℝ) ^ 3 = fL * N ^ 3 - 3 * L * A * N ^ 2 := by
      field_simp
    have e2 : (q : ℝ) ^ 3 * (fL * L ^ 3) = ((q : ℝ) * L) ^ 3 * fL := by ring
    rw [e1]
    rw [e2] at h1
    nlinarith [mul_le_mul_of_nonneg_left key hf0, mul_le_mul_of_nonneg_left key hA,
      mul_le_mul_of_nonneg_right (sub_nonneg.2 hr3) (sub_nonneg.2 hfA)]
  · rw [div_le_iff₀ (by positivity)]
    have e1 : (fL + A / L + 3 * L * A / N) * (N : ℝ) ^ 3 =
        (L * fL * N ^ 3 + A * N ^ 3 + 3 * L ^ 2 * A * N ^ 2) / L := by
      field_simp
    rw [e1, le_div_iff₀ hL']
    have e2 : ((q : ℝ) ^ 3 * (fL * L ^ 3) +
        ((N : ℝ) ^ 2 * (N - 1) - (q : ℝ) ^ 3 * L ^ 2 * (L - 1)) * A) * L =
        L * (((q : ℝ) * L) ^ 3 * fL) + (L * (N ^ 3 - ((q : ℝ) * L) ^ 3) - L * N ^ 2 +
          ((q : ℝ) * L) ^ 3) * A := by ring
    have h2' := mul_le_mul_of_nonneg_right h2 hL'.le
    rw [e2] at h2'
    nlinarith [mul_le_mul_of_nonneg_left hr3 (mul_nonneg hL'.le hf0),
      mul_le_mul_of_nonneg_left key (mul_nonneg hL'.le hA),
      mul_le_mul_of_nonneg_right hr3 hA, mul_nonneg (mul_nonneg hL'.le (sq_nonneg (N : ℝ))) hA]

end

end Ising3D
