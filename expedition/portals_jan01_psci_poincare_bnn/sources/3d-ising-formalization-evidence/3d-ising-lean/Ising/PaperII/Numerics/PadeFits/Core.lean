import Ising.PaperII.Results.Definitions.FitFamilies
import Ising.PaperII.Numerics.Estimates.Pade

/-!
# Paper II, appendix D.2: an integer Padé check for the reported fits (C77)

The check behind `IsingGalois.hyperscaling_range`. For a fit with series `f = roskiesSeries vc θ a`
and a scale `λ` such that `v_c x(λ w)` has integer coefficients, the kernel computes the integer
coefficients `n_i = E λ^i [w^i] f` (`E` the denominator of `v_c`) by a truncated Horner scheme,
solves the Padé system for `n` by fraction-free Gauss–Jordan elimination (unverified), checks the
Padé conditions over `ℤ`, and bounds `α = 2 - P(1)/Q(1)` for the unscaled pair
`P_k = p_k/(q_0 E λ^k)`, `Q_j = q_j/(q_0 λ^j)`. One check per group of fits on one series
(`chRY_aux_groupCheck`); its soundness is `chRY_aux_groupOK_of_check`.
-/

set_option autoImplicit false

open Polynomial
open scoped PowerSeries

noncomputable section

namespace IsingGalois

/-! ### Integer coefficient lists -/

section Lists

/-- `Σ_{j ≤ i} a_j b_{i-j}` for integer coefficient lists. -/
def chRY_aux_conv (a b : List ℤ) (i : ℕ) : ℤ :=
  ((List.range (i + 1)).map fun (j : ℕ) ↦ a.getD j 0 * b.getD (i - j) 0).sum

/-- Adds `c` to the constant coefficient. -/
def chRY_aux_addHead (c : ℤ) : List ℤ → List ℤ
  | [] => [c]
  | h :: t => (h + c) :: t

/-- The truncated Horner scheme: `chRY_aux_horner G y k` lists the first `k` coefficients of
`Σ_{d < k} G_{32 - k + d} y^d` (when `y(0) = 0`). -/
def chRY_aux_horner (G y : List ℤ) : ℕ → List ℤ
  | 0 => []
  | k + 1 => chRY_aux_addHead (G.getD (31 - k) 0)
      ((List.range (k + 1)).map (chRY_aux_conv y (chRY_aux_horner G y k)))

/-- The list `(l_j / (c λ^j))_j`. -/
def chRY_aux_unscale (l : List ℤ) (c : ℚ) (lam : ℕ) : List ℚ :=
  (List.range l.length).map fun (j : ℕ) ↦ (l.getD j 0 : ℚ) / (c * ((lam ^ j : ℕ) : ℚ))

/-- A list sum over `range n` is a `Finset` sum (integers). -/
lemma chRY_aux_sum_map_range (g : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map g).sum = ∑ j ∈ Finset.range n, g j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- `getD` of a map over `range n` (integers). -/
lemma chRY_aux_getD_map_range {f : ℕ → ℤ} {n i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i 0 = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- The convolution as a `Finset` sum, cast to `ℚ`. -/
lemma chRY_aux_conv_cast (a b : List ℤ) (i : ℕ) :
    ((chRY_aux_conv a b i : ℤ) : ℚ) =
      ∑ j ∈ Finset.range (i + 1), (a.getD j 0 : ℚ) * (b.getD (i - j) 0 : ℚ) := by
  rw [chRY_aux_conv, chRY_aux_sum_map_range]
  push_cast
  rfl

/-- The coefficients of `chRY_aux_addHead c l`. -/
lemma chRY_aux_getD_addHead (c : ℤ) (l : List ℤ) (i : ℕ) :
    (chRY_aux_addHead c l).getD i 0 = l.getD i 0 + if i = 0 then c else 0 := by
  rcases l with _ | ⟨h, t⟩
  · rcases i with _ | i <;> simp [chRY_aux_addHead]
  · rcases i with _ | i <;> simp [chRY_aux_addHead]

/-- The length of `chRY_aux_addHead c l` for a nonempty list. -/
lemma chRY_aux_length_addHead (c : ℤ) {l : List ℤ} (hl : l ≠ []) :
    (chRY_aux_addHead c l).length = l.length := by
  rcases l with _ | ⟨h, t⟩
  · exact absurd rfl hl
  · rfl

/-- The coefficients of `chRY_aux_unscale`. -/
lemma chRY_aux_getD_unscale (l : List ℤ) (c : ℚ) (lam j : ℕ) :
    (chRY_aux_unscale l c lam).getD j 0 = (l.getD j 0 : ℚ) / (c * ((lam ^ j : ℕ) : ℚ)) := by
  by_cases hj : j < l.length
  · exact chND_aux_getD_map_range hj
  · rw [not_lt] at hj
    rw [List.getD_eq_default _ _ (by simpa [chRY_aux_unscale] using hj),
      List.getD_eq_default _ _ hj]
    simp

/-- The length of `chRY_aux_unscale`. -/
lemma chRY_aux_length_unscale (l : List ℤ) (c : ℚ) (lam : ℕ) :
    (chRY_aux_unscale l c lam).length = l.length := by
  simp [chRY_aux_unscale]

end Lists

/-! ### The Horner scheme over `ℤ` -/

section Horner

/-- The Horner partial sums on series, `T_{k+1} = G_{31-k} + Y T_k`. -/
def chRY_aux_hornerS (G : List ℤ) (Y : ℚ⟦X⟧) : ℕ → ℚ⟦X⟧
  | 0 => 0
  | k + 1 => PowerSeries.C ((G.getD (31 - k) 0 : ℤ) : ℚ) + Y * chRY_aux_hornerS G Y k

/-- The integer Horner scheme computes the coefficients of the series one. -/
lemma chRY_aux_approx_horner {G y : List ℤ} {Y : ℚ⟦X⟧} (hY0 : PowerSeries.coeff 0 Y = 0)
    (hy : ∀ i < 32, (y.getD i 0 : ℚ) = PowerSeries.coeff i Y) :
    ∀ k ≤ 32, (chRY_aux_horner G y k).length = k ∧
      ∀ i < k, ((chRY_aux_horner G y k).getD i 0 : ℚ) =
        PowerSeries.coeff i (chRY_aux_hornerS G Y k) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hk
    obtain ⟨hlen, hT⟩ := ih (by omega)
    have hne : (List.range (k + 1)).map (chRY_aux_conv y (chRY_aux_horner G y k)) ≠ [] := by
      simp
    refine ⟨by rw [chRY_aux_horner, chRY_aux_length_addHead _ hne]; simp, fun i hi ↦ ?_⟩
    rw [chRY_aux_horner, chRY_aux_getD_addHead, chRY_aux_getD_map_range hi, chRY_aux_hornerS,
      map_add, PowerSeries.coeff_C, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun j l ↦ PowerSeries.coeff j Y * PowerSeries.coeff l (chRY_aux_hornerS G Y k)),
      Int.cast_add, chRY_aux_conv_cast]
    have hsum : ∑ j ∈ Finset.range (i + 1),
        ((y.getD j 0 : ℚ) * ((chRY_aux_horner G y k).getD (i - j) 0 : ℚ)) =
        ∑ j ∈ Finset.range (i + 1),
          PowerSeries.coeff j Y * PowerSeries.coeff (i - j) (chRY_aux_hornerS G Y k) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := Finset.mem_range.1 hj
      rw [hy j (by omega)]
      rcases j with _ | j
      · rw [hY0, zero_mul, zero_mul]
      · rw [hT (i - (j + 1)) (by omega)]
    rw [hsum, add_comm]
    split_ifs <;> simp

/-- The Horner partial sums in closed form. -/
lemma chRY_aux_hornerS_eq (G : List ℤ) (Y : ℚ⟦X⟧) :
    ∀ k ≤ 32, chRY_aux_hornerS G Y k =
      ∑ d ∈ Finset.range k, PowerSeries.C ((G.getD (32 - k + d) 0 : ℤ) : ℚ) * Y ^ d := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [chRY_aux_hornerS, ih (by omega), Finset.sum_range_succ', Finset.mul_sum, pow_zero,
      mul_one, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [show 32 - (k + 1) + (d + 1) = 32 - k + d by omega, pow_succ]
      ring
    · rw [show 32 - (k + 1) + 0 = 31 - k by omega]

end Horner

/-! ### The integer coefficients of the mapped series -/

section Series

/-- The integer coefficients of `v_c x(λ w)`, from the rational ones. -/
def chRY_aux_ny (vc θ a : ℚ) (lam : ℕ) : List ℤ :=
  (List.range 32).map fun (i : ℕ) ↦ ((chNP_aux_yL vc θ a).getD i 0 * ((lam ^ i : ℕ) : ℚ)).num

/-- The integers `E g_j`, `E` the denominator of `v_c`. -/
def chRY_aux_G (vc : ℚ) : List ℤ :=
  (List.range 32).map fun (j : ℕ) ↦ ((chNP_aux_gL vc).getD j 0 * (vc.den : ℚ)).num

/-- The scaled coefficients `E λ^i [w^i] f` of the mapped series, `i < 32`. -/
lemma chRY_aux_series_sound {vc θ a : ℚ} {lam : ℕ} {ny G : List ℤ} (ha : 1 + a ≠ 0)
    (hny : ∀ i < 32, (ny.getD i 0 : ℚ) = (chNP_aux_yL vc θ a).getD i 0 * ((lam ^ i : ℕ) : ℚ))
    (hG : ∀ j < 32, (G.getD j 0 : ℚ) = (chNP_aux_gL vc).getD j 0 * (vc.den : ℚ)) :
    ∀ i < 32, ((chRY_aux_horner G ny 32).getD i 0 : ℚ) =
      (vc.den : ℚ) * ((lam ^ i : ℕ) : ℚ) * PowerSeries.coeff i (roskiesSeries vc θ a) := by
  set Y := PowerSeries.C vc * xW θ a with hYdef
  have hy := chNP_aux_approx_y vc θ a ha
  have hg := chNP_aux_approx_g vc
  have hY0 : PowerSeries.coeff 0 (PowerSeries.rescale (lam : ℚ) Y) = 0 := by
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      chNP_aux_constantCoeff_y, mul_zero]
  have hys : ∀ i < 32, (ny.getD i 0 : ℚ) =
      PowerSeries.coeff i (PowerSeries.rescale (lam : ℚ) Y) := by
    intro i hi
    rw [hny i hi, hy.2 i hi, PowerSeries.coeff_rescale]
    push_cast
    ring
  have hH := (chRY_aux_approx_horner (G := G) hY0 hys 32 le_rfl).2
  intro i hi
  rw [hH i hi, chRY_aux_hornerS_eq G _ 32 le_rfl, map_sum, roskiesSeries,
    chNP_aux_coeff_subst (chNP_aux_constantCoeff_y vc θ a) hi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd' := Finset.mem_range.1 hd
  rw [Nat.sub_self, zero_add, PowerSeries.coeff_C_mul, ← map_pow, PowerSeries.coeff_rescale,
    hG d hd', hg.2 d hd']
  push_cast
  ring

end Series

/-! ### The Padé check over `ℤ` -/

section Pade

/-- A Padé certificate over `ℤ` for the scaled coefficients gives `PadeAtOne`. -/
lemma chRY_aux_padeAtOne {f : ℚ⟦X⟧} {L M E lam : ℕ} {n p q : List ℤ} {P : ℝ → Prop}
    (hE : E ≠ 0) (hlam : lam ≠ 0)
    (hn : ∀ i ≤ L + M, (n.getD i 0 : ℚ) = (E : ℚ) * ((lam ^ i : ℕ) : ℚ) * PowerSeries.coeff i f)
    (hok : ∀ k ≤ L + M, chRY_aux_conv q n k = p.getD k 0)
    (hp : p.length ≤ L + 1) (hq : q.length ≤ M + 1) (hq0 : q.getD 0 0 ≠ 0)
    (hs : (chRY_aux_unscale q (q.getD 0 0 : ℚ) lam).sum ≠ 0)
    (hP : P (((chRY_aux_unscale p ((q.getD 0 0 : ℚ) * (E : ℚ)) lam).sum /
      (chRY_aux_unscale q (q.getD 0 0 : ℚ) lam).sum : ℚ) : ℝ)) :
    PadeAtOne f L M P := by
  have hE' : (E : ℚ) ≠ 0 := by exact_mod_cast hE
  have hq0' : (q.getD 0 0 : ℚ) ≠ 0 := by exact_mod_cast hq0
  have hpow : ∀ j : ℕ, ((lam ^ j : ℕ) : ℚ) ≠ 0 := fun j ↦ by
    have : lam ^ j ≠ 0 := pow_ne_zero _ hlam
    exact_mod_cast this
  refine chNP_aux_padeAtOne (m := (List.range (L + M + 1)).map fun i ↦ PowerSeries.coeff i f)
    (fun i hi ↦ chND_aux_getD_map_range (by omega)) ?_
    (by rw [chRY_aux_length_unscale]; exact hp) (by rw [chRY_aux_length_unscale]; exact hq)
    (by rw [chRY_aux_getD_unscale, pow_zero, Nat.cast_one, mul_one, div_self hq0']) hs hP
  rw [chNP_aux_padeOK, List.all_eq_true]
  intro k hk
  have hk' := List.mem_range.1 hk
  rw [decide_eq_true_eq, sub_eq_zero, chNP_aux_conv, chND_aux_sum_map_range,
    chRY_aux_getD_unscale, ← hok k (by omega), chRY_aux_conv_cast, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_range.1 hj
  rw [chRY_aux_getD_unscale, chND_aux_getD_map_range (by omega), hn (k - j) (by omega)]
  have e : ((lam ^ k : ℕ) : ℚ) = ((lam ^ j : ℕ) : ℚ) * ((lam ^ (k - j) : ℕ) : ℚ) := by
    rw [← Nat.cast_mul, ← pow_add, Nat.add_sub_cancel' (by omega)]
  rw [e]
  field_simp [hpow j, hpow (k - j)]

/-- The fraction-free Gauss–Jordan step on augmented rows (Bareiss; unverified, the result is
checked). The state is the rows and the previous pivot. -/
def chRY_aux_bStep (st : List (List ℤ) × ℤ) (k : ℕ) : List (List ℤ) × ℤ :=
  let rk := st.1.getD k []
  let pk := rk.getD k 0
  (st.1.mapIdx fun (i : ℕ) (r : List ℤ) ↦ if i = k then r else
    let aik := r.getD k 0
    List.zipWith (fun (u v : ℤ) ↦ (pk * u - aik * v) / st.2) r rk, pk)

/-- The integer denominator `(D, D q_1, …, D q_M)` of the `[L/M]` Padé approximant of `n`, `D`
the determinant of the Padé system (unverified). -/
def chRY_aux_padeQ (n : List ℤ) (L M : ℕ) : List ℤ :=
  let rows := (List.range M).map fun (r : ℕ) ↦
    let k := L + 1 + r
    ((List.range M).map fun (c : ℕ) ↦ if c + 1 ≤ k then n.getD (k - (c + 1)) 0 else 0) ++
      [-(n.getD k 0)]
  let res := (List.range M).foldl chRY_aux_bStep (rows, 1)
  res.2 :: res.1.map fun (r : List ℤ) ↦ r.getD M 0

/-- The check of one fit: the integer Padé conditions, `Q(1) ≠ 0`, and
`lo ≤ 2 - P(1)/Q(1) ≤ hi` for the unscaled pair. -/
def chRY_aux_fitCheck (n : List ℤ) (E lam L M : ℕ) (lo hi : ℚ) : Bool :=
  let q := chRY_aux_padeQ n L M
  let p := (List.range (L + 1)).map (chRY_aux_conv q n)
  let q0 := q.getD 0 0
  let s := (chRY_aux_unscale q (q0 : ℚ) lam).sum
  let v := (chRY_aux_unscale p ((q0 : ℚ) * (E : ℚ)) lam).sum / s
  decide (L + M < 32) &&
    ((List.range (L + M + 1)).all fun (k : ℕ) ↦ decide (chRY_aux_conv q n k = p.getD k 0)) &&
    decide (q.length ≤ M + 1) && decide (q0 ≠ 0) && decide (s ≠ 0) && decide (lo ≤ 2 - v) &&
    decide (2 - v ≤ hi)

/-- Soundness of `chRY_aux_fitCheck`. -/
lemma chRY_aux_fitCheck_sound {f : ℚ⟦X⟧} {n : List ℤ} {E lam L M : ℕ} {lo hi : ℚ}
    (hE : E ≠ 0) (hlam : lam ≠ 0)
    (hn : ∀ i < 32, (n.getD i 0 : ℚ) = (E : ℚ) * ((lam ^ i : ℕ) : ℚ) * PowerSeries.coeff i f)
    (h : chRY_aux_fitCheck n E lam L M lo hi = true) :
    PadeAtOne f L M (fun t ↦ (lo : ℝ) ≤ 2 - t ∧ 2 - t ≤ hi) := by
  simp only [chRY_aux_fitCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨hLM, hok⟩, hq⟩, hq0⟩, hs⟩, hlo⟩, hhi⟩ := h
  refine chRY_aux_padeAtOne hE hlam (fun i hi ↦ hn i (by omega)) (fun k hk ↦ hok k (by omega))
    (by simp) hq hq0 hs ⟨?_, ?_⟩
  · have := (Rat.cast_le (K := ℝ)).2 hlo
    rwa [Rat.cast_sub, Rat.cast_ofNat] at this
  · have := (Rat.cast_le (K := ℝ)).2 hhi
    rwa [Rat.cast_sub, Rat.cast_ofNat] at this

end Pade

/-! ### Groups of fits on one series -/

section Groups

/-- The value of `tanh K_c` of a fit (`YFit.vc`). -/
def chRY_aux_vc (higher : Bool) : ℚ := if higher then 0.2180978293792 else 0.2180942730

/-- The lower bound `0.084215` of the estimates. -/
def chRY_aux_lo : ℚ := 84215 / 10 ^ 6

/-- The upper bound `0.11597` of the estimates. -/
def chRY_aux_hi : ℚ := 11597 / 10 ^ 5

/-- All fits of a group `(higher, a, θ, offsets)` have an approximant at `w = 1` whose estimate
`α = 2 - P(1)/Q(1)` lies in `[0.084215, 0.11597]`. -/
def chRY_aux_GroupOK (g : Bool × ℚ × ℚ × List ℤ) : Prop :=
  ∀ o ∈ g.2.2.2, PadeAtOne (YFit.series ⟨g.1, g.2.1, g.2.2.1, o⟩) (YFit.L ⟨g.1, g.2.1, g.2.2.1, o⟩)
    (YFit.M ⟨g.1, g.2.1, g.2.2.1, o⟩)
    (fun t ↦ (chRY_aux_lo : ℝ) ≤ 2 - t ∧ 2 - t ≤ (chRY_aux_hi : ℝ))

/-- The check of a group of fits on one series, with the scale `λ` of the variable. -/
def chRY_aux_groupCheck (g : Bool × ℚ × ℚ × List ℤ) (lam : ℕ) : Bool :=
  let vc := chRY_aux_vc g.1
  let ny := chRY_aux_ny vc g.2.2.1 g.2.1 lam
  let G := chRY_aux_G vc
  let n := chRY_aux_horner G ny 32
  decide (1 + g.2.1 ≠ 0) && decide (lam ≠ 0) &&
    ((List.range 32).all fun (i : ℕ) ↦ decide ((ny.getD i 0 : ℚ) =
      (chNP_aux_yL vc g.2.2.1 g.2.1).getD i 0 * ((lam ^ i : ℕ) : ℚ))) &&
    ((List.range 32).all fun (j : ℕ) ↦ decide ((G.getD j 0 : ℚ) =
      (chNP_aux_gL vc).getD j 0 * (vc.den : ℚ))) &&
    g.2.2.2.all fun (o : ℤ) ↦
      chRY_aux_fitCheck n vc.den lam (31 - (15 + o).toNat) (15 + o).toNat chRY_aux_lo chRY_aux_hi

/-- Soundness of `chRY_aux_groupCheck`. -/
lemma chRY_aux_groupOK_of_check {g : Bool × ℚ × ℚ × List ℤ} {lam : ℕ}
    (h : chRY_aux_groupCheck g lam = true) : chRY_aux_GroupOK g := by
  obtain ⟨hb, a, θ, offs⟩ := g
  simp only [chRY_aux_groupCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨ha, hlam⟩, hny⟩, hG⟩, hall⟩ := h
  have hn := chRY_aux_series_sound ha hny hG
  intro o ho
  exact chRY_aux_fitCheck_sound (Rat.den_nz _) hlam hn (hall o ho)

end Groups

end IsingGalois
