import Conjectures.SzymanskiAlmostAll.Estimates
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Logic.Equiv.Fintype

/-!
# Almost every request in an arbitrary hypercube permutation

For every permutation `π` of the vertices of the `n`-cube there is a probability
distribution on routings, by simple paths of length at most `4 n / 3` using no
directed edge twice, under which each request `x → π x` is routed with probability
at least `1 - C n ^ (-10⁻⁶)`.

This is not Szymanski's conjecture, which asks to route all the requests.
-/

namespace SzymanskiRouting

open Finset Filter
open scoped symmDiff Topology

variable {n : ℕ}

/-- The hypercube: vertices are subsets of the coordinates, adjacent when they differ
in exactly one coordinate. -/
def cube (n : ℕ) : SimpleGraph (Finset (Fin n)) where
  Adj u v := (u ∆ v).card = 1
  symm := ⟨fun u v h => by rwa [symmDiff_comm]⟩
  loopless := ⟨fun u h => by simp at h⟩

/-- A routing of some of the requests of `π`: simple paths of length at most `4 n / 3`,
no directed edge being used by two requests. -/
structure Routing (π : Equiv.Perm (Finset (Fin n))) where
  /-- The path of the request `x`, if it is served. -/
  path : ∀ x, Option ((cube n).Walk x (π x))
  isPath : ∀ x p, path x = some p → p.IsPath
  short : ∀ x p, path x = some p → 3 * p.length ≤ 4 * n
  disjoint : ∀ x y p q, x ≠ y → path x = some p → path y = some q →
    ∀ d ∈ p.darts, d ∉ q.darts

/-- The requests served by a routing. -/
def Routing.served {π : Equiv.Perm (Finset (Fin n))} (R : Routing π) :
    Finset (Finset (Fin n)) :=
  univ.filter fun x => (R.path x).isSome

/-- The empty routing. -/
def Routing.empty (π : Equiv.Perm (Finset (Fin n))) : Routing π where
  path _ := none
  isPath _ _ h := by simp at h
  short _ _ h := by simp at h
  disjoint _ _ _ _ _ h := by simp at h

theorem adj_flip1 (v : Finset (Fin n)) (j : Fin n) : (cube n).Adj v (flip1 v j) := by
  change (v ∆ (v ∆ {j})).card = 1
  rw [symmDiff_symmDiff_cancel_left, card_singleton]

/-- The walk in the cube which flips the listed coordinates. -/
def walkOf (v : Finset (Fin n)) : (l : List (Fin n)) → (cube n).Walk v (endpt v l)
  | [] => .nil
  | j :: l => .cons (adj_flip1 v j) (walkOf (flip1 v j) l)

theorem length_walkOf (v : Finset (Fin n)) (l : List (Fin n)) :
    (walkOf v l).length = l.length := by
  induction l generalizing v with
  | nil => rfl
  | cons j l ih =>
    change (walkOf (flip1 v j) l).length + 1 = l.length + 1
    rw [ih]

theorem dart_walkOf (v : Finset (Fin n)) (l : List (Fin n)) (d : (cube n).Dart)
    (h : d ∈ (walkOf v l).darts) : ∃ j, (d.fst, j) ∈ arcs v l ∧ d.snd = flip1 d.fst j := by
  induction l generalizing v with
  | nil => exact absurd h List.not_mem_nil
  | cons j l ih =>
    change d ∈ ⟨(v, flip1 v j), adj_flip1 v j⟩ :: (walkOf (flip1 v j) l).darts at h
    rw [List.mem_cons] at h
    rcases h with h | h
    · subst h
      exact ⟨j, by simp [arcs], rfl⟩
    · obtain ⟨k, h1, h2⟩ := ih _ h
      exact ⟨k, by simp only [arcs, List.mem_cons]; exact .inr h1, h2⟩

theorem end_route {π : Equiv.Perm (Finset (Fin n))} (E : routes π) :
    endpt E.1.1 (E.1.2.1 ++ E.1.2.2) = π E.1.1 := by
  rw [endpt_append]
  exact (mem_routes.1 E.2).2.2.2.2

/-- The loop erasure of the walk of a route. -/
def routePath {π : Equiv.Perm (Finset (Fin n))} (E : routes π) :
    (cube n).Walk E.1.1 (π E.1.1) :=
  ((walkOf E.1.1 (E.1.2.1 ++ E.1.2.2)).copy rfl (end_route E)).bypass

theorem length_routePath {π : Equiv.Perm (Finset (Fin n))} (E : routes π) :
    3 * (routePath E).length ≤ 4 * n := by
  have h := SimpleGraph.Walk.length_bypass_le_length
    ((walkOf E.1.1 (E.1.2.1 ++ E.1.2.2)).copy rfl (end_route E))
  rw [SimpleGraph.Walk.length_copy, length_walkOf, List.length_append] at h
  obtain ⟨_, _, h1, h2, _⟩ := mem_routes.1 E.2
  have h3 := h1.2
  have h4 := h2.2
  unfold routePath
  omega

theorem dart_routePath {π : Equiv.Perm (Finset (Fin n))} (E : routes π) (d : (cube n).Dart)
    (h : d ∈ (routePath E).darts) :
    ∃ j, (.inl (d.fst, j) : Res n) ∈ res E.1 ∧ d.snd = flip1 d.fst j := by
  have h1 := SimpleGraph.Walk.darts_bypass_subset_darts _ h
  rw [SimpleGraph.Walk.darts_copy] at h1
  obtain ⟨j, h2, h3⟩ := dart_walkOf _ _ _ h1
  rw [arcs_append, List.mem_append] at h2
  exact ⟨j, inl_mem_res.2 h2, h3⟩

theorem flip1_injective (v : Finset (Fin n)) : Function.Injective (flip1 v) := by
  intro j k h
  exact singleton_injective (symmDiff_right_injective v h)

/-- A chosen path for the request `x` among the packed routes. -/
noncomputable def pick {π : Equiv.Perm (Finset (Fin n))} (C : Finset (routes π))
    (x : Finset (Fin n)) : Option ((cube n).Walk x (π x)) :=
  if h : ∃ E ∈ C, E.1.1 = x then
    some ((routePath h.choose).copy h.choose_spec.2 (congrArg π h.choose_spec.2))
  else none

theorem pick_eq_some {π : Equiv.Perm (Finset (Fin n))} {C : Finset (routes π)}
    {x : Finset (Fin n)} {p : (cube n).Walk x (π x)} (h : pick C x = some p) :
    ∃ E ∈ C, E.1.1 = x ∧ p.darts = (routePath E).darts ∧ p.length = (routePath E).length
      ∧ p.IsPath := by
  unfold pick at h
  split at h
  swap
  · simp at h
  rename_i hx
  obtain ⟨h1, h2⟩ := hx.choose_spec
  refine ⟨hx.choose, h1, h2, ?_⟩
  rw [← Option.some.inj h]
  refine ⟨SimpleGraph.Walk.darts_copy _ _ _, SimpleGraph.Walk.length_copy _ _ _, ?_⟩
  rw [SimpleGraph.Walk.isPath_copy]
  exact SimpleGraph.Walk.bypass_isPath _

open Classical in
/-- The routing obtained from a packing of routes. -/
noncomputable def ofPacking (π : Equiv.Perm (Finset (Fin n))) (C : Finset (routes π)) :
    Routing π :=
  if hC : (cubeSetup π).Packed C then
    { path := pick C
      isPath := fun x p h => by
        obtain ⟨_, _, _, _, _, h⟩ := pick_eq_some h
        exact h
      short := fun x p h => by
        obtain ⟨E, _, _, _, hl, _⟩ := pick_eq_some h
        rw [hl]
        exact length_routePath E
      disjoint := fun x y p q hxy hp hq d hd hd' => by
        obtain ⟨E, hE, hEx, hdE, _⟩ := pick_eq_some hp
        obtain ⟨F, hF, hFy, hdF, _⟩ := pick_eq_some hq
        have hEF : E ≠ F := fun h => hxy (by rw [← hEx, ← hFy, h])
        obtain ⟨j, h1, h2⟩ := dart_routePath E d (hdE ▸ hd)
        obtain ⟨k, h3, h4⟩ := dart_routePath F d (hdF ▸ hd')
        obtain rfl : j = k := flip1_injective _ (h2.symm.trans h4)
        exact disjoint_left.1 (hC hE hF hEF) h1 h3 }
  else Routing.empty π

theorem served_ofPacking {π : Equiv.Perm (Finset (Fin n))} {C : Finset (routes π)}
    (hC : (cubeSetup π).Packed C) {E : routes π} (hE : E ∈ C) :
    ((ofPacking π C).path E.1.1).isSome := by
  unfold ofPacking
  rw [dite_eq_left hC]
  have h : ∃ F ∈ C, F.1.1 = E.1.1 := ⟨E, hE, rfl⟩
  change (pick C E.1.1).isSome
  unfold pick
  rw [dite_eq_left h]
  rfl

/-! ### The size conditions -/

theorem tendsto_nat_of_tendsto {f : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 0)) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, f n ≤ c :=
  (tendsto_natCast_atTop_atTop.eventually (hf.eventually_le_const hc))

theorem tendsto_log_mul_rpow {s : ℝ} (hs : 0 < s) :
    Tendsto (fun x : ℝ => Real.log x * x ^ (-s)) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop hs).tendsto_div_nhds_zero
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [Real.rpow_neg hx.le, div_eq_mul_inv]

theorem tendsto_factor {s : ℝ} (hs : 0 < s) :
    Tendsto (fun x : ℝ => (Setup.γ * Real.log x + 1) * x ^ (-s)) atTop (𝓝 0) := by
  have h := ((tendsto_log_mul_rpow hs).const_mul Setup.γ).add (tendsto_rpow_neg_atTop hs)
  rw [mul_zero, add_zero] at h
  refine h.congr fun x => ?_
  ring

theorem eventually_big : ∀ᶠ n : ℕ in atTop, Big n := by
  filter_upwards [eventually_ge_atTop 1000,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (200 * 5040 * 16 ^ 8 : ℝ))]
    with n h1 h2
  exact ⟨h1, h2⟩

theorem eventually_large : ∀ᶠ n : ℕ in atTop, Setup.Large 700 (2 * Real.exp 1) (n : ℝ) := by
  have hγ : (0 : ℝ) < Setup.γ := by unfold Setup.γ; norm_num
  have hγ1 : Setup.γ ≤ 1 / 1000000 := le_of_eq rfl
  have h1 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ n :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop 1)
  have h2 : ∀ᶠ n : ℕ in atTop, 200 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 200)
  have h3 : ∀ᶠ n : ℕ in atTop, (700 + 2 : ℝ) * (n : ℝ) ^ (-(4 / 5) : ℝ) ≤ 1 := by
    have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 4 / 5 by norm_num)).const_mul (700 + 2 : ℝ)
    rw [mul_zero] at h
    exact tendsto_nat_of_tendsto h one_pos
  have h4 : ∀ᶠ n : ℕ in atTop, 6 / (n : ℝ) ≤ 1 :=
    tendsto_nat_of_tendsto (tendsto_const_nhds.div_atTop tendsto_id) one_pos
  have h5 : ∀ᶠ n : ℕ in atTop, 8000 * (Setup.γ * Real.log (n : ℝ) + 1) / n ≤ 1 / 2 := by
    have h := (tendsto_factor (show (0 : ℝ) < 1 by norm_num)).const_mul (8000 : ℝ)
    rw [mul_zero] at h
    have h' := tendsto_nat_of_tendsto h (show (0 : ℝ) < 1 / 2 by norm_num)
    filter_upwards [h'] with n hn
    rw [Real.rpow_neg_one] at hn
    rw [div_eq_mul_inv, mul_assoc]
    exact hn
  have h6 : ∀ᶠ n : ℕ in atTop, (Setup.γ * Real.log (n : ℝ) + 1)
      * (2 * ((8 * (34 + 2 * Real.exp 1) * (700 + 2) + 64 + 16 + 2 * (700 + 2)
        + 2 * (34 + 2 * Real.exp 1) * (700 + 2)) * (n : ℝ) ^ (-(1 / 10) : ℝ))) ≤ 1 := by
    set K : ℝ := 8 * (34 + 2 * Real.exp 1) * (700 + 2) + 64 + 16 + 2 * (700 + 2)
        + 2 * (34 + 2 * Real.exp 1) * (700 + 2) with hK
    have h := (tendsto_factor (show (0 : ℝ) < 1 / 10 by norm_num)).const_mul (2 * K)
    rw [mul_zero] at h
    filter_upwards [tendsto_nat_of_tendsto h one_pos] with n hn
    refine le_trans (le_of_eq ?_) hn
    ring
  have h7 : ∀ᶠ n : ℕ in atTop, 2 * (n : ℝ) * Real.exp (2 - (n : ℝ) ^ (1 / 4 - Setup.γ))
      ≤ (n : ℝ) ^ (-Setup.γ) / 2 := by
    set a : ℝ := 1 / 4 - Setup.γ with ha
    have ha0 : 0 < a := by rw [ha]; linarith
    have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((1 + Setup.γ) / a) 1
      one_pos).comp (tendsto_rpow_atTop ha0)).const_mul (4 * Real.exp 2)
    rw [mul_zero] at h
    filter_upwards [tendsto_nat_of_tendsto h one_pos, h1] with n hn hn1
    have hn0 : (0 : ℝ) < n := by linarith
    have e : ((n : ℝ) ^ a) ^ ((1 + Setup.γ) / a) = n * (n : ℝ) ^ Setup.γ := by
      rw [← Real.rpow_mul hn0.le, mul_div_cancel₀ _ ha0.ne', Real.rpow_add hn0, Real.rpow_one]
    simp only [Function.comp, neg_mul, one_mul] at hn
    rw [e] at hn
    rw [sub_eq_add_neg, Real.exp_add, Real.rpow_neg hn0.le, inv_eq_one_div, div_div,
      le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) hn
    ring
  have h8 : ∀ᶠ n : ℕ in atTop, 4 * (n : ℝ) ^ 2
      * (Real.exp 1 * (2 * Real.exp 1 * Real.exp 1) ^ (4 / 5 : ℝ) * (n : ℝ) ^ (-(37 / 10) : ℝ))
      ≤ (n : ℝ) ^ (-Setup.γ) / 2 := by
    set K : ℝ := Real.exp 1 * (2 * Real.exp 1 * Real.exp 1) ^ (4 / 5 : ℝ) with hK
    have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 17 / 10 - Setup.γ by linarith)).const_mul
      (8 * K)
    rw [mul_zero] at h
    filter_upwards [tendsto_nat_of_tendsto h one_pos, h1] with n hn hn1
    have hn0 : (0 : ℝ) < n := by linarith
    have e : (n : ℝ) ^ 2 * (n : ℝ) ^ (-(37 / 10) : ℝ)
        = (n : ℝ) ^ (-(17 / 10 - Setup.γ)) * (n : ℝ) ^ (-Setup.γ) := by
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn0, ← Real.rpow_add hn0]
      congr 1
      push_cast
      ring
    have h9 : 0 ≤ (n : ℝ) ^ (-Setup.γ) := Real.rpow_nonneg hn0.le _
    have h10 := mul_le_mul_of_nonneg_right hn h9
    have h11 : 4 * (n : ℝ) ^ 2 * (K * (n : ℝ) ^ (-(37 / 10) : ℝ))
        = (8 * K * (n : ℝ) ^ (-(17 / 10 - Setup.γ)) * (n : ℝ) ^ (-Setup.γ)) / 2 := by
      linear_combination (4 * K) * e
    rw [h11]
    linarith
  filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8] with n g1 g2 g3 g4 g5 g6 g7 g8
  exact ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩

/-! ### The theorem -/

/-- A distribution on routings of `π` serving every request with probability at
least `1 - ε`. -/
def Serves (π : Equiv.Perm (Finset (Fin n))) (ε : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℝ) (R : ι → Routing π),
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      ∀ x, 1 - ε ≤ ∑ i, if ((R i).path x).isSome then p i else 0

theorem serves_of_one_le {π : Equiv.Perm (Finset (Fin n))} {ε : ℝ} (hε : 1 ≤ ε) :
    Serves π ε := by
  refine ⟨Unit, inferInstance, fun _ => 1, fun _ => Routing.empty π, fun _ => zero_le_one,
    by simp, fun x => ?_⟩
  simp only [Routing.empty, Option.isSome_none, Bool.false_eq_true, ite_false, sum_const_zero]
  linarith

theorem serves_of_big (hn : Big n) (hL : Setup.Large 700 (2 * Real.exp 1) (n : ℝ))
    (π : Equiv.Perm (Finset (Fin n))) {ε : ℝ} (hε : 21 * (n : ℝ) ^ (-Setup.γ) ≤ ε) :
    Serves π ε := by
  classical
  by_cases hε1 : 1 ≤ ε
  · exact serves_of_one_le hε1
  have h1000 := hn.ge
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨p, hp0, hp1, hpack, hsel⟩ :=
    Setup.exists_packing (P := cubeSetup π) (Ch := 700) (Cm := 2 * Real.exp 1) (by norm_num)
      (by positivity) (cube_hyp hn π) hL
  refine ⟨Finset (routes π), inferInstance, p, ofPacking π, hp0, hp1, fun x => ?_⟩
  set a := (n : ℝ) ^ (-Setup.γ) with ha
  have ha0 : 0 ≤ a := Real.rpow_nonneg hn0.le _
  have hxa : (cubeSetup π).x ^ (-Setup.γ) = a := rfl
  set T : Finset (routes π) := univ.filter fun E => E.1.1 = x with hT
  have hmass : ∑ E ∈ T, weight E.1
      = ∑ t ∈ routes π, weight t * (if (.inr x : Res n) ∈ res t then 1 else 0) := by
    have h := sum_cube π (.inr x) (fun _ => 1)
    simp only [mul_one] at h
    rw [← h, hT, sum_filter]
    refine sum_congr rfl fun E _ => ?_
    have : (E.1.1 = x) = ((.inr x : Res n) ∈ res E.1) := by
      rw [inr_mem_res]
      exact propext eq_comm
    simp only [this]
  have hlow : 1 - 18 / (n : ℝ) ≤ ∑ E ∈ T, weight E.1 := by
    rw [hmass]; exact token_mass (by omega) π x
  have h18 : 18 / (n : ℝ) ≤ 18 * a := by
    have h := Real.rpow_le_rpow_of_exponent_le hn1
      (show (-1 : ℝ) ≤ -Setup.γ by unfold Setup.γ; norm_num)
    rw [Real.rpow_neg_one] at h
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  have h3a : 3 * a ≤ 1 := by linarith
  have hsum : (∑ E ∈ T, weight E.1) * (1 - 3 * a)
      ≤ ∑ E ∈ T, ∑ C, if E ∈ C then p C else 0 := by
    rw [sum_mul]
    refine sum_le_sum fun E _ => ?_
    have := hsel E
    rw [hxa] at this
    exact this
  have hle : ∑ E ∈ T, ∑ C, (if E ∈ C then p C else 0)
      ≤ ∑ C, if ((ofPacking π C).path x).isSome then p C else 0 := by
    rw [sum_comm]
    refine sum_le_sum fun C _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    by_cases hpC : p C = 0
    · simp [hpC]
    have hC := hpack C hpC
    have hcard : (T.filter fun E => E ∈ C).card ≤ 1 := by
      refine card_le_one.2 fun E hE F hF => ?_
      obtain ⟨hE1, hE2⟩ := mem_filter.1 hE
      obtain ⟨hF1, hF2⟩ := mem_filter.1 hF
      by_contra hne
      have hEx := (mem_filter.1 hE1).2
      have hFx := (mem_filter.1 hF1).2
      exact disjoint_left.1 (hC hE2 hF2 hne) (show (.inr x : Res n) ∈ res E.1 from
        inr_mem_res.2 hEx.symm) (inr_mem_res.2 hFx.symm)
    rcases (T.filter fun E => E ∈ C).eq_empty_or_nonempty with h | ⟨E, hE⟩
    · rw [h, card_empty, Nat.cast_zero, zero_mul]
      split
      · exact hp0 C
      · exact le_rfl
    obtain ⟨hE1, hE2⟩ := mem_filter.1 hE
    have h := served_ofPacking hC hE2
    rw [(mem_filter.1 hE1).2] at h
    rw [ite_eq_left h]
    have : ((T.filter fun E => E ∈ C).card : ℝ) ≤ 1 := by exact_mod_cast hcard
    exact mul_le_of_le_one_left (hp0 C) this
  refine le_trans ?_ (hsum.trans hle)
  have h1 := mul_le_mul_of_nonneg_right hlow (show 0 ≤ 1 - 3 * a by linarith)
  have h2 : 0 ≤ 18 / (n : ℝ) * (3 * a) := by positivity
  nlinarith

/-- **Almost every request in an arbitrary hypercube permutation.** There is an absolute
constant `C` such that for every `n ≥ 1` and every permutation `π` of the `n`-cube some
probability distribution on routings serves each request with probability at least
`1 - C n ^ (-10⁻⁶)`. A routing uses simple paths of length at most `4 n / 3`, and no
directed edge is used by two of them. -/
theorem almost_every_request :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ π : Equiv.Perm (Finset (Fin n)),
      Serves π (C * (n : ℝ) ^ (-(1 / 1000000 : ℝ))) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_big.and eventually_large)
  refine ⟨max 21 (((N : ℝ) + 1) ^ Setup.γ), lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    fun n hn π => ?_⟩
  change Serves π (_ * (n : ℝ) ^ (-Setup.γ))
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : 0 ≤ (n : ℝ) ^ (-Setup.γ) := Real.rpow_nonneg hn0.le _
  by_cases h : N ≤ n
  · exact serves_of_big (hN n h).1 (hN n h).2 π
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hr)
  refine serves_of_one_le ?_
  have hγ : (0 : ℝ) ≤ Setup.γ := by unfold Setup.γ; norm_num
  have h1 : (n : ℝ) ^ Setup.γ ≤ ((N : ℝ) + 1) ^ Setup.γ :=
    Real.rpow_le_rpow hn0.le (by exact_mod_cast (show n ≤ N + 1 by omega)) hγ
  have h2 := mul_le_mul_of_nonneg_right (h1.trans (le_max_right 21 _)) hr
  rwa [← Real.rpow_add hn0, add_neg_cancel, Real.rpow_zero] at h2

/-- Averaging: one routing serves the corresponding fraction of any nonnegative weight. -/
theorem Serves.exists_weighted {π : Equiv.Perm (Finset (Fin n))} {ε : ℝ} (h : Serves π ε)
    (w : Finset (Fin n) → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∃ R : Routing π, (1 - ε) * ∑ x, w x ≤ ∑ x ∈ R.served, w x := by
  obtain ⟨ι, _, p, R, hp0, hp1, hx⟩ := h
  have h1 : (1 - ε) * ∑ x, w x ≤ ∑ i, p i * ∑ x ∈ (R i).served, w x := by
    have h2 : ∑ i, p i * ∑ x ∈ (R i).served, w x
        = ∑ x, (∑ i, if ((R i).path x).isSome then p i else 0) * w x := by
      simp only [Routing.served, sum_filter, mul_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
      split <;> simp
    rw [h2, mul_sum]
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hx x) (hw x)
  have hne : (univ : Finset ι).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    rw [h, sum_empty] at hp1
    exact zero_ne_one hp1
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun i => ∑ x ∈ (R i).served, w x) hne
  refine ⟨R i, h1.trans ?_⟩
  refine (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hi j (mem_univ _)) (hp0 j)).trans ?_
  rw [← sum_mul, hp1, one_mul]

/-- One routing serves all but a `C n ^ (-10⁻⁶)` fraction of the weight of any partial
permutation: weights supported on `D`, where the requests are `x → f x`. -/
theorem almost_every_partial_request :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ (D : Finset (Finset (Fin n)))
      (f : Finset (Fin n) → Finset (Fin n)), Set.InjOn f D →
      ∀ w : Finset (Fin n) → ℝ, (∀ x, 0 ≤ w x) →
        ∃ π : Equiv.Perm (Finset (Fin n)), (∀ x ∈ D, π x = f x) ∧ ∃ R : Routing π,
          (1 - C * (n : ℝ) ^ (-(1 / 1000000 : ℝ))) * ∑ x ∈ D, w x
            ≤ ∑ x ∈ R.served ∩ D, w x := by
  obtain ⟨C, hC, h⟩ := almost_every_request
  refine ⟨C, hC, fun n hn D f hf w hw => ?_⟩
  obtain ⟨g, hg⟩ := exists_equiv_extend_of_card_eq (α := Finset (Fin n))
    (β := Finset (Fin n)) (t := univ) card_univ.symm (subset_univ (D.image f)) hf
  set π : Equiv.Perm (Finset (Fin n)) :=
    g.trans (Equiv.subtypeUnivEquiv fun x => mem_univ x) with hπ
  refine ⟨π, fun x hx => hg x hx, ?_⟩
  obtain ⟨R, hR⟩ := (h n hn π).exists_weighted (fun x => if x ∈ D then w x else 0)
    (fun x => by split <;> [exact hw x; exact le_rfl])
  refine ⟨R, ?_⟩
  rwa [sum_ite_mem, sum_ite_mem, univ_inter] at hR

/-- One routing serves all but a `C n ^ (-10⁻⁶)` fraction of all `2 ^ n` requests. -/
theorem almost_every_request_card :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ π : Equiv.Perm (Finset (Fin n)),
      ∃ R : Routing π,
        (1 - C * (n : ℝ) ^ (-(1 / 1000000 : ℝ))) * 2 ^ n ≤ (R.served.card : ℝ) := by
  obtain ⟨C, hC, h⟩ := almost_every_request
  refine ⟨C, hC, fun n hn π => ?_⟩
  obtain ⟨R, hR⟩ := (h n hn π).exists_weighted (fun _ => 1) (fun _ => zero_le_one)
  refine ⟨R, ?_⟩
  simpa using hR

end SzymanskiRouting
