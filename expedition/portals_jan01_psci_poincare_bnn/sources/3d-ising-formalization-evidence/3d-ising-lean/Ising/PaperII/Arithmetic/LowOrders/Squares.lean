import Ising.PaperII.Arithmetic.LowOrders.HighTemperature
import Ising.Shared.Lattice.Series.TendstoIsoCoeff
import Ising.Shared.Strips.Bonds.BondComponents

set_option autoImplicit false

/-!
# Paper II, stage P2V: the count of elementary squares

Source: `appendices/C-series-expansions.tex`, l.50-57 (C.12) of the paper in
`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`: an independent check of the coefficient
`3` of `tanh⁴ K` in (eq:ht-pressure).

A bond `(x, d)` is the pair `{x, x + e_d}`; `bondDegree E x` is the number of bonds of `E` at `x`;
`IsEvenSet E` says that every site has even degree in the finite bond set `E`; `sitesOf E` is the
set of end points. `p2V_isSquare E`: `E` consists of the four bonds of a unit square.

* `p2V_ht_expansion`: summing over the spins of a box retains only the subgraphs in which every
  vertex has even degree;
* `p2V_shortest_cycles`: a nonempty even bond set of `ℤ³` has at least four bonds, and those with
  four bonds are the elementary squares;
* `p2V_square_four`, `p2V_squares_at`: a square has four vertices, and each vertex belongs to twelve
  squares;
* `p2V_square_coeff`: for every box the polynomial `Σ_E t^{|E|/2}`, `t = tanh² K`, and its logarithm
  are `1 + N t² + …` and `N t² + …` with the number `N` of squares in the box;
* `p2V_square_check`: `N/V → 12/4 = 3`, the coefficient of `tanh⁴ K` in the pressure.
-/

open Filter Topology

namespace Ising3D

/-! ### The expansion over even subgraphs -/

/-- **C.12** (l.50-52): "The high-temperature expansion over edge subsets … Summing over the spins
retains only those subgraphs in which every vertex has even degree." For a box of `ℤ³` with free
boundary conditions and zero field, `Z = 2^V (cosh K)^{|bonds|} Σ_E (tanh K)^{|E|}`, the sum over
the sets `E` of bonds of the box in which every vertex has even degree. -/
theorem p2V_ht_expansion (L : Fin 3 → ℕ) (K : ℝ) :
    partitionFn (box L) (fun _ ↦ K) 0 =
      2 ^ (box L).card * Real.cosh K ^ (bonds (box L)).card *
        ∑ E ∈ (bonds (box L)).powerset.filter (fun E ↦ ∀ x ∈ box L, Even (bondDegree E x)),
          Real.tanh K ^ E.card := by
  rw [partitionFn_eq_htPolynomial, Finset.prod_const, htPolynomial, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun E _ ↦ ?_
  simp

/-! ### The shortest cycles -/

/-- `E` is an elementary square of `ℤ³`: the four bonds of the unit square with lower corner `x` in
the plane of two axis directions `d < d'`. -/
def p2V_isSquare (E : Finset Bond) : Prop :=
  ∃ (x : Site) (d d' : Fin 3), d < d' ∧ E = plaquette x d d'

/-- The plaquette does not depend on the order of the two directions. -/
theorem p2V_plaquette_comm (x : Site) (d d' : Fin 3) : plaquette x d d' = plaquette x d' d := by
  ext b
  simp only [plaquette, Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- **C.12** (l.53-54): "On the infinite simple cubic lattice the shortest cycles are elementary
squares": a nonempty finite set of bonds in which every vertex has even degree has at least four
bonds, and it has exactly four if and only if it is an elementary square. -/
theorem p2V_shortest_cycles (E : Finset Bond) (hE : IsEvenSet E) (hne : E ≠ ∅) :
    4 ≤ E.card ∧ (E.card = 4 ↔ p2V_isSquare E) := by
  have hcard := card_eq_two_mul_degree_halfMonomial E hE
  obtain ⟨d, hd⟩ : ∃ d, halfMonomial E d ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (eq_empty_of_halfMonomial_apply_eq_zero hE 0 fun i _ ↦ h i)
  obtain ⟨d', hdd', hd'⟩ : ∃ d', d' ≠ d ∧ halfMonomial E d' ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (eq_empty_of_halfMonomial_apply_eq_zero hE d h)
  have hpair : ∀ m : Fin 3 →₀ ℕ, m d + m d' ≤ m.degree := by
    intro m
    rw [Finsupp.degree_eq_sum, ← Finset.sum_pair hdd'.symm]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hp := hpair (halfMonomial E)
  refine ⟨by omega, fun h4 ↦ ?_, ?_⟩
  · have hm : halfMonomial E = Finsupp.single d 1 + Finsupp.single d' 1 := by
      ext i
      rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
      by_cases h1 : d = i
      · subst h1
        simp only [hdd', ↓reduceIte]
        omega
      · by_cases h2 : d' = i
        · subst h2
          simp only [h1, ↓reduceIte]
          omega
        · simp only [h1, h2, ↓reduceIte, add_zero]
          have h3 : halfMonomial E d + halfMonomial E d' + halfMonomial E i ≤
              (halfMonomial E).degree := by
            rw [Finsupp.degree_eq_sum, add_assoc, ← Finset.sum_pair h2,
              ← Finset.sum_insert (by simp [h1, hdd'.symm])]
            exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          omega
    obtain ⟨x, hx⟩ := exists_eq_plaquette hE hdd'.symm hm
    rcases lt_or_gt_of_ne hdd' with h | h
    · exact ⟨x, d', d, h, by rw [hx, p2V_plaquette_comm]⟩
    · exact ⟨x, d, d', h, hx⟩
  · rintro ⟨x, a, b, hab, rfl⟩
    rw [hcard, halfMonomial_plaquette x hab.ne]
    simp

/-! ### Squares and vertices -/

/-- The vertices of a square are its four corners. -/
theorem p2V_sitesOf_plaquette (x : Site) (d d' : Fin 3) : sitesOf (plaquette x d d') =
    {x, x + unitVec d, x + unitVec d', x + unitVec d + unitVec d'} := by
  ext y
  simp only [mem_sitesOf_iff, plaquette, Finset.mem_insert, Finset.mem_singleton,
    exists_eq_or_imp, exists_eq_left, add_right_comm x (unitVec d') (unitVec d)]
  constructor
  · rintro ((h | h) | (h | h) | (h | h) | (h | h)) <;> simp [← h]
  · rintro (rfl | rfl | rfl | rfl) <;> simp

/-- **C.12** (l.54-55): "each square has four vertices". -/
theorem p2V_square_four (E : Finset Bond) (hE : p2V_isSquare E) : (sitesOf E).card = 4 := by
  obtain ⟨x, d, d', hdd', rfl⟩ := hE
  have hu : ∀ a b : Fin 3, unitVec a b = if b = a then 1 else 0 := fun a b ↦ by
    rw [unitVec, Pi.single_apply]
  have hne := hdd'.ne
  rw [p2V_sitesOf_plaquette, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_pair]
  · intro h
    have h1 := congrFun h d
    simp [hu, hne] at h1
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor <;> intro h
    · have h1 := congrFun h d
      simp [hu, hne] at h1
    · have h1 := congrFun h d'
      simp [hu] at h1
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 := congrFun h d
      simp [hu] at h1
    · have h1 := congrFun h d'
      simp [hu] at h1
    · have h1 := congrFun h d
      simp [hu, hne] at h1

/-- The plane of a square determines its two directions. -/
theorem p2V_directions_eq (a b c d : Fin 3) (hab : a < b) (hcd : c < d)
    (h : (Finsupp.single a 1 + Finsupp.single b 1 : Fin 3 →₀ ℕ) =
      Finsupp.single c 1 + Finsupp.single d 1) : a = c ∧ b = d := by
  have h1 : ∀ i, (if a = i then 1 else 0) + (if b = i then 1 else 0) =
      (if c = i then 1 else 0) + if d = i then 1 else 0 := by
    intro i
    have h3 := DFunLike.congr_fun h i
    simpa only [Finsupp.add_apply, Finsupp.single_apply] using h3
  clear h
  revert a b c d
  decide

/-- **C.12** (l.54): "Each vertex belongs to twelve such squares": for every site `v` of `ℤ³` the
set of elementary squares with `v` among their vertices has exactly twelve elements. -/
theorem p2V_squares_at (v : Site) :
    {E : Finset Bond | p2V_isSquare E ∧ v ∈ sitesOf E}.ncard = 12 := by
  have hu : ∀ a b : Fin 3, unitVec a b = if b = a then 1 else 0 := fun a b ↦ by
    rw [unitVec, Pi.single_apply]
  set T : Finset (Fin 3 × Fin 3 × Fin 2 × Fin 2) := Finset.univ.filter fun q ↦ q.1 < q.2.1 with hT
  set f : Fin 3 × Fin 3 × Fin 2 × Fin 2 → Finset Bond := fun q ↦
    plaquette (v - ((q.2.2.1 : ℕ) : ℤ) • unitVec q.1 - ((q.2.2.2 : ℕ) : ℤ) • unitVec q.2.1)
      q.1 q.2.1 with hf
  have himg : {E : Finset Bond | p2V_isSquare E ∧ v ∈ sitesOf E} = f '' (T : Set _) := by
    ext E
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, hT, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨x, d, d', hdd', rfl⟩, hv⟩
      rw [p2V_sitesOf_plaquette] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact ⟨(d, d', 0, 0), hdd', by simp [hf]⟩
      · exact ⟨(d, d', 1, 0), hdd', by simp [hf]⟩
      · exact ⟨(d, d', 0, 1), hdd', by simp [hf]⟩
      · refine ⟨(d, d', 1, 1), hdd', ?_⟩
        simp only [hf]
        congr 1
        simp only [Fin.val_one, Nat.cast_one, one_smul]
        abel
    · rintro ⟨⟨d, d', s, r⟩, hdd', rfl⟩
      refine ⟨⟨_, d, d', hdd', rfl⟩, ?_⟩
      simp only [hf, p2V_sitesOf_plaquette, Finset.mem_insert, Finset.mem_singleton]
      fin_cases s <;> fin_cases r
      · simp
      · simp
      · simp
      · refine Or.inr (Or.inr (Or.inr ?_))
        simp only [Nat.cast_one, one_smul]
        abel
  have hinj : Set.InjOn f T := by
    rintro ⟨a, b, s, r⟩ h1 ⟨c, d, s', r'⟩ h2 h
    simp only [hT, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at h1 h2
    simp only [hf] at h
    have hm := congrArg halfMonomial h
    rw [halfMonomial_plaquette _ h1.ne, halfMonomial_plaquette _ h2.ne] at hm
    have hab := p2V_directions_eq a b c d h1 h2 hm
    obtain ⟨rfl, rfl⟩ := hab
    have hx := plaquette_injective h1.ne h
    have e1 := congrFun hx a
    have e2 := congrFun hx b
    have hba : b ≠ a := h1.ne'
    simp only [Pi.sub_apply, Pi.smul_apply, hu, smul_eq_mul, ↓reduceIte, h1.ne, hba] at e1 e2
    have hs : s = s' := Fin.ext (by omega)
    have hr : r = r' := Fin.ext (by omega)
    rw [hs, hr]
  rw [himg, Set.InjOn.ncard_image hinj, Set.ncard_coe_finset]
  decide

/-! ### The number of squares in a box and the coefficient of `tanh⁴ K` -/

open Classical in
/-- The number of elementary squares all of whose bonds lie in the bond set `G`. -/
noncomputable def p2V_numSquares (G : Finset Bond) : ℕ := (G.powerset.filter p2V_isSquare).card

/-- The polynomial `Σ_E t^{|E|/2}` over the even subgraphs `E ⊆ G` (`isoPoly G`, `t = tanh² K`) is
`1 + N t² + O(t³)`, and its logarithm is `N t² + O(t³)`, where `N` is the number of elementary
squares in `G`. -/
theorem p2V_square_coeff (G : Finset Bond) :
    ((isoPoly G).coeff 0 = 1 ∧ (isoPoly G).coeff 1 = 0 ∧
        (isoPoly G).coeff 2 = p2V_numSquares G) ∧
      PowerSeries.coeff 2 (PowerSeries.logOf
        (((isoPoly G).map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ)) =
          p2V_numSquares G := by
  have hcoeff : ∀ n, (isoPoly G).coeff n =
      ((evenSubsets G).filter fun E ↦ n = E.card / 2).card := by
    intro n
    rw [isoPoly, Polynomial.finsetSum_coeff, Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl fun E _ ↦ Polynomial.coeff_X_pow _ _
  have h1 : (isoPoly G).coeff 1 = 0 := by
    rw [hcoeff, Finset.filter_eq_empty_iff.2, Finset.card_empty, Nat.cast_zero]
    intro E hE h
    have hE' := (mem_evenSubsets.1 hE).2
    rcases eq_or_ne E ∅ with rfl | hne
    · simp at h
    · have := (p2V_shortest_cycles E hE' hne).1
      omega
  have h2 : (isoPoly G).coeff 2 = p2V_numSquares G := by
    classical
    rw [hcoeff, p2V_numSquares]
    refine congrArg (fun F : Finset (Finset Bond) ↦ (F.card : ℤ)) ?_
    ext E
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset, mem_evenSubsets]
    constructor
    · rintro ⟨⟨hs, hE⟩, h⟩
      refine ⟨hs, ?_⟩
      have hne : E ≠ ∅ := by
        rintro rfl
        simp at h
      obtain ⟨a, ha⟩ := isoPoly_even_card hE
      exact (p2V_shortest_cycles E hE hne).2.1 (by omega)
    · rintro ⟨hs, hq⟩
      obtain ⟨x, d, d', hdd', rfl⟩ := hq
      have hE := isEvenSet_plaquette x hdd'.ne
      have hne : plaquette x d d' ≠ ∅ := Finset.ne_empty_of_mem (a := (x, d)) (by simp [plaquette])
      have h4 := (p2V_shortest_cycles _ hE hne).2.2 ⟨x, d, d', hdd', rfl⟩
      exact ⟨⟨hs, hE⟩, by rw [h4]⟩
  refine ⟨⟨coeff_zero_isoPoly G, h1, h2⟩, ?_⟩
  have h0 : ((isoPoly G).map (Int.castRingHom ℚ)).coeff 0 = 1 := by
    rw [Polynomial.coeff_map, coeff_zero_isoPoly, map_one]
  have h := p2B_coeff_log ((isoPoly G).map (Int.castRingHom ℚ)) h0 2
  rw [(p2J_cubic_log _ h0).2.1, Polynomial.coeff_map, Polynomial.coeff_map, h1, h2, map_zero] at h
  simp only [Nat.cast_ofNat, smul_eq_mul, eq_intCast, Int.cast_natCast] at h
  linarith

/-- The number of elementary squares in a box: in each of the three coordinate planes
`(L_d - 1)(L_{d'} - 1) L_{d''}`. -/
theorem p2V_numSquares_box (L : Fin 3 → ℕ) : p2V_numSquares (bonds (box L)) =
    ∑ p ∈ (Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p ↦ p.1 < p.2),
      ∏ i, (L i - if i = p.1 ∨ i = p.2 then 1 else 0) := by
  classical
  have h : (bonds (box L)).powerset.filter p2V_isSquare =
      ((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun p ↦ p.1 < p.2).biUnion fun p ↦
        (evenSubsets (bonds (box L))).filter
          (halfMonomial · = Finsupp.single p.1 1 + Finsupp.single p.2 1) := by
    ext E
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_univ,
      true_and, mem_evenSubsets]
    constructor
    · rintro ⟨hs, x, d, d', hdd', rfl⟩
      exact ⟨(d, d'), hdd', ⟨hs, isEvenSet_plaquette x hdd'.ne⟩, halfMonomial_plaquette x hdd'.ne⟩
    · rintro ⟨⟨d, d'⟩, hdd', ⟨hs, hE⟩, hm⟩
      obtain ⟨x, rfl⟩ := exists_eq_plaquette hE (ne_of_lt hdd') hm
      exact ⟨hs, x, d, d', hdd', rfl⟩
  rw [p2V_numSquares]
  refine (congrArg Finset.card h).trans ?_
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    exact card_filter_halfMonomial_eq_mixed L (ne_of_lt (Finset.mem_filter.1 hp).2)
  · rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd hne
    have hab' : a < b := (Finset.mem_filter.1 (Finset.mem_coe.1 hab)).2
    have hcd' : c < d := (Finset.mem_filter.1 (Finset.mem_coe.1 hcd)).2
    rw [Function.onFun, Finset.disjoint_left]
    intro E h1 h2
    have hm := (Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2
    obtain ⟨rfl, rfl⟩ := p2V_directions_eq a b c d hab' hcd' hm
    exact hne rfl

/-- **C.12** (l.50-57), the check of the coefficient of `tanh⁴ K` in (eq:ht-pressure). "Each vertex
belongs to twelve such squares, and each square has four vertices. This gives the coefficient
`12/4 = 3` after the factors of `cosh K` have been extracted."

(1) Each site lies on twelve squares and each square has four vertices; (2) the number of squares
per site of a box tends to `12/4`; (3) for every box, this number times `V` is the coefficient of
`t² = tanh⁴ K` in `log Σ_E (tanh K)^{|E|}`, the logarithm of `Z/(2^V (cosh K)^{|bonds|})`; (4) hence
the coefficient of `t²` in the limiting series is `12/4 = 3`. The proof of (4) does not use the
library's value `coeff_two_isotropicSeries`. -/
theorem p2V_square_check :
    ((∀ v : Site, {E : Finset Bond | p2V_isSquare E ∧ v ∈ sitesOf E}.ncard = 12) ∧
        ∀ E : Finset Bond, p2V_isSquare E → (sitesOf E).card = 4) ∧
      Tendsto (fun L : Fin 3 → ℕ ↦ (p2V_numSquares (bonds (box L)) : ℝ) /
        ((L 0 * L 1 * L 2 : ℕ) : ℝ)) atTop (𝓝 (12 / 4)) ∧
      (∀ L : Fin 3 → ℕ, PowerSeries.coeff 2 (PowerSeries.logOf
        (((isoPoly (bonds (box L))).map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ)) =
          p2V_numSquares (bonds (box L))) ∧
      ((PowerSeries.coeff 2 isotropicSeries : ℚ) : ℝ) = 12 / 4 ∧ (12 / 4 : ℝ) = 3 := by
  have hlim1 : ∀ δ : ℕ, δ ≤ 1 → Tendsto (fun n : ℕ ↦ ((n - δ : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    intro δ hδ
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - δ / n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Nat.cast_sub (by omega)]
    field_simp
  have hlim : Tendsto (fun L : Fin 3 → ℕ ↦ (p2V_numSquares (bonds (box L)) : ℝ) /
      ((L 0 * L 1 * L 2 : ℕ) : ℝ)) atTop (𝓝 (12 / 4)) := by
    have h : ∀ L : Fin 3 → ℕ, (p2V_numSquares (bonds (box L)) : ℝ) / ((L 0 * L 1 * L 2 : ℕ) : ℝ) =
        ∑ p ∈ (Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p ↦ p.1 < p.2),
          ∏ i, (((L i - if i = p.1 ∨ i = p.2 then 1 else 0 : ℕ) : ℝ) / (L i : ℝ)) := by
      intro L
      rw [p2V_numSquares_box, ← Fin.prod_univ_three L, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Nat.cast_prod, Nat.cast_prod, Finset.prod_div_distrib]
    simp only [h]
    have h3 : (12 / 4 : ℝ) = ∑ _p ∈ (Finset.univ : Finset (Fin 3 × Fin 3)).filter
        (fun p ↦ p.1 < p.2), ∏ _i : Fin 3, (1 : ℝ) := by
      rw [Finset.prod_const_one, Finset.sum_const,
        show ((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun p ↦ p.1 < p.2).card = 3 by decide]
      norm_num
    rw [h3]
    refine tendsto_finsetSum _ fun p _ ↦ tendsto_finsetProd _ fun i _ ↦ ?_
    exact (hlim1 _ (by split_ifs <;> omega)).comp
      (tendsto_atTop_atTop_of_monotone (Function.monotone_eval i) fun b ↦ ⟨fun _ ↦ b, le_rfl⟩)
  refine ⟨⟨p2V_squares_at, p2V_square_four⟩, hlim, fun L ↦ (p2V_square_coeff _).2, ?_,
    by norm_num⟩
  refine tendsto_nhds_unique (tendsto_coeff_rename_logSeries_box 2) (hlim.congr fun L ↦ ?_)
  rw [rename_logSeries, ← PowerSeries.logOf_eq, (p2V_square_coeff _).2, Rat.cast_natCast]

end Ising3D
