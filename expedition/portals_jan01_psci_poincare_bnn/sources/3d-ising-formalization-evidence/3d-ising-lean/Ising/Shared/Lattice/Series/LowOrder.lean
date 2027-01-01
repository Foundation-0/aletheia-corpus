import Ising.Shared.Lattice.Clusters.ClusterDefs
import Ising.Shared.Lattice.Series.HtLogBridge
import Ising.Shared.Lattice.Graphs.EvenDirCount
import Ising.Shared.Lattice.Series.HalfSeriesMul
import Ising.Shared.Lattice.Clusters.ClusterDegree
import Ising.Shared.Lattice.Clusters.BoxFormula

/-!
# The first coefficients of the isotropic series: `p(t) = 3 t² + O(t³)`

An even bond set whose bonds all point in one direction is empty, and an even bond set with two
bonds in each of two directions `d ≠ d'` (and none in the third) is an elementary plaquette.
Hence, in low degree, the box coefficients of `log Z` vanish on `q^k` (`k ≤ 2`) and count the
plaquettes of the box on `q u`; dividing by the volume and letting the box grow gives
`f = q u + q v + u v + O(3)`, so `p(t) = f(t, t, t) = 3 t² + O(t³)`.
-/

open Filter Topology

namespace Ising3D

/-- The coefficient of `q^a u^b v^c` in `halfSeries G` counts the even sub-bond-sets of `G` with
half-monomial `q^a u^b v^c`. -/
theorem coeff_halfSeries (G : Finset Bond) (m : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff m (halfSeries G) =
      ((evenSubsets G).filter (halfMonomial · = m)).card := by
  simp only [halfSeries, halfPoly, MvPolynomial.coeff_coe, MvPolynomial.coeff_map, map_sum,
    MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun E _ ↦ ?_
  split_ifs <;> simp_all

/-- In an even bond set, every endpoint of a bond is met by a second bond. -/
theorem exists_other_bond {E : Finset Bond} (hE : IsEvenSet E) {b : Bond} (hb : b ∈ E)
    {y : Site} (hy : b.1 = y ∨ b.1 + unitVec b.2 = y) :
    ∃ b' ∈ E, b' ≠ b ∧ (b'.1 = y ∨ b'.1 + unitVec b'.2 = y) := by
  by_contra hno
  have h1 : bondDegree E y = 1 := by
    rw [bondDegree, Finset.card_eq_one]
    refine ⟨b, Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨hb, hy⟩,
      fun b' hb' ↦ by_contra fun hne ↦ hno ?_⟩⟩
    exact ⟨b', (Finset.mem_filter.mp hb').1, hne, (Finset.mem_filter.mp hb').2⟩
  exact Nat.not_even_one (h1 ▸ hE y)

/-- An even bond set with no bonds outside the direction `d` is empty. -/
theorem eq_empty_of_halfMonomial_apply_eq_zero {E : Finset Bond} (hE : IsEvenSet E) (d : Fin 3)
    (h : ∀ i, i ≠ d → halfMonomial E i = 0) : E = ∅ := by
  have hdir : ∀ b ∈ E, b.2 = d := by
    intro b hb
    by_contra hbd
    have h0 := h b.2 hbd
    have hpos : 0 < dirCount E b.2 :=
      Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, rfl⟩⟩
    obtain ⟨a, ha⟩ := even_dirCount E hE b.2
    simp only [halfMonomial, Finsupp.coe_equivFunOnFinite_symm] at h0
    omega
  by_contra hne
  obtain ⟨b, hb, hmax⟩ := E.exists_max_image (fun b ↦ b.1 d) (Finset.ne_empty_iff_nonempty.mp hne)
  obtain ⟨b', hb', hne', h1 | h1⟩ := exists_other_bond hE hb (y := b.1 + unitVec b.2) (Or.inr rfl)
  · have := hmax b' hb'
    rw [h1, hdir b hb] at this
    simp [unitVec] at this
  · rw [hdir b hb, hdir b' hb'] at h1
    exact hne' (Prod.ext (add_right_cancel h1) ((hdir b' hb').trans (hdir b hb).symm))

/-- The cut lemma: in an even bond set, an even number of bonds join a set `S` of sites to its
complement. -/
theorem even_card_filter_cross {E : Finset Bond} (hE : IsEvenSet E) (S : Site → Prop)
    [DecidablePred S] : Even (E.filter fun b ↦ ¬(S b.1 ↔ S (b.1 + unitVec b.2))).card := by
  have key := sum_endpoints_eq_sum_bondDegree (M := ZMod 2) E fun x ↦ if S x then 1 else 0
  have hR : ∑ x ∈ sitesOf E, bondDegree E x • (if S x then (1 : ZMod 2) else 0) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      rw [nsmul_eq_mul, ZMod.natCast_eq_zero_iff_even.mpr (hE x), zero_mul]
  rw [← ZMod.natCast_eq_zero_iff_even, Finset.card_filter, Nat.cast_sum, ← hR, ← key]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  by_cases h1 : S b.1 <;> by_cases h2 : S (b.1 + unitVec b.2) <;> simp [h1, h2, h11]

/-- The elementary plaquette with lower corner `x` in the plane of the directions `d` and `d'`:
the four bonds of the unit square with corners `x`, `x + e_d`, `x + e_{d'}`, `x + e_d + e_{d'}`. -/
def plaquette (x : Site) (d d' : Fin 3) : Finset Bond :=
  {(x, d), (x + unitVec d', d), (x, d'), (x + unitVec d, d')}

/-- In an even bond set consisting of two `d`-bonds `(p, d)`, `(q, d)` with `p d' < q d'` and
two `d'`-bonds `(r, d')`, `(s, d')`, every endpoint of a `d`-bond is an endpoint of a `d'`-bond. -/
theorem meets_of_mem_pair {E : Finset Bond} (hE : IsEvenSet E) {d d' : Fin 3} (h01 : d ≠ d')
    {p q r s : Site} (hmem : ∀ b ∈ E, b = (p, d) ∨ b = (q, d) ∨ b = (r, d') ∨ b = (s, d'))
    (hp : (p, d) ∈ E) (hq : (q, d) ∈ E) (hpq : p d' < q d') {y : Site}
    (hy : p = y ∨ p + unitVec d = y ∨ q = y ∨ q + unitVec d = y) :
    r = y ∨ r + unitVec d' = y ∨ s = y ∨ s + unitVec d' = y := by
  have hc : ∀ z : Site, (z = y ∨ z + unitVec d = y) → z d' = y d' := by
    rintro z (rfl | rfl) <;> simp [unitVec, h01.symm]
  have key : ∀ b ∈ E, (b = (p, d) ∨ b = (q, d)) → (b.1 = y ∨ b.1 + unitVec b.2 = y) →
      r = y ∨ r + unitVec d' = y ∨ s = y ∨ s + unitVec d' = y := by
    intro b hb hbpq hby
    obtain ⟨b', hb', hne, hmeet⟩ := exists_other_bond hE hb hby
    rcases hmem b' hb' with rfl | rfl | rfl | rfl
    · rcases hbpq with rfl | rfl
      · exact absurd rfl hne
      · have h1 := hc q hby
        have h2 := hc p hmeet
        omega
    · rcases hbpq with rfl | rfl
      · have h1 := hc p hby
        have h2 := hc q hmeet
        omega
      · exact absurd rfl hne
    · rcases hmeet with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases hmeet with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
  rcases hy with h | h | h | h
  · exact key _ hp (Or.inl rfl) (Or.inl h)
  · exact key _ hp (Or.inl rfl) (Or.inr h)
  · exact key _ hq (Or.inr rfl) (Or.inl h)
  · exact key _ hq (Or.inr rfl) (Or.inr h)

/-- In an even bond set consisting of two `d`-bonds `(p, d)`, `(q, d)` and two `d'`-bonds, the
two `d`-bonds lie at the same `d`- and `d''`-levels (cut along `{y | y d ≤ p d, y d'' = p d''}`). -/
theorem eq_of_cut {E : Finset Bond} (hE : IsEvenSet E) {d d' d'' : Fin 3} (h01 : d ≠ d')
    (h02 : d'' ≠ d) (h12 : d'' ≠ d') {p q r s : Site}
    (hmem : ∀ b ∈ E, b = (p, d) ∨ b = (q, d) ∨ b = (r, d') ∨ b = (s, d')) (hp : (p, d) ∈ E) :
    q d = p d ∧ q d'' = p d'' := by
  by_contra hne
  have hcross : (E.filter fun b ↦ ¬((b.1 d ≤ p d ∧ b.1 d'' = p d'') ↔
      ((b.1 + unitVec b.2) d ≤ p d ∧ (b.1 + unitVec b.2) d'' = p d''))) = {(p, d)} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨hp, ?_⟩, fun b hb ↦ ?_⟩
    · simp [unitVec, h02]
    · obtain ⟨hbE, hbc⟩ := Finset.mem_filter.mp hb
      rcases hmem b hbE with rfl | rfl | rfl | rfl
      · rfl
      · simp only [unitVec, Pi.add_apply, Pi.single_apply, h02, ite_true, ite_false] at hbc
        exact absurd (by omega) hne
      · simp [unitVec, h01, h12] at hbc
      · simp [unitVec, h01, h12] at hbc
  have h := even_card_filter_cross hE fun y : Site ↦ y d ≤ p d ∧ y d'' = p d''
  rw [hcross, Finset.card_singleton] at h
  exact Nat.not_even_one h

/-- An even bond set consisting of two `d`-bonds `(p, d)`, `(q, d)` with `p d' < q d'` and two
`d'`-bonds `(r, d')`, `(s, d')` with `r d < s d` is the plaquette with corner `p`. -/
theorem eq_plaquette_of_lt {E : Finset Bond} (hE : IsEvenSet E) {d d' : Fin 3} (h01 : d ≠ d')
    {p q r s : Site} (hmem : ∀ b, b ∈ E ↔ b = (p, d) ∨ b = (q, d) ∨ b = (r, d') ∨ b = (s, d'))
    (hpq : p d' < q d') (hrs : r d < s d) : E = plaquette p d d' := by
  have hm : ∀ b ∈ E, b = (p, d) ∨ b = (q, d) ∨ b = (r, d') ∨ b = (s, d') :=
    fun b hb ↦ (hmem b).1 hb
  have hm' : ∀ b ∈ E, b = (r, d') ∨ b = (s, d') ∨ b = (p, d) ∨ b = (q, d) := fun b hb ↦ by
    rcases hm b hb with h | h | h | h <;> simp [h]
  have hpE : (p, d) ∈ E := (hmem _).2 (Or.inl rfl)
  have hqE : (q, d) ∈ E := (hmem _).2 (Or.inr (Or.inl rfl))
  have hrE : (r, d') ∈ E := (hmem _).2 (Or.inr (Or.inr (Or.inl rfl)))
  have hsE : (s, d') ∈ E := (hmem _).2 (Or.inr (Or.inr (Or.inr rfl)))
  have hD := fun y ↦ meets_of_mem_pair (y := y) hE h01 hm hpE hqE hpq
  have hC := fun y ↦ meets_of_mem_pair (y := y) hE h01.symm hm' hrE hsE hrs
  have e1 : ∀ z : Site, (z + unitVec d) d = z d + 1 := fun z ↦ by simp [unitVec]
  have e2 : ∀ z : Site, (z + unitVec d) d' = z d' := fun z ↦ by
    simp [unitVec, h01.symm]
  have e3 : ∀ z : Site, (z + unitVec d') d = z d := fun z ↦ by
    simp [unitVec, h01]
  have e4 : ∀ z : Site, (z + unitVec d') d' = z d' + 1 := fun z ↦ by simp [unitVec]
  have kd : ∀ y : Site, (r = y ∨ r + unitVec d' = y ∨ s = y ∨ s + unitVec d' = y) →
      r d = y d ∨ s d = y d := by
    rintro y (rfl | rfl | rfl | rfl) <;> simp [e3]
  have kc : ∀ y : Site, (p = y ∨ p + unitVec d = y ∨ q = y ∨ q + unitVec d = y) →
      p d' = y d' ∨ q d' = y d' := by
    rintro y (rfl | rfl | rfl | rfl) <;> simp [e2]
  have hP := hD p (Or.inl rfl)
  have hPe := hD (p + unitVec d) (Or.inr (Or.inl rfl))
  have hQ := hD q (Or.inr (Or.inr (Or.inl rfl)))
  have hR := hC r (Or.inl rfl)
  have hS := hC s (Or.inr (Or.inr (Or.inl rfl)))
  have s1 := kd p hP
  have s2 := kd _ hPe
  have s3 := kd q hQ
  have s4 := kd _ (hD (q + unitVec d) (Or.inr (Or.inr (Or.inr rfl))))
  have s5 := kc r hR
  have s6 := kc _ (hC (r + unitVec d') (Or.inr (Or.inl rfl)))
  have s7 := kc s hS
  have s8 := kc _ (hC (s + unitVec d') (Or.inr (Or.inr (Or.inr rfl))))
  rw [e1] at s2 s4
  rw [e4] at s6 s8
  have hrp : r = p := by
    rcases hP with h | h | h | h
    · exact h
    · have := congrFun h d'
      rw [e4] at this
      omega
    · have := congrFun h d
      omega
    · have := congrFun h d
      rw [e3] at this
      omega
  have hsp : s = p + unitVec d := by
    rcases hPe with h | h | h | h
    · have := congrFun h d
      rw [e1] at this
      omega
    · have := congrFun h d
      rw [e1, e3] at this
      omega
    · exact h
    · have := congrFun h d'
      rw [e2, e4] at this
      omega
  have hqp : q = p + unitVec d' := by
    rcases hQ with h | h | h | h
    · have := congrFun h d'
      omega
    · rw [← h, hrp]
    · have := congrFun h d
      omega
    · have := congrFun h d
      rw [e3] at this
      omega
  ext b
  rw [hmem, hrp, hsp, hqp]
  simp only [plaquette, Finset.mem_insert, Finset.mem_singleton]

/-- An even bond set with exactly two bonds in each of the directions `d ≠ d'` (and none in the
third direction) is an elementary plaquette. -/
theorem exists_eq_plaquette {E : Finset Bond} (hE : IsEvenSet E) {d d' : Fin 3} (hdd' : d ≠ d')
    (h : halfMonomial E = Finsupp.single d 1 + Finsupp.single d' 1) :
    ∃ x, E = plaquette x d d' := by
  have hthird : ∀ a b : Fin 3, a ≠ b → ∃ c, c ≠ a ∧ c ≠ b ∧ ∀ i, i = a ∨ i = b ∨ i = c := by
    decide
  obtain ⟨d'', h02, h12, hcover⟩ := hthird d d' hdd'
  have hcount : ∀ i, dirCount E i =
      2 * (Finsupp.single d 1 + Finsupp.single d' 1 : Fin 3 →₀ ℕ) i := by
    intro i
    rw [← h]
    simp only [halfMonomial, Finsupp.coe_equivFunOnFinite_symm]
    exact (Nat.two_mul_div_two_of_even (even_dirCount E hE i)).symm
  have hcd : dirCount E d = 2 := by simpa [Finsupp.single_apply, hdd', hdd'.symm] using hcount d
  have hcd' : dirCount E d' = 2 := by
    simpa [Finsupp.single_apply, hdd', hdd'.symm] using hcount d'
  have hcd'' : dirCount E d'' = 0 := by
    simpa [Finsupp.single_apply, h02, h12, h02.symm, h12.symm] using hcount d''
  obtain ⟨⟨p, i⟩, ⟨q, j⟩, hAB, hfd⟩ := Finset.card_eq_two.mp hcd
  obtain ⟨⟨r, k⟩, ⟨s, l⟩, hCD, hfd'⟩ := Finset.card_eq_two.mp hcd'
  have hfd'' : E.filter (fun b ↦ b.2 = d'') = ∅ := Finset.card_eq_zero.mp hcd''
  have hi : i = d := (Finset.mem_filter.mp (show (p, i) ∈ E.filter fun b ↦ b.2 = d by
    rw [hfd]; simp)).2
  have hj : j = d := (Finset.mem_filter.mp (show (q, j) ∈ E.filter fun b ↦ b.2 = d by
    rw [hfd]; simp)).2
  have hk : k = d' := (Finset.mem_filter.mp (show (r, k) ∈ E.filter fun b ↦ b.2 = d' by
    rw [hfd']; simp)).2
  have hl : l = d' := (Finset.mem_filter.mp (show (s, l) ∈ E.filter fun b ↦ b.2 = d' by
    rw [hfd']; simp)).2
  rw [hi, hj] at hfd hAB
  rw [hk, hl] at hfd' hCD
  have hmem : ∀ b, b ∈ E ↔ b = (p, d) ∨ b = (q, d) ∨ b = (r, d') ∨ b = (s, d') := by
    intro b
    constructor
    · intro hb
      rcases hcover b.2 with h2 | h2 | h2
      · have h3 : b ∈ E.filter (fun b ↦ b.2 = d) := Finset.mem_filter.mpr ⟨hb, h2⟩
        rw [hfd, Finset.mem_insert, Finset.mem_singleton] at h3
        tauto
      · have h3 : b ∈ E.filter (fun b ↦ b.2 = d') := Finset.mem_filter.mpr ⟨hb, h2⟩
        rw [hfd', Finset.mem_insert, Finset.mem_singleton] at h3
        tauto
      · have h3 : b ∈ E.filter (fun b ↦ b.2 = d'') := Finset.mem_filter.mpr ⟨hb, h2⟩
        rw [hfd''] at h3
        simp at h3
    · have hsub : ∀ c, E.filter (fun b ↦ b.2 = c) ⊆ E := fun c ↦ Finset.filter_subset _ _
      rintro (rfl | rfl | rfl | rfl)
      · exact hsub d (by rw [hfd]; simp)
      · exact hsub d (by rw [hfd]; simp)
      · exact hsub d' (by rw [hfd']; simp)
      · exact hsub d' (by rw [hfd']; simp)
  have hm : ∀ b ∈ E, b = (p, d) ∨ b = (q, d) ∨ b = (r, d') ∨ b = (s, d') :=
    fun b hb ↦ (hmem b).1 hb
  have hm' : ∀ b ∈ E, b = (r, d') ∨ b = (s, d') ∨ b = (p, d) ∨ b = (q, d) := fun b hb ↦ by
    rcases hm b hb with h | h | h | h <;> simp [h]
  obtain ⟨hq1, hq2⟩ := eq_of_cut hE hdd' h02 h12 hm ((hmem _).2 (Or.inl rfl))
  obtain ⟨hs1, hs2⟩ := eq_of_cut hE hdd'.symm h12 h02 hm' ((hmem _).2 (Or.inr (Or.inr
    (Or.inl rfl))))
  have hpq : p d' ≠ q d' := by
    intro h'
    apply hAB
    have hpq' : p = q := funext fun t ↦ by
      rcases hcover t with ht | ht | ht <;> rw [ht] <;> omega
    rw [hpq']
  have hrs : r d ≠ s d := by
    intro h'
    apply hCD
    have hrs' : r = s := funext fun t ↦ by
      rcases hcover t with ht | ht | ht <;> rw [ht] <;> omega
    rw [hrs']
  rcases lt_or_gt_of_ne hpq with hpq' | hpq' <;> rcases lt_or_gt_of_ne hrs with hrs' | hrs'
  · exact ⟨p, eq_plaquette_of_lt hE hdd' hmem hpq' hrs'⟩
  · exact ⟨p, eq_plaquette_of_lt hE hdd' (fun b ↦ by rw [hmem]; tauto) hpq' hrs'⟩
  · exact ⟨q, eq_plaquette_of_lt hE hdd' (fun b ↦ by rw [hmem]; tauto) hpq' hrs'⟩
  · exact ⟨q, eq_plaquette_of_lt hE hdd' (fun b ↦ by rw [hmem]; tauto) hpq' hrs'⟩

/-- The unit vectors are nonzero. -/
theorem unitVec_ne_zero (j : Fin 3) : unitVec j ≠ 0 := fun h ↦ by
  simpa [unitVec] using congrFun h j

/-- A sum over the four bonds of a plaquette. -/
theorem sum_plaquette {M : Type*} [AddCommMonoid M] (x : Site) {d d' : Fin 3} (h01 : d ≠ d')
    (f : Bond → M) :
    ∑ b ∈ plaquette x d d', f b =
      f (x, d) + f (x + unitVec d', d) + f (x, d') + f (x + unitVec d, d') := by
  rw [plaquette, Finset.sum_insert (by simp [unitVec_ne_zero, h01]),
    Finset.sum_insert (by simp [h01]), Finset.sum_pair (by simp [unitVec_ne_zero]), add_assoc,
    add_assoc]

/-- The degree of a site in a bond set, counted over the two endpoints of each bond. -/
theorem bondDegree_eq_sum (E : Finset Bond) (y : Site) :
    bondDegree E y = ∑ b ∈ E,
      ((if b.1 = y then 1 else 0) + if b.1 + unitVec b.2 = y then 1 else 0) := by
  rw [bondDegree, Finset.card_filter]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases h1 : b.1 = y
  · simp [h1, unitVec_ne_zero]
  · simp [h1]

/-- A plaquette is an even bond set: each of its four corners has degree `2`. -/
theorem isEvenSet_plaquette (x : Site) {d d' : Fin 3} (h01 : d ≠ d') :
    IsEvenSet (plaquette x d d') := by
  intro y
  rw [bondDegree_eq_sum, sum_plaquette x h01]
  simp only [add_right_comm x (unitVec d') (unitVec d)]
  exact ⟨(if x = y then 1 else 0) + (if x + unitVec d = y then 1 else 0) +
    (if x + unitVec d' = y then 1 else 0) + (if x + unitVec d + unitVec d' = y then 1 else 0),
    by ring⟩

/-- A plaquette in the `(d, d')` plane has half-monomial `q_d q_{d'}`. -/
theorem halfMonomial_plaquette (x : Site) {d d' : Fin 3} (h01 : d ≠ d') :
    halfMonomial (plaquette x d d') = Finsupp.single d 1 + Finsupp.single d' 1 := by
  ext i
  simp only [halfMonomial, Finsupp.coe_equivFunOnFinite_symm, dirCount, Finset.card_filter,
    sum_plaquette x h01, Finsupp.add_apply, Finsupp.single_apply]
  by_cases h1 : d = i <;> by_cases h2 : d' = i <;> simp [h1, h2]

/-- Distinct corners give distinct plaquettes. -/
theorem plaquette_injective {d d' : Fin 3} (h01 : d ≠ d') :
    Function.Injective fun x : Site ↦ plaquette x d d' := by
  intro x y hxy
  have hxy' : plaquette x d d' = plaquette y d d' := hxy
  have h1 : (x, d) ∈ plaquette y d d' := by rw [← hxy']; simp [plaquette]
  have h2 : (x, d') ∈ plaquette y d d' := by rw [← hxy']; simp [plaquette]
  simp [plaquette, h01, h01.symm] at h1 h2
  rcases h1 with h1 | h1
  · exact h1
  · rcases h2 with h2 | h2
    · exact h2
    · have := congrFun (h1.symm.trans h2) d
      simp [unitVec, h01] at this

/-- A plaquette lies in the box iff its corner `x` satisfies `0 ≤ x i < L i - [i ∈ {d, d'}]`. -/
theorem plaquette_subset_bonds_box_iff (L : Fin 3 → ℕ) (x : Site) {d d' : Fin 3}
    (h01 : d ≠ d') :
    plaquette x d d' ⊆ bonds (box L) ↔
      ∀ i, 0 ≤ x i ∧ x i < ((L i - if i = d ∨ i = d' then 1 else 0 : ℕ) : ℤ) := by
  have hb : ∀ b : Bond, b ∈ bonds (box L) ↔ b.1 ∈ box L ∧ b.1 + unitVec b.2 ∈ box L :=
    fun b ↦ by simp [bonds]
  simp only [plaquette, Finset.insert_subset_iff, Finset.singleton_subset_iff, hb, mem_box,
    ← forall_and]
  refine forall_congr' fun i ↦ ?_
  by_cases hd : i = d
  · subst hd
    simp [unitVec, h01]
    omega
  · by_cases hd' : i = d'
    · subst hd'
      simp [unitVec, hd]
      omega
    · simp [unitVec, hd, hd']

/-- The even sub-bond-sets of a box with half-monomial `q_d q_{d'}` are its plaquettes in the
`(d, d')` plane: there are `∏ i, (L i - [i ∈ {d, d'}])` of them. -/
theorem card_filter_halfMonomial_eq_mixed (L : Fin 3 → ℕ) {d d' : Fin 3} (hdd' : d ≠ d') :
    ((evenSubsets (bonds (box L))).filter
      (halfMonomial · = Finsupp.single d 1 + Finsupp.single d' 1)).card =
        ∏ i, (L i - if i = d ∨ i = d' then 1 else 0) := by
  set T : Finset Site := Fintype.piFinset fun i ↦
    Finset.Ico (0 : ℤ) ((L i - if i = d ∨ i = d' then 1 else 0 : ℕ) : ℤ) with hTdef
  have hT : ∀ x, x ∈ T ↔ plaquette x d d' ⊆ bonds (box L) := fun x ↦ by
    rw [plaquette_subset_bonds_box_iff L x hdd', hTdef, Fintype.mem_piFinset]
    simp only [Finset.mem_Ico]
  have hfilter : (evenSubsets (bonds (box L))).filter
      (halfMonomial · = Finsupp.single d 1 + Finsupp.single d' 1) =
        T.image fun x ↦ plaquette x d d' := by
    ext E
    simp only [Finset.mem_filter, mem_evenSubsets, Finset.mem_image]
    constructor
    · rintro ⟨⟨hsub, hE⟩, hm⟩
      obtain ⟨x, rfl⟩ := exists_eq_plaquette hE hdd' hm
      exact ⟨x, (hT x).2 hsub, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨(hT x).1 hx, isEvenSet_plaquette x hdd'⟩, halfMonomial_plaquette x hdd'⟩
  rw [hfilter, Finset.card_image_of_injective _ (plaquette_injective hdd'), hTdef,
    Fintype.card_piFinset]
  simp

/-- An even bond set whose half-monomial is supported in a single direction is empty. -/
theorem filter_halfMonomial_eq_empty (G : Finset Bond) {n : Fin 3 →₀ ℕ} (d : Fin 3)
    (hn : ∀ i, i ≠ d → n i = 0) (hn0 : n ≠ 0) :
    (evenSubsets G).filter (halfMonomial · = n) = ∅ := by
  refine Finset.filter_eq_empty_iff.mpr fun E hE hEn ↦ hn0 ?_
  have hE0 : E = ∅ := eq_empty_of_halfMonomial_apply_eq_zero (mem_evenSubsets.mp hE).2 d
    fun i hi ↦ by rw [hEn]; exact hn i hi
  rw [← hEn, hE0, halfMonomial_empty]

/-- In degree `≤ 3`, the logarithm of the half series agrees with the half series itself (away
from the constant term): there are no even bond sets of half-degree `1`. -/
theorem coeff_logSeries_eq_coeff_halfSeries (G : Finset Bond) {m : Fin 3 →₀ ℕ} (hm0 : m ≠ 0)
    (hm : m.degree ≤ 3) :
    MvPowerSeries.coeff m (logSeries G) = MvPowerSeries.coeff m (halfSeries G) := by
  have hc : MvPowerSeries.constantCoeff (halfSeries G - 1) = 0 := by
    rw [map_sub, map_one, constantCoeff_halfSeries, sub_self]
  have hord : (2 : ℕ∞) ≤ (halfSeries G - 1).order := by
    refine MvPowerSeries.le_order fun n hn ↦ ?_
    by_cases hn0 : n = 0
    · rw [hn0, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hc]
    · obtain ⟨d, hd⟩ : ∃ d, n d ≠ 0 := by
        by_contra h
        push Not at h
        exact hn0 (Finsupp.ext h)
      have hn2 : n.degree < 2 := by exact_mod_cast hn
      have hn' : ∀ i, i ≠ d → n i = 0 := by
        intro i hi
        have h2 : n d + n i ≤ n.degree := by
          rw [Finsupp.degree_eq_sum, ← Finset.sum_pair (Ne.symm hi)]
          exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        omega
      rw [map_sub, coeff_halfSeries, filter_halfMonomial_eq_empty G d hn' hn0,
        MvPowerSeries.coeff_one]
      simp [hn0]
  rw [logSeries, PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hc),
    finsum_eq_single _ 1 fun k hk ↦ ?_]
  · simp [MvPowerSeries.coeff_one, hm0]
  · rcases Nat.lt_or_gt_of_ne hk with hk0 | hk2
    · rw [Nat.lt_one_iff.mp hk0]
      simp
    · rw [MvPowerSeries.coeff_of_lt_order, smul_zero]
      have h1 : ((m.degree : ℕ) : ℕ∞) < k • (2 : ℕ∞) := by
        rw [nsmul_eq_mul]
        norm_cast
        omega
      exact h1.trans_le ((nsmul_le_nsmul_right hord k).trans (MvPowerSeries.le_order_pow k))

/-- `f` has no pure monomial `q_d^k` of degree `1 ≤ k ≤ 3`. -/
theorem coeff_single_htFreeEnergy (d : Fin 3) {k : ℕ} (hk0 : k ≠ 0) (hk : k ≤ 3) :
    MvPowerSeries.coeff (Finsupp.single d k) htFreeEnergy = 0 := by
  have hm0 : Finsupp.single d k ≠ 0 := Finsupp.single_ne_zero.mpr hk0
  have h : ∀ L : Fin 3 → ℕ, MvPowerSeries.coeff (2 • Finsupp.single d k) (htLog (box L)) /
      ((L 0 * L 1 * L 2 : ℕ) : ℚ) = 0 := by
    intro L
    rw [coeff_two_smul_htLog, coeff_logSeries_eq_coeff_halfSeries _ hm0 (by simpa using hk),
      coeff_halfSeries, filter_halfMonomial_eq_empty _ d
        (fun i hi ↦ by simp [Ne.symm hi]) hm0]
    simp
  show limUnder atTop _ = 0
  simp only [h]
  exact tendsto_const_nhds.limUnder_eq

/-- The coefficient of `q_d q_{d'}` (`d ≠ d'`) in `f` is `1`: one plaquette per site. -/
theorem coeff_mixed_htFreeEnergy {d d' : Fin 3} (hdd' : d ≠ d') :
    MvPowerSeries.coeff (Finsupp.single d 1 + Finsupp.single d' 1) htFreeEnergy = 1 := by
  have hm0 : Finsupp.single d 1 + Finsupp.single d' 1 ≠ 0 := fun h ↦ by
    simpa [Finsupp.single_apply, Ne.symm hdd'] using DFunLike.congr_fun h d
  have hdeg : (Finsupp.single d 1 + Finsupp.single d' 1).degree ≤ 3 := by simp
  have hlim : ∀ δ : ℕ, δ ≤ 1 → Tendsto (fun n : ℕ ↦ ((n - δ : ℕ) : ℚ) / n) atTop (𝓝 1) := by
    intro δ hδ
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℚ) - δ / n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℚ)))
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Nat.cast_sub (by omega)]
    field_simp
  have h : ∀ L : Fin 3 → ℕ,
      MvPowerSeries.coeff (2 • (Finsupp.single d 1 + Finsupp.single d' 1)) (htLog (box L)) /
        ((L 0 * L 1 * L 2 : ℕ) : ℚ) =
          ∏ i, (((L i - if i = d ∨ i = d' then 1 else 0 : ℕ) : ℚ) / (L i : ℚ)) := by
    intro L
    rw [coeff_two_smul_htLog, coeff_logSeries_eq_coeff_halfSeries _ hm0 hdeg, coeff_halfSeries,
      card_filter_halfMonomial_eq_mixed L hdd', ← Fin.prod_univ_three L, Nat.cast_prod,
      Nat.cast_prod, Finset.prod_div_distrib]
  show limUnder atTop _ = 1
  simp only [h]
  refine Tendsto.limUnder_eq ?_
  rw [show (1 : ℚ) = ∏ _i : Fin 3, (1 : ℚ) by simp]
  refine tendsto_finsetProd _ fun i _ ↦ ?_
  exact (hlim _ (by split_ifs <;> omega)).comp
    (tendsto_atTop_atTop_of_monotone (Function.monotone_eval i) fun b ↦ ⟨fun _ ↦ b, le_rfl⟩)

/-- The coefficient of `t^n` in `p(t) = f(t, t, t)` is the sum of the coefficients of `f` of total
degree `n`. -/
theorem coeff_isotropicSeries (n : ℕ) (s : Finset (Fin 3 →₀ ℕ))
    (hs : ∀ m, m ∈ s ↔ m.degree = n) :
    PowerSeries.coeff n isotropicSeries = ∑ m ∈ s, MvPowerSeries.coeff m htFreeEnergy := by
  have hu : ∀ x : Unit →₀ ℕ, x.degree = x () := fun x ↦ by simp [Finsupp.degree_eq_sum]
  rw [isotropicSeries, PowerSeries.coeff_def (s := Finsupp.single () n) (by simp),
    MvPowerSeries.coeff_rename]
  refine Finset.sum_congr (Finset.ext fun m ↦ ?_) fun _ _ ↦ rfl
  rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff, hs]
  constructor
  · intro h
    rw [← Finsupp.degree_mapDomain (fun _ : Fin 3 ↦ ()), h, Finsupp.degree_single]
  · intro h
    ext
    rw [← hu, Finsupp.degree_mapDomain, h]
    simp

/-- `[t] p = 0`: there is no even bond set with two bonds. -/
theorem coeff_one_isotropicSeries : PowerSeries.coeff 1 isotropicSeries = 0 := by
  rw [coeff_isotropicSeries 1 {Finsupp.single 0 1, Finsupp.single 1 1, Finsupp.single 2 1}]
  · refine Finset.sum_eq_zero fun m hm ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> exact coeff_single_htFreeEnergy _ one_ne_zero (by norm_num)
  · intro m
    simp only [Finset.mem_insert, Finset.mem_singleton, Finsupp.ext_iff, Fin.forall_fin_succ,
      Finsupp.degree_eq_sum, Fin.sum_univ_three, Finsupp.single_apply]
    simp
    omega

/-- `[t²] p = 3`: one elementary plaquette per site in each of the three coordinate planes. -/
theorem coeff_two_isotropicSeries : PowerSeries.coeff 2 isotropicSeries = 3 := by
  rw [coeff_isotropicSeries 2 {Finsupp.single 0 2, Finsupp.single 1 2, Finsupp.single 2 2,
    Finsupp.single 0 1 + Finsupp.single 1 1, Finsupp.single 0 1 + Finsupp.single 2 1,
    Finsupp.single 1 1 + Finsupp.single 2 1}]
  · rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
      Finset.sum_insert, Finset.sum_singleton,
      coeff_single_htFreeEnergy 0 two_ne_zero (by norm_num),
      coeff_single_htFreeEnergy 1 two_ne_zero (by norm_num),
      coeff_single_htFreeEnergy 2 two_ne_zero (by norm_num), coeff_mixed_htFreeEnergy (by decide),
      coeff_mixed_htFreeEnergy (by decide), coeff_mixed_htFreeEnergy (by decide)]
    · norm_num
    all_goals simp [Finsupp.ext_iff, Fin.forall_fin_succ, Finsupp.single_apply]
  · intro m
    simp only [Finset.mem_insert, Finset.mem_singleton, Finsupp.ext_iff, Fin.forall_fin_succ,
      Finsupp.degree_eq_sum, Fin.sum_univ_three, Finsupp.single_apply, Finsupp.add_apply]
    simp
    omega

/-- The isotropic series is not zero. -/
theorem isotropicSeries_ne_zero : isotropicSeries ≠ 0 := by
  intro h
  have h2 := coeff_two_isotropicSeries
  rw [h, map_zero] at h2
  norm_num at h2

end Ising3D
