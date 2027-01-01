import Ising.Shared.Pressure.Curvature.Factor
import Ising.Shared.Pressure.Curvature.Toggle

/-!
# θ-curvature: plaquettes, cubes and the variance floor on a lattice

A region `Λ` of an abelian group `G` with three unit steps `e d` (nonzero, pairwise sums
nonzero, injective) and a parity character `χ : G →+ ZMod 2` with `χ(e d) = 1`; examples are
`ℤ³` and the even tori `(ℤ/L)³`. Let `I` be a set of lower corners `x` whose whole unit cube
`x + Σ_{d ∈ S} e_d` (`S ⊆ {0, 1, 2}`) lies in `Λ`.

* The even subgraphs form a group under symmetric difference (`curvTheta_even_closed`) and
  contain the plaquettes of `Λ` (`curvTheta_plaq_mem`).
* Plaquettes of the same orientation and the same parity are edge-disjoint
  (`curvTheta_plaq_disjoint`; the checkerboard selection).
* The four side faces of the cube above a plaquette `p` each contain exactly one edge of `p`
  and lie in the twelve cube edges, of total activity `Q²`; by the toggle injection `p` is
  empty, and also full, with probability at least `Q² / 16`, and so the two-point variance of
  `p` has average at least `κ Q² / 8` with `κ = (a_i + a_j)² q_i q_j / (1 + q_i q_j)²`
  (`curvTheta_plaq_avg`).
* Conditional variance over the two parity classes gives
  `Var(a · n) ≥ |I| Q³ (a_i + a_j)² / 64` for each orientation (`curvTheta_orient`), and the
  three orientations give `Var(a · n) ≥ |I| Q³ |a|² / 192` (`curvTheta_lattice_var`).
-/

open Filter Topology
open scoped symmDiff

namespace Ising3D

noncomputable section

/-! ### Finite sets -/

section Generic

variable {β : Type*} [DecidableEq β]

/-- `|X ∆ Y| + 2 |X ∩ Y| = |X| + |Y|`. -/
theorem curvTheta_card_symmDiff (X Y : Finset β) :
    (X ∆ Y).card + 2 * (X ∩ Y).card = X.card + Y.card := by
  have h1 := Finset.card_sdiff_add_card_inter X Y
  have h2 := Finset.card_sdiff_add_card_inter Y X
  rw [Finset.inter_comm] at h2
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  omega

/-- Filtering commutes with symmetric difference. -/
theorem curvTheta_filter_symmDiff (X Y : Finset β) (p : β → Prop) [DecidablePred p] :
    (X ∆ Y).filter p = X.filter p ∆ Y.filter p := by
  ext b
  simp only [Finset.mem_filter, Finset.mem_symmDiff]
  tauto

/-- For nonpositive weights, the weight of the set of entries of a list is at least the sum
over the list (repeated entries count once on the left). -/
theorem curvTheta_ell_toFinset_ge {u : β → ℝ} (l : List β) (hu : ∀ x ∈ l, u x ≤ 0) :
    (l.map u).sum ≤ curvTheta_ell u l.toFinset := by
  induction l with
  | nil => simp [curvTheta_ell]
  | cons a l ih =>
    have hl : ∀ x ∈ l, u x ≤ 0 := fun x hx ↦ hu x (List.mem_cons_of_mem a hx)
    have ha : u a ≤ 0 := hu a (by simp)
    have h := ih hl
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases hm : a ∈ l.toFinset
    · rw [Finset.insert_eq_of_mem hm]
      linarith
    · unfold curvTheta_ell at h ⊢
      rw [Finset.sum_insert hm]
      linarith

end Generic

/-- A product over `Fin 3` taken in the order of three distinct indices. -/
theorem curvTheta_prod_three {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (f : Fin 3 → ℝ) : ∏ d, f d = f i * f j * f k := by
  have hi : i ∉ ({j, k} : Finset (Fin 3)) := by simp [hij, hik]
  have huniv : (Finset.univ : Finset (Fin 3)) = {i, j, k} := by
    symm
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem hi, Finset.card_pair hjk]
    rfl
  rw [huniv, Finset.prod_insert hi, Finset.prod_pair hjk, mul_assoc]

/-- Averages are linear in sums of observables. -/
theorem curvTheta_avg_sum {α ι : Type*} (𝒜 : Finset (Finset α)) (u : α → ℝ) (I : Finset ι)
    (f : ι → Finset α → ℝ) :
    curvTheta_avg 𝒜 u (fun A ↦ ∑ r ∈ I, f r A) = ∑ r ∈ I, curvTheta_avg 𝒜 u (f r) := by
  unfold curvTheta_avg
  rw [← Finset.sum_div]
  congr 1
  simp only [Finset.sum_mul]
  exact Finset.sum_comm

/-- The two-point weight `κ = (a_i + a_j)² q_i q_j / (1 + q_i q_j)²` is at least
`(a_i + a_j)² Q / 4` on the orthant `θ < 0`. -/
theorem curvTheta_kappa_ge {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (θ a : Fin 3 → ℝ) (hθ : ∀ d, θ d < 0) :
    (a i + a j) ^ 2 * curvTheta_Q θ / 4 ≤
      (a i + a j) ^ 2 * Real.exp (θ i + θ j) / (1 + Real.exp (θ i + θ j)) ^ 2 := by
  have hy0 : 0 < Real.exp (θ i + θ j) := Real.exp_pos _
  have hy1 : Real.exp (θ i + θ j) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hθ i, hθ j])
  have hQ : curvTheta_Q θ ≤ Real.exp (θ i + θ j) := by
    rw [curvTheta_Q, curvTheta_prod_three hij hik hjk, Real.exp_add]
    have hk : Real.exp (θ k) ≤ 1 := Real.exp_le_one_iff.2 (hθ k).le
    have : 0 < Real.exp (θ i) * Real.exp (θ j) := by positivity
    nlinarith
  have hA : 0 ≤ (a i + a j) ^ 2 := sq_nonneg _
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  have h1 : (1 + Real.exp (θ i + θ j)) ^ 2 ≤ 4 := by nlinarith
  have h2 : (a i + a j) ^ 2 * curvTheta_Q θ * (1 + Real.exp (θ i + θ j)) ^ 2 ≤
      (a i + a j) ^ 2 * Real.exp (θ i + θ j) * 4 := by
    have := mul_le_mul hQ h1 (by positivity) hy0.le
    nlinarith
  linarith

/-! ### Lattices -/

section Lattice

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {e : Fin 3 → G}

/-- Membership in the bonds of a region. -/
theorem curvTheta_mem_bonds {Λ : Finset G} {b : G × Fin 3} :
    b ∈ curvTheta_bonds e Λ ↔ b.1 ∈ Λ ∧ b.1 + e b.2 ∈ Λ := by
  simp [curvTheta_bonds]

/-- Without loops, the degree is the number of bonds starting at `x` plus the number of bonds
ending at `x`. -/
theorem curvTheta_deg_eq (he0 : ∀ a, e a ≠ 0) (E : Finset (G × Fin 3)) (x : G) :
    curvTheta_deg e E x =
      (E.filter fun b ↦ b.1 = x).card + (E.filter fun b ↦ b.1 + e b.2 = x).card := by
  unfold curvTheta_deg
  rw [Finset.filter_or, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_filter]
  intro b _ h1 h2
  rw [h1] at h2
  exact he0 b.2 (add_eq_left.1 h2)

/-- The even subgraphs of a region form a group under symmetric difference. -/
theorem curvTheta_even_closed (Λ : Finset G) : curvTheta_Closed (curvTheta_even e Λ) := by
  intro A hA B hB
  rw [curvTheta_even, Finset.mem_filter, Finset.mem_powerset] at hA hB ⊢
  refine ⟨?_, fun x hx ↦ ?_⟩
  · intro b hb
    rcases Finset.mem_symmDiff.1 hb with h | h
    · exact hA.1 h.1
    · exact hB.1 h.1
  · have h := curvTheta_card_symmDiff (A.filter fun b ↦ b.1 = x ∨ b.1 + e b.2 = x)
      (B.filter fun b ↦ b.1 = x ∨ b.1 + e b.2 = x)
    have hA' := hA.2 x hx
    have hB' := hB.2 x hx
    unfold curvTheta_deg at hA' hB' ⊢
    rw [curvTheta_filter_symmDiff]
    rw [Nat.even_iff] at hA' hB' ⊢
    omega

/-- The empty subgraph is even. -/
theorem curvTheta_empty_mem (Λ : Finset G) : (∅ : Finset (G × Fin 3)) ∈ curvTheta_even e Λ := by
  rw [curvTheta_even, Finset.mem_filter]
  exact ⟨Finset.empty_mem_powerset _, fun x _ ↦ by simp [curvTheta_deg]⟩

omit [DecidableEq G] in
/-- A unit step moves every site. -/
theorem curvTheta_add_ne (he0 : ∀ a, e a ≠ 0) (x : G) (a : Fin 3) : x + e a ≠ x :=
  fun h ↦ he0 a (add_eq_left.1 h)

omit [DecidableEq G] in
/-- A unit step moves every site. -/
theorem curvTheta_ne_add (he0 : ∀ a, e a ≠ 0) (x : G) (a : Fin 3) : x ≠ x + e a :=
  fun h ↦ curvTheta_add_ne he0 x a h.symm

omit [DecidableEq G] in
/-- Two distinct unit steps move every site. -/
theorem curvTheta_ne_add_add (he2 : ∀ a b, a ≠ b → e a + e b ≠ 0) (x : G) {a b : Fin 3}
    (hab : a ≠ b) : x ≠ x + e a + e b := by
  intro h
  rw [add_assoc] at h
  exact he2 a b hab (add_eq_left.1 h.symm)

omit [DecidableEq G] in
/-- Distinct unit steps lead to distinct sites. -/
theorem curvTheta_add_ne_add (heinj : Function.Injective e) (x : G) {a b : Fin 3}
    (hab : a ≠ b) : x + e a ≠ x + e b :=
  fun h ↦ hab (heinj (add_left_cancel h))

/-- Membership in a plaquette. -/
theorem curvTheta_mem_plaq {x : G} {i j : Fin 3} {b : G × Fin 3} :
    b ∈ curvTheta_plaq e x i j ↔
      b = (x, i) ∨ b = (x + e i, j) ∨ b = (x + e j, i) ∨ b = (x, j) := by
  simp [curvTheta_plaq]

/-- A sum over the four distinct bonds of a plaquette. -/
theorem curvTheta_sum_plaq {M : Type*} [AddCommMonoid M] (he0 : ∀ a, e a ≠ 0) {i j : Fin 3}
    (hij : i ≠ j) (x : G) (f : G × Fin 3 → M) :
    ∑ b ∈ curvTheta_plaq e x i j, f b = f (x, i) + f (x + e i, j) + f (x + e j, i) + f (x, j) := by
  have h1 : (x, i) ∉ ({(x + e i, j), (x + e j, i), (x, j)} : Finset (G × Fin 3)) := by
    simp [Prod.ext_iff, hij, curvTheta_ne_add he0]
  have h2 : (x + e i, j) ∉ ({(x + e j, i), (x, j)} : Finset (G × Fin 3)) := by
    simp [Prod.ext_iff, hij.symm, curvTheta_add_ne he0]
  have h3 : (x + e j, i) ∉ ({(x, j)} : Finset (G × Fin 3)) := by
    simp [Prod.ext_iff, hij]
  rw [curvTheta_plaq, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_singleton]
  simp only [add_assoc]

/-- A plaquette whose four corners lie in `Λ` is an even subgraph of `Λ`. -/
theorem curvTheta_plaq_mem (he0 : ∀ a, e a ≠ 0) {Λ : Finset G} {x : G} {i j : Fin 3}
    (hij : i ≠ j) (h0 : x ∈ Λ) (hi : x + e i ∈ Λ) (hj : x + e j ∈ Λ)
    (hij' : x + e i + e j ∈ Λ) : curvTheta_plaq e x i j ∈ curvTheta_even e Λ := by
  rw [curvTheta_even, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨?_, fun z _ ↦ ?_⟩
  · intro b hb
    rw [curvTheta_mem_plaq] at hb
    rw [curvTheta_mem_bonds]
    rcases hb with rfl | rfl | rfl | rfl
    · exact ⟨h0, hi⟩
    · exact ⟨hi, hij'⟩
    · exact ⟨hj, by rw [add_right_comm]; exact hij'⟩
    · exact ⟨h0, hj⟩
  · rw [curvTheta_deg_eq he0, Finset.card_filter, Finset.card_filter,
      curvTheta_sum_plaq he0 hij, curvTheta_sum_plaq he0 hij]
    dsimp only
    rw [add_right_comm x (e j) (e i)]
    exact ⟨(if x = z then 1 else 0) + (if x + e i = z then 1 else 0) +
      (if x + e j = z then 1 else 0) + (if x + e i + e j = z then 1 else 0), by ring⟩

/-- **Checkerboard.** Distinct plaquettes of the same orientation and the same parity are
edge-disjoint. -/
theorem curvTheta_plaq_disjoint (χ : G →+ ZMod 2) (hχ : ∀ d, χ (e d) = 1) {x y : G}
    (hxy : x ≠ y) (hc : χ x = χ y) {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (curvTheta_plaq e x i j) (curvTheta_plaq e y i j) := by
  have key : ∀ (z w : G) (a : Fin 3), z = w + e a → χ z ≠ χ w := by
    intro z w a h hzw
    rw [h, map_add, hχ] at hzw
    simp at hzw
  rw [Finset.disjoint_left]
  intro b hbx hby
  rw [curvTheta_mem_plaq] at hbx hby
  rcases hbx with rfl | rfl | rfl | rfl <;> rcases hby with h | h | h | h <;>
    simp only [Prod.mk.injEq] at h <;> obtain ⟨h1, h2⟩ := h
  all_goals first
    | exact hij h2
    | exact hij h2.symm
    | exact hxy h1
    | exact hxy (add_right_cancel h1)
    | exact key _ _ _ h1 hc
    | exact key _ _ _ h1.symm hc.symm

omit [DecidableEq G] in
/-- The corners of a unit cube from the hypothesis that all of them lie in `Λ`. -/
theorem curvTheta_corners {Λ : Finset G} {x : G}
    (hc : ∀ S : Finset (Fin 3), x + ∑ d ∈ S, e d ∈ Λ) :
    x ∈ Λ ∧ (∀ a, x + e a ∈ Λ) ∧ (∀ a b, a ≠ b → x + e a + e b ∈ Λ) ∧
      (∀ a b c, a ≠ b → a ≠ c → b ≠ c → x + e a + e b + e c ∈ Λ) := by
  refine ⟨by simpa using hc ∅, fun a ↦ by simpa using hc {a}, fun a b hab ↦ ?_,
    fun a b c hab hac hbc ↦ ?_⟩
  · have h := hc {a, b}
    rw [Finset.sum_pair hab, ← add_assoc] at h
    exact h
  · have h := hc {a, b, c}
    have ha : a ∉ ({b, c} : Finset (Fin 3)) := by simp [hab, hac]
    rw [Finset.sum_insert ha, Finset.sum_pair hbc] at h
    convert h using 1
    abel

/-- The parity character of the lattice: in `ZMod 2`, two nonzero values coincide. -/
theorem curvTheta_zmod_two_eq {a b : ZMod 2} (ha : a ≠ 0) (hb : b ≠ 0) : a = b := by
  revert a b
  decide

/-! ### One plaquette: the sector probability -/

variable (he0 : ∀ a, e a ≠ 0) (he2 : ∀ a b, a ≠ b → e a + e b ≠ 0)
  (heinj : Function.Injective e)

include he0 he2 heinj in
/-- **One plaquette.** For a plaquette `p` in the plane `(i, j)` whose cube in direction `k`
lies in `Λ`, the two-point variance of `p` has average at least
`κ Q² / 8`, `κ = (a_i + a_j)² q_i q_j / (1 + q_i q_j)²`, in the even-subgraph ensemble with
activities `q_d = e^{θ_d}`. -/
theorem curvTheta_plaq_avg {Λ : Finset G} {x : G}
    (hc : ∀ S : Finset (Fin 3), x + ∑ d ∈ S, e d ∈ Λ) {i j k : Fin 3} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) (θ a : Fin 3 → ℝ) (hθ : ∀ d, θ d < 0) :
    (a i + a j) ^ 2 * Real.exp (θ i + θ j) / (1 + Real.exp (θ i + θ j)) ^ 2 *
        curvTheta_Q θ ^ 2 / 8 ≤
      curvTheta_avg (curvTheta_even e Λ) (fun b ↦ θ b.2 / 2)
        (curvTheta_pairVar (fun b ↦ θ b.2 / 2) (fun b ↦ a b.2 / 2) (curvTheta_plaq e x i j)) := by
  obtain ⟨c0, c1, c2, c3⟩ := curvTheta_corners hc
  set 𝒜 := curvTheta_even e Λ with h𝒜def
  set u : G × Fin 3 → ℝ := fun b ↦ θ b.2 / 2 with hudef
  set v : G × Fin 3 → ℝ := fun b ↦ a b.2 / 2 with hvdef
  set p := curvTheta_plaq e x i j with hpdef
  set s : Fin 4 → Finset (G × Fin 3) := ![curvTheta_plaq e x i k,
    curvTheta_plaq e (x + e j) i k, curvTheta_plaq e x j k, curvTheta_plaq e (x + e i) j k]
    with hsdef
  set t : Fin 4 → G × Fin 3 := ![(x, i), (x + e j, i), (x, j), (x + e i, j)] with htdef
  set cube := curvTheta_cube e x i j k with hcube
  have hcl := curvTheta_even_closed (e := e) Λ
  have h0 := curvTheta_empty_mem (e := e) Λ
  have hne : 𝒜.Nonempty := ⟨∅, h0⟩
  have hZ := curvTheta_Z_pos hne u
  -- the side faces are even subgraphs
  have hs : ∀ r, s r ∈ 𝒜 := by
    intro r
    fin_cases r
    · exact curvTheta_plaq_mem he0 hik c0 (c1 i) (c1 k) (c2 i k hik)
    · exact curvTheta_plaq_mem he0 hik (c1 j) (c2 j i hij.symm) (c2 j k hjk)
        (c3 j i k hij.symm hjk hik)
    · exact curvTheta_plaq_mem he0 hjk c0 (c1 j) (c1 k) (c2 j k hjk)
    · exact curvTheta_plaq_mem he0 hjk (c1 i) (c2 i j hij) (c2 i k hik) (c3 i j k hij hik hjk)
  -- each side face contains exactly one target edge
  have n1 := curvTheta_ne_add he0 x i
  have n2 := curvTheta_ne_add he0 x j
  have n3 := curvTheta_add_ne he0 x i
  have n4 := curvTheta_add_ne he0 x j
  have n5 := curvTheta_ne_add_add he2 x hjk
  have n6 := curvTheta_ne_add_add he2 x hik
  have n7 := curvTheta_add_ne_add heinj x hjk
  have n8 := curvTheta_add_ne_add heinj x hik
  have hts : ∀ r r', t r ∈ s r' ↔ r = r' := by
    intro r r'
    fin_cases r <;> fin_cases r' <;>
      simp [hsdef, htdef, curvTheta_plaq, Prod.ext_iff, hij, hik, hjk, hij.symm, n1, n2, n3, n4,
        n5, n6, n7, n8]
  -- the side faces lie in the cube
  have hsc : ∀ r, s r ⊆ cube := by
    intro r
    fin_cases r <;>
      simp [hsdef, hcube, curvTheta_plaq, curvTheta_cube, Finset.insert_subset_iff,
        add_right_comm x (e j) (e i)]
  have hu : ∀ y ∈ cube, u y ≤ 0 := fun y _ ↦ by
    simp only [hudef]
    linarith [hθ y.2]
  -- the cube has activity at least `Q²`
  have hcubeQ : curvTheta_Q θ ^ 2 ≤ Real.exp (curvTheta_ell u cube) := by
    have hl := curvTheta_ell_toFinset_ge (u := u)
      [(x, i), (x + e j, i), (x + e k, i), (x + e j + e k, i),
        (x, j), (x + e i, j), (x + e k, j), (x + e i + e k, j),
        (x, k), (x + e i, k), (x + e j, k), (x + e i + e j, k)]
      (fun y _ ↦ by simp only [hudef]; linarith [hθ y.2])
    have hQ : curvTheta_Q θ ^ 2 = Real.exp (2 * θ i + 2 * θ j + 2 * θ k) := by
      rw [curvTheta_Q, curvTheta_prod_three hij hik hjk, ← Real.exp_add, ← Real.exp_add,
        ← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [hQ]
    refine Real.exp_le_exp.2 (le_trans (le_of_eq ?_) hl)
    simp only [hudef, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring
  -- the toggle injection, for the empty and for the full pattern
  have hT0 := curvTheta_toggle hcl h0 s hs t hts cube hsc u hu ∅
  have hT1 := curvTheta_toggle hcl h0 s hs t hts cube hsc u hu Finset.univ
  simp only [Fintype.card_fin, Finset.notMem_empty, iff_false, Finset.mem_univ,
    iff_true] at hT0 hT1
  -- the plaquette is covered by the targets
  have hcov : ∀ y ∈ p, ∃ r, t r = y := by
    intro y hy
    rw [hpdef, curvTheta_mem_plaq] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  -- the two-point variance on the empty and on the full sector
  set y := Real.exp (θ i + θ j) with hydef
  have hup : curvTheta_ell u p = θ i + θ j := by
    rw [curvTheta_ell, hpdef, curvTheta_sum_plaq he0 hij]
    simp only [hudef]
    ring
  have hvp : curvTheta_ell v p = a i + a j := by
    rw [curvTheta_ell, hpdef, curvTheta_sum_plaq he0 hij]
    simp only [hvdef]
    ring
  have hV0 : ∀ A, (∀ r, t r ∉ A) → curvTheta_pairVar u v p A =
      (a i + a j) ^ 2 * y / (1 + y) ^ 2 := by
    intro A hA
    have h1 : A ∩ p = ∅ := by
      ext z
      simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro hzA hzp
      obtain ⟨r, rfl⟩ := hcov z hzp
      exact hA r hzA
    have h2 : p \ A = p := by
      rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_iff_inter_eq_empty,
        Finset.inter_comm, h1]
    rw [curvTheta_pairVar, h1, h2, curvTheta_ell_empty, curvTheta_ell_empty, hup, hvp,
      Real.exp_zero]
    ring
  have hV1 : ∀ A, (∀ r, t r ∈ A) → curvTheta_pairVar u v p A =
      (a i + a j) ^ 2 * y / (1 + y) ^ 2 := by
    intro A hA
    have h1 : A ∩ p = p := by
      rw [Finset.inter_eq_right]
      intro z hz
      obtain ⟨r, rfl⟩ := hcov z hz
      exact hA r
    have h2 : p \ A = ∅ := by
      rw [Finset.sdiff_eq_empty_iff_subset, ← Finset.inter_eq_right, h1]
    rw [curvTheta_pairVar, h1, h2, curvTheta_ell_empty, curvTheta_ell_empty, hup, hvp,
      Real.exp_zero]
    ring
  -- assemble
  have hpv0 : ∀ A, 0 ≤ curvTheta_pairVar u v p A := fun A ↦ by
    unfold curvTheta_pairVar
    positivity
  set W0 := ∑ A ∈ 𝒜.filter (fun A ↦ ∀ r, t r ∉ A), Real.exp (curvTheta_ell u A)
  set W1 := ∑ A ∈ 𝒜.filter (fun A ↦ ∀ r, t r ∈ A), Real.exp (curvTheta_ell u A)
  have hsum : (a i + a j) ^ 2 * y / (1 + y) ^ 2 * (W0 + W1) ≤
      ∑ A ∈ 𝒜, curvTheta_pairVar u v p A * Real.exp (curvTheta_ell u A) := by
    have hdisj : Disjoint (𝒜.filter (fun A ↦ ∀ r, t r ∉ A)) (𝒜.filter (fun A ↦ ∀ r, t r ∈ A)) :=
      Finset.disjoint_filter.2 fun A _ h1 h2 ↦ h1 0 (h2 0)
    have hsub : 𝒜.filter (fun A ↦ ∀ r, t r ∉ A) ∪ 𝒜.filter (fun A ↦ ∀ r, t r ∈ A) ⊆ 𝒜 :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    calc _ = ∑ A ∈ 𝒜.filter (fun A ↦ ∀ r, t r ∉ A) ∪ 𝒜.filter (fun A ↦ ∀ r, t r ∈ A),
          curvTheta_pairVar u v p A * Real.exp (curvTheta_ell u A) := by
          rw [Finset.sum_union hdisj, mul_add, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun A hA ↦ ?_
            rw [hV0 A (Finset.mem_filter.1 hA).2]
          · refine Finset.sum_congr rfl fun A hA ↦ ?_
            rw [hV1 A (Finset.mem_filter.1 hA).2]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun A _ _ ↦
          mul_nonneg (hpv0 A) (Real.exp_pos _).le
  have hkap : 0 ≤ (a i + a j) ^ 2 * y / (1 + y) ^ 2 := by positivity
  have hW : curvTheta_Q θ ^ 2 * curvTheta_Z 𝒜 u ≤ 8 * (W0 + W1) := by
    have h := mul_le_mul_of_nonneg_right hcubeQ hZ.le
    norm_num at hT0 hT1
    linarith
  unfold curvTheta_avg
  rw [le_div_iff₀ hZ]
  have h3 := mul_le_mul_of_nonneg_left hW hkap
  nlinarith

end Lattice

end

end Ising3D
