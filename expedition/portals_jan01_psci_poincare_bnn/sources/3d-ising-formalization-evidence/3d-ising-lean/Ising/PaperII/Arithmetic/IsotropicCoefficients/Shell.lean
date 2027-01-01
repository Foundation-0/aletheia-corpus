import Ising.PaperII.Arithmetic.IsotropicCoefficients.Glue

set_option autoImplicit false

/-!
# Paper II, stage P2O: the finite-shell formula with one weight per axis

Source: Appendix H of the paper, l.78-104 (`appendices/H-four-dimensional-model.tex`), with the
method of Appendix A.

* The set weight `∏_i y_i^{p_i(S)}` (`p2O_sw`) is multiplicative over sets joined by no edge and
  invariant under translations, so that the shell inversion of stage P2J (`p2J_shell_gen`, for any
  such weight and every dimension `d`) applies to it.
* The periodic side (eq:stable) for one weight per axis: every connected set of at most `m` vertices
  of a torus with sides at least `2m` is a placement `x + A` of exactly one translation class `[A]`
  and one `x` (`p2O_lift`, `p2O_place_unique`), hence
  `H_m[Q_V] = V Σ_{[A]} U_m(A)` (`p2O_stable`) and `G_m^{(d)} = -Σ_{[A]} U_m(A)` (`p2O_G_classes`).
* `p2O_shell_dir`, the shell formula in dimension `d`; `p2O_extent_four`, the bound `m + 3` for the
  sides of the bounding box and the weight polynomial `(1 - z)^8/(1 - z)` (H.07); `p2O_four_shell`,
  (eq:four-shell) (H.08).
* `p2O_H_norm`: `H_m[Q^{(4)}_{abcℓ}] = [t^m] ∏_{d ∣ m} Nm Q^{(4)}_{abcℓ}(ζ_d t, 𝐲)`, norms over
  `ℚ(t, 𝐲)` (H.09).
-/

open Polynomial
open scoped PowerSeries

namespace Ising3D

/-! ### The set weight -/

section Weight

variable {H : Type*} [AddCommGroup H] [DecidableEq H] {d : ℕ}

/-- The weight `∏_i y_i^{p_i(S)} ∈ ℤ[y_1, …, y_d]` of a set `S` of minus spins. -/
noncomputable def p2O_sw (u : Fin d → H) (S : Finset H) : MvPolynomial (Fin d) ℤ :=
  ∏ i, MvPolynomial.X i ^ p2N_pi u S i

/-- `p_i(∅) = 0`: the weight of the empty set is one. -/
theorem p2O_sw_empty (u : Fin d → H) : p2O_sw u ∅ = 1 := by
  simp [p2O_sw, p2N_pi]

/-- `e_i(S) ≤ |S|`. -/
theorem p2O_ei_le (u : Fin d → H) (S : Finset H) (i : Fin d) : p2N_ei u S i ≤ S.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

/-- The generating polynomial of the weight is `Q^{(d)}(t, 𝐲) ∈ ℤ[𝐲][t]`. -/
theorem p2O_gen_sw (u : Fin d → H) (W : Finset H) :
    exAH_gen (p2O_sw u) W =
      p2N_Q u W (X : (MvPolynomial (Fin d) ℤ)[X]) fun i ↦ C (MvPolynomial.X i) := by
  rw [exAH_gen, p2N_Q]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← C_mul_X_pow_eq_monomial, p2O_sw, map_prod, mul_comm]
  simp only [map_pow]

/-- The weight is multiplicative over disjoint sets which are not joined by a step. -/
theorem p2O_sw_union (u : Fin d → H) (S₁ S₂ : Finset H) (hd : Disjoint S₁ S₂)
    (hadj : ∀ a ∈ S₁, ∀ b ∈ S₂, ∀ i, b ≠ a + u i ∧ a ≠ b + u i) :
    p2O_sw u (S₁ ∪ S₂) = p2O_sw u S₁ * p2O_sw u S₂ := by
  have h1 : ∀ i, p2N_ei u (S₁ ∪ S₂) i = p2N_ei u S₁ i + p2N_ei u S₂ i := by
    intro i
    rw [p2N_ei, Finset.filter_union, Finset.card_union_of_disjoint
      (hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), p2N_ei, p2N_ei]
    congr 2
    · refine Finset.filter_congr fun x hx ↦ ?_
      rw [Finset.mem_union]
      exact ⟨fun h ↦ h.resolve_right fun h2 ↦ (hadj x hx _ h2 i).1 rfl, Or.inl⟩
    · refine Finset.filter_congr fun x hx ↦ ?_
      rw [Finset.mem_union]
      exact ⟨fun h ↦ h.resolve_left fun h2 ↦ (hadj _ h2 x hx i).2 rfl, Or.inr⟩
  rw [p2O_sw, p2O_sw, p2O_sw, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← pow_add, p2N_pi, p2N_pi, p2N_pi, h1 i, Finset.card_union_of_disjoint hd]
  congr 1
  have h2 := p2O_ei_le u S₁ i
  have h3 := p2O_ei_le u S₂ i
  omega

/-- The weight is invariant under maps that are injective and respect the steps on `A ⊇ S`. -/
theorem p2O_sw_image {H' : Type*} [AddCommGroup H'] [DecidableEq H'] (u : Fin d → H)
    (u' : Fin d → H') (f : H → H') (A : Finset H) (hf : Set.InjOn f A)
    (hstep : ∀ x ∈ A, ∀ x' ∈ A, ∀ i, f x' = f x + u' i ↔ x' = x + u i) (S : Finset H)
    (hS : S ⊆ A) : p2O_sw u' (S.image f) = p2O_sw u S := by
  have hfS : Set.InjOn f S := hf.mono (Finset.coe_subset.2 hS)
  have h1 : ∀ i, p2N_ei u' (S.image f) i = p2N_ei u S i := by
    intro i
    rw [p2N_ei, p2N_ei, Finset.filter_image, Finset.card_image_of_injOn
      (hfS.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)))]
    congr 1
    refine Finset.filter_congr fun x hx ↦ ?_
    constructor
    · intro h
      obtain ⟨x', hx', h2⟩ := Finset.mem_image.1 h
      rw [← (hstep x (hS hx) x' (hS hx') i).1 h2]
      exact hx'
    · intro h
      exact Finset.mem_image.2 ⟨_, h, (hstep x (hS hx) _ (hS h) i).2 rfl⟩
  rw [p2O_sw, p2O_sw]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [p2N_pi, p2N_pi, h1 i, Finset.card_image_of_injOn hfS]

end Weight

variable {d : ℕ}

/-- The weight on `ℤ^d` is multiplicative over sets joined by no edge of the lattice. -/
theorem p2O_lat_mul (S₁ S₂ : Finset (Fin d → ℤ)) (hd : Disjoint S₁ S₂)
    (hadj : ∀ a ∈ S₁, ∀ b ∈ S₂, ¬(p2J_lat d).Adj a b) :
    p2O_sw (p2N_lu d) (S₁ ∪ S₂) = p2O_sw (p2N_lu d) S₁ * p2O_sw (p2N_lu d) S₂ :=
  p2O_sw_union _ S₁ S₂ hd fun a ha b hb i ↦
    ⟨fun h ↦ hadj a ha b hb ⟨i, Or.inl h⟩, fun h ↦ hadj a ha b hb ⟨i, Or.inr h⟩⟩

/-- The weight on `ℤ^d` is invariant under translations. -/
theorem p2O_lat_add (S : Finset (Fin d → ℤ)) (a : Fin d → ℤ) :
    p2O_sw (p2N_lu d) (S.image (· + a)) = p2O_sw (p2N_lu d) S :=
  p2O_sw_image _ _ _ S (add_left_injective a).injOn
    (fun x _ x' _ i ↦ by rw [add_right_comm, add_left_inj]) S subset_rfl

/-! ### Placements on the torus -/

/-- The coordinates of two points of a connected set with at most `m` points differ by at most
`m - 1`. -/
theorem p2O_diff_le (A : Finset (Fin d → ℤ)) (hA : p2J_conn (p2J_lat d) A) (m : ℕ)
    (hm : A.card ≤ m) (x y : Fin d → ℤ) (hx : x ∈ A) (hy : y ∈ A) (i : Fin d) :
    |y i - x i| ≤ (m : ℤ) - 1 := by
  have h1 := p2J_side_le_card A hA i
  rw [p2J_side] at h1
  have h2 := p2J_lo_le hx i
  have h3 := p2J_lo_le hy i
  have h4 := p2J_le_hi hx i
  have h5 := p2J_le_hi hy i
  have h6 : (A.card : ℤ) ≤ m := by exact_mod_cast hm
  rw [abs_le]
  constructor <;> omega

/-- On a set whose coordinates differ by at most `m - 1 < N_i - 1` the chart of the torus is
injective and reflects the steps. -/
theorem p2O_chart_steps (N : Fin d → ℕ) (o : p2A_TorusSite N) (m : ℕ) (hN : ∀ i, m < N i)
    (A : Finset (Fin d → ℤ)) (hA : ∀ x ∈ A, ∀ y ∈ A, ∀ i, |y i - x i| ≤ (m : ℤ) - 1) :
    Set.InjOn (p2G_chart N o) A ∧ ∀ x ∈ A, ∀ y ∈ A, ∀ i,
      p2G_chart N o y = p2G_chart N o x + p2N_tu N i ↔ y = x + p2N_lu d i := by
  have hN' : ∀ i, (m : ℤ) < N i := fun i ↦ by exact_mod_cast hN i
  refine ⟨fun x hx y hy h ↦ p2G_chart_eq N o x y (fun i ↦ ?_) h, fun x hx y hy i ↦ ⟨fun h ↦ ?_,
    fun h ↦ ?_⟩⟩
  · have h1 := hA x hx y hy i
    have h2 := hN' i
    omega
  · have h1 : p2G_chart N o y = p2G_chart N o (x + p2N_lu d i) := by
      rw [h]
      exact (p2G_chart_step N o x i).symm
    refine p2G_chart_eq N o _ _ (fun j ↦ ?_) h1
    have h2 := hA y hy x hx j
    have h3 := hN' j
    have h4 : |(p2N_lu d i) j| ≤ 1 := by
      rw [p2N_lu]
      by_cases hj : j = i
      · subst hj
        simp
      · simp [Pi.single_eq_of_ne hj]
    have h5 : (x + p2N_lu d i) j - y j = (x j - y j) + p2N_lu d i j := by
      rw [Pi.add_apply]
      ring
    rw [h5]
    have h6 := abs_add_le (x j - y j) (p2N_lu d i j)
    omega
  · rw [h]
    exact p2G_chart_step N o x i

/-- **Lifting** (the argument of Appendix A for one weight per axis and any dimension): a connected
set `B` of vertices of a torus, of cardinality `k`, is the image of a connected set of `k` points of
`ℤ^d` under the chart about any of its vertices. No condition on the sides is needed. -/
theorem p2O_lift (N : Fin d → ℕ) [∀ i, NeZero (N i)] (B : Finset (p2A_TorusSite N))
    (hB : p2J_conn (p2G_stepGraph (p2N_tu N)) B) (o : p2A_TorusSite N) (ho : o ∈ B) :
    ∃ A : Finset (Fin d → ℤ), p2J_conn (p2J_lat d) A ∧ A.card = B.card ∧
      A.image (p2G_chart N o) = B := by
  have key : ∀ k : ℕ, k + 1 ≤ B.card → ∃ A : Finset (Fin d → ℤ), p2J_conn (p2J_lat d) A ∧
      A.card = k + 1 ∧ (A.image (p2G_chart N o)).card = k + 1 ∧ A.image (p2G_chart N o) ⊆ B := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨{0}, p2J_conn_singleton _ _, by simp, by simp, ?_⟩
      rw [Finset.image_singleton, Finset.singleton_subset_iff]
      have h : p2G_chart N o 0 = o := by
        funext i
        simp [p2G_chart]
      rwa [h]
    | succ k ih =>
      intro hk
      obtain ⟨A, hA, hcard, hcard', hsub⟩ := ih (by omega)
      have hne : A.image (p2G_chart N o) ≠ B := fun h ↦ by
        rw [h] at hcard'
        omega
      obtain ⟨b, hb, c, hc, hcb, -, i, hi⟩ := p2J_exists_edge_out _ B _ hB hsub
        ((p2J_conn_nonempty hA).image _) hne
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
      -- the lift of `c`
      obtain ⟨a', ha', hadj⟩ : ∃ a', p2G_chart N o a' = c ∧ (p2J_lat d).Adj a a' := by
        rcases hi with hi | hi
        · refine ⟨a + Pi.single i 1, ?_, i, Or.inl rfl⟩
          rw [p2G_chart_step, hi]
          rfl
        · refine ⟨a - Pi.single i 1, ?_, i, Or.inr (by rw [sub_add_cancel])⟩
          have h := p2G_chart_step N o (a - Pi.single i 1) i
          rw [sub_add_cancel, hi] at h
          exact (add_right_cancel h).symm
      have ha'A : a' ∉ A := fun h ↦ hcb (by
        rw [← ha']
        exact Finset.mem_image_of_mem _ h)
      refine ⟨insert a' A, ?_, ?_, ?_, ?_⟩
      · rw [p2J_conn_iff]
        have hA' := ((p2J_conn_iff _ _).1 hA).2
        have hmono : ∀ u v, Relation.ReflTransGen
            (fun x y ↦ (p2J_lat d).Adj x y ∧ y ∈ A) u v → Relation.ReflTransGen
            (fun x y ↦ (p2J_lat d).Adj x y ∧ y ∈ insert a' A) u v := fun u v h ↦
          Relation.ReflTransGen.mono
            (fun _ _ h1 ↦ ⟨h1.1, Finset.mem_insert_of_mem h1.2⟩) _ _ h
        refine ⟨⟨a', Finset.mem_insert_self _ _⟩, fun u hu v hv ↦ ?_⟩
        rw [Finset.mem_insert] at hu hv
        have hto : ∀ u ∈ A, Relation.ReflTransGen
            (fun x y ↦ (p2J_lat d).Adj x y ∧ y ∈ insert a' A) u a' := fun u hu ↦
          (hmono _ _ (hA' u hu a ha)).tail ⟨hadj, Finset.mem_insert_self _ _⟩
        have hfrom : ∀ v ∈ A, Relation.ReflTransGen
            (fun x y ↦ (p2J_lat d).Adj x y ∧ y ∈ insert a' A) a' v := fun v hv ↦
          (hmono _ _ (hA' a ha v hv)).head ⟨hadj.symm, Finset.mem_insert_of_mem ha⟩
        rcases hu with rfl | hu <;> rcases hv with rfl | hv
        · exact Relation.ReflTransGen.refl
        · exact hfrom v hv
        · exact hto u hu
        · exact hmono _ _ (hA' u hu v hv)
      · rw [Finset.card_insert_of_notMem ha'A, hcard]
      · rw [Finset.image_insert, Finset.card_insert_of_notMem (by rwa [ha']), hcard']
      · rw [Finset.image_insert, Finset.insert_subset_iff, ha']
        exact ⟨hc, hsub⟩
  have hpos := p2J_conn_card_pos hB
  obtain ⟨A, h1, h2, h3, h4⟩ := key (B.card - 1) (by omega)
  refine ⟨A, h1, by omega, Finset.eq_of_subset_of_card_le h4 (by omega)⟩

/-- A translation of the representative moves the base point of the chart. -/
theorem p2O_chart_add (N : Fin d → ℕ) (o : p2A_TorusSite N) (A : Finset (Fin d → ℤ))
    (a : Fin d → ℤ) :
    (A.image (· + a)).image (p2G_chart N o) = A.image (p2G_chart N (p2G_chart N o a)) := by
  rw [Finset.image_image]
  refine Finset.image_congr fun x _ ↦ ?_
  funext i
  simp only [Function.comp_apply, p2G_chart, Pi.add_apply, Int.cast_add]
  ring

/-- **Uniqueness of the placement**: for sides at least `2m` a placement of a class of connected
sets with at most `m` points determines the class and the base point. -/
theorem p2O_place_unique (N : Fin d → ℕ) (m : ℕ) (hN : ∀ i, 2 * m ≤ N i)
    (A A' : Finset (Fin d → ℤ)) (hA : A ∈ p2J_classes d m) (hA' : A' ∈ p2J_classes d m)
    (x x' : p2A_TorusSite N) (h : A.image (p2G_chart N x) = A'.image (p2G_chart N x')) :
    A = A' ∧ x = x' := by
  obtain ⟨hc, hm, -⟩ := p2J_mem_classes.1 hA
  obtain ⟨hc', hm', -⟩ := p2J_mem_classes.1 hA'
  obtain ⟨a, ha⟩ := p2J_conn_nonempty hc
  have h1 : p2G_chart N x a ∈ A'.image (p2G_chart N x') := by
    rw [← h]
    exact Finset.mem_image_of_mem _ ha
  obtain ⟨b, hb, hab⟩ := Finset.mem_image.1 h1
  -- both sets, translated so that `a` and `b` become the origin, have the same image
  have hxy : ∀ p ∈ A, ∀ q ∈ A', p2G_chart N x p = p2G_chart N x' q → p - a = q - b := by
    intro p hp q hq hpq
    refine p2G_chart_eq N (p2G_chart N x a) (p - a) (q - b) (fun i ↦ ?_) ?_
    · have h2 := p2O_diff_le A hc m hm a p ha hp i
      have h3 := p2O_diff_le A' hc' m hm' b q hb hq i
      have h4 : (2 * m : ℤ) ≤ N i := by exact_mod_cast hN i
      have h5 : (q - b) i - (p - a) i = (q i - b i) - (p i - a i) := rfl
      rw [h5]
      have h6 := abs_sub (q i - b i) (p i - a i)
      omega
    · have h2 : p2G_chart N (p2G_chart N x a) (p - a) = p2G_chart N x p := by
        funext i
        simp only [p2G_chart, Pi.sub_apply, Int.cast_sub]
        ring
      have h3 : p2G_chart N (p2G_chart N x a) (q - b) = p2G_chart N x' q := by
        rw [← hab]
        funext i
        simp only [p2G_chart, Pi.sub_apply, Int.cast_sub]
        ring
      rw [h2, h3, hpq]
  have hsub : A.image (· + (b - a)) = A' := by
    ext q
    constructor
    · intro hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
      have h2 : p2G_chart N x p ∈ A'.image (p2G_chart N x') := by
        rw [← h]
        exact Finset.mem_image_of_mem _ hp
      obtain ⟨q, hq, hpq⟩ := Finset.mem_image.1 h2
      have h3 := hxy p hp q hq hpq.symm
      have h4 : p + (b - a) = q := by
        rw [← sub_add_cancel q b, ← h3]
        abel
      rwa [h4]
    · intro hq
      have h2 : p2G_chart N x' q ∈ A.image (p2G_chart N x) := by
        rw [h]
        exact Finset.mem_image_of_mem _ hq
      obtain ⟨p, hp, hpq⟩ := Finset.mem_image.1 h2
      have h3 := hxy p hp q hq hpq
      refine Finset.mem_image.2 ⟨p, hp, ?_⟩
      rw [← sub_add_cancel q b, ← h3]
      abel
  obtain ⟨p, hp, hpu⟩ := p2J_classes_unique m A' hc' hm'
  have h2 := hpu (A, b - a) ⟨hA, hsub⟩
  have h3 := hpu (A', 0) ⟨hA', by simp⟩
  have h4 := h2.trans h3.symm
  obtain ⟨h5, h6⟩ := Prod.ext_iff.1 h4
  refine ⟨h5, ?_⟩
  dsimp only at h6
  rw [sub_eq_zero.1 h6] at hab
  funext i
  exact (add_left_cancel (congrFun hab i)).symm

/-- **(eq:stable) with one weight per axis, in dimension `d`**: on a torus with sides at least `2m`,
`H_m[Q_V^{(d)}] = V Σ_{[A]} U_m(A)`, the sum running over the translation classes of connected sets
of at most `m` points of `ℤ^d`. -/
theorem p2O_stable (N : Fin d → ℕ) [∀ i, NeZero (N i)] (m : ℕ) (hm : 1 ≤ m)
    (hN : ∀ i, 2 * m ≤ N i) :
    p2B_H (p2N_QTX N) m = ((∏ i, N i : ℕ) : MvPolynomial (Fin d) ℤ) *
      ∑ A ∈ p2J_classes d m, p2J_U (p2O_sw (p2N_lu d)) m A := by
  classical
  have hN' : ∀ i, m < N i := fun i ↦ by have := hN i; omega
  have hne : ∀ i, p2N_tu N i ≠ 0 := fun i h ↦ by
    have h1 := congrFun h i
    rw [p2N_tu, Pi.single_eq_same, Pi.zero_apply] at h1
    have h2 := (ZMod.natCast_eq_zero_iff 1 (N i)).1 (by rw [Nat.cast_one]; exact h1)
    have h3 := Nat.le_of_dvd Nat.one_pos h2
    have h4 := hN i
    omega
  have hmul : ∀ S₁ S₂ : Finset (p2A_TorusSite N), Disjoint S₁ S₂ →
      (∀ a ∈ S₁, ∀ b ∈ S₂, ¬(p2G_stepGraph (p2N_tu N)).Adj a b) →
      p2O_sw (p2N_tu N) (S₁ ∪ S₂) = p2O_sw (p2N_tu N) S₁ * p2O_sw (p2N_tu N) S₂ := by
    intro S₁ S₂ hd hadj
    refine p2O_sw_union _ S₁ S₂ hd fun a ha b hb i ↦ ?_
    have hab : a ≠ b := fun h ↦ Finset.disjoint_left.1 hd ha (h ▸ hb)
    exact ⟨fun h ↦ hadj a ha b hb ⟨hab, i, Or.inl h⟩, fun h ↦ hadj a ha b hb ⟨hab, i, Or.inr h⟩⟩
  have h1 := p2J_H_eq_sum_conn (p2G_stepGraph (p2N_tu N)) (p2O_sw (p2N_tu N)) (p2O_sw_empty _)
    hmul m Finset.univ
  rw [p2O_gen_sw] at h1
  change p2B_H (p2N_Q (p2N_tu N) Finset.univ X fun i ↦ C (MvPolynomial.X i)) m = _
  rw [h1]
  have hcard : Fintype.card (p2A_TorusSite N) = ∏ i, N i := by
    rw [Fintype.card_pi]
    exact Finset.prod_congr rfl fun i _ ↦ ZMod.card (N i)
  -- one class and one base point for every connected set of the torus
  have h2 : ∑ p ∈ p2J_classes d m ×ˢ (Finset.univ : Finset (p2A_TorusSite N)),
      p2J_U (p2O_sw (p2N_lu d)) m p.1 = ((∏ i, N i : ℕ) : MvPolynomial (Fin d) ℤ) *
        ∑ A ∈ p2J_classes d m, p2J_U (p2O_sw (p2N_lu d)) m A := by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  rw [← h2]
  symm
  refine Finset.sum_bij (fun p _ ↦ p.1.image (p2G_chart N p.2)) ?_ ?_ ?_ ?_
  · rintro ⟨A, x⟩ hp
    obtain ⟨hc, hm1, -⟩ := p2J_mem_classes.1 (Finset.mem_product.1 hp).1
    obtain ⟨hinj, hstep⟩ := p2O_chart_steps N x m hN' A
      fun a ha b hb i ↦ p2O_diff_le A hc m hm1 a b ha hb i
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), ?_⟩
    have h3 : p2J_conn (p2G_stepGraph (p2N_tu N)) (A.image (p2G_chart N x)) := by
      refine p2J_conn_image (p2J_lat d) _ _ A (fun a ha b hb hab ↦ ?_) hc
      refine ⟨fun h ↦ hab.ne (hinj ha hb h), ?_⟩
      obtain ⟨i, hi | hi⟩ := hab
      · exact ⟨i, Or.inl ((hstep a ha b hb i).2 hi)⟩
      · exact ⟨i, Or.inr ((hstep b hb a ha i).2 hi)⟩
    exact ⟨h3, p2J_conn_card_pos h3, Finset.card_image_le.trans hm1⟩
  · rintro ⟨A, x⟩ hp ⟨A', x'⟩ hp' h
    obtain ⟨h3, h4⟩ := p2O_place_unique N m hN A A' (Finset.mem_product.1 hp).1
      (Finset.mem_product.1 hp').1 x x' h
    rw [h3, h4]
  · intro B hB
    obtain ⟨-, hB1, hB2, hB3⟩ := Finset.mem_filter.1 hB
    obtain ⟨o, ho⟩ := p2J_conn_nonempty hB1
    obtain ⟨A, hA1, hA2, hA3⟩ := p2O_lift N B hB1 o ho
    obtain ⟨⟨A₀, a⟩, ⟨h3, h4⟩, -⟩ := p2J_classes_unique m A hA1 (by omega)
    refine ⟨(A₀, p2G_chart N o a), Finset.mem_product.2 ⟨h3, Finset.mem_univ _⟩, ?_⟩
    dsimp only at h4 ⊢
    rw [← p2O_chart_add, h4, hA3]
  · rintro ⟨A, x⟩ hp
    obtain ⟨hc, hm1, -⟩ := p2J_mem_classes.1 (Finset.mem_product.1 hp).1
    obtain ⟨hinj, hstep⟩ := p2O_chart_steps N x m hN' A
      fun a ha b hb i ↦ p2O_diff_le A hc m hm1 a b ha hb i
    exact (p2J_U_image _ _ (p2G_chart N x) A hinj
      (fun S hS ↦ p2O_sw_image _ _ _ A hinj hstep S hS) m).symm

/-- `G_m^{(d)} = -Σ_{[A]} U_m(A)`: the normalized Newton sum through the connected supports of
`ℤ^d`. -/
theorem p2O_G_classes (d m : ℕ) (hm : 1 ≤ m) :
    p2N_G d m = -∑ A ∈ p2J_classes d m, p2J_U (p2O_sw (p2N_lu d)) m A := by
  have h1 := p2O_stable (fun _ : Fin d ↦ 2 * m + 1) m hm fun _ ↦ by omega
  rw [p2O_glue_G _ m hm fun _ ↦ by omega] at h1
  have hV : ((∏ _i : Fin d, (2 * m + 1) : ℕ) : MvPolynomial (Fin d) ℤ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun _ _ ↦ by omega)
  refine mul_left_cancel₀ hV ?_
  linear_combination -h1

/-! ### The shell formula -/

/-- **The finite-shell formula with one weight per axis, in dimension `d ≥ 1`**: for every cutoff
`K ≥ m + d - 1`, `G_m^{(d)} = -Σ_a (-1)^r binom(2d-1, r) H_m[Q_a^{(d)}]`, `r = K - Σ a_i`, over the
ordered boxes with sides `a_i ≥ 1`, `Σ a_i ≤ K`, and plus boundary conditions. -/
theorem p2O_shell_dir (hd : 1 ≤ d) (m : ℕ) (hm : 1 ≤ m) (K : ℤ) (hK : (m : ℤ) + d - 1 ≤ K) :
    p2N_G d m = -∑ a ∈ p2J_posBox d K, p2J_shellWt d K a • p2B_H (p2N_QBX (p2J_box a)) m := by
  have h := p2J_shell_gen hd (p2O_sw (p2N_lu d)) (p2O_sw_empty _) p2O_lat_mul p2O_lat_add m K hK
  rw [p2O_G_classes d m hm, ← h]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun a _ ↦ ?_)
  rw [p2J_HZ, p2O_gen_sw]
  rfl

/-- **(Appendix H l.81-86)** For a connected set `A` of at most `m` vertices of `ℤ⁴`: it crosses at
most `|A| - 1` coordinate cuts (`Σ_i (r_i - 1) ≤ |A| - 1`), and "the side lengths of the bounding
box of a connected support sum to at most `m + 3`". "We take a second difference in each side length
and sum up to the cutoff, obtaining the weight polynomial `(1 - z)^8/(1 - z) = (1 - z)^7`": the
division by `1 - z` is the multiplication by `Σ_j z^j`, and the cumulative sums of the coefficients
of the fourfold second difference are `(-1)^s binom(7, s)`. -/
theorem p2O_extent_four :
    (∀ (A : Finset (Fin 4 → ℤ)) (m : ℕ), p2J_conn (p2J_lat 4) A → A.card ≤ m →
      ∑ i, (p2J_side A i - 1) ≤ (A.card : ℤ) - 1 ∧ ∑ i, p2J_side A i ≤ (m : ℤ) + 3) ∧
      (1 - PowerSeries.X : ℤ⟦X⟧) ^ 8 * (PowerSeries.mk fun _ ↦ (1 : ℤ)) =
        (1 - PowerSeries.X) ^ 7 ∧
      ∀ s : ℕ, p2J_tail 4 s = (-1) ^ s * ((Nat.choose 7 s : ℕ) : ℤ) := by
  refine ⟨fun A m hA hm ↦ ⟨p2J_extent A hA, ?_⟩, ?_, fun s ↦ ?_⟩
  · have h := p2J_extent_le A hA m hm
    push_cast at h
    linarith
  · have h := PowerSeries.mk_one_mul_one_sub_eq_one ℤ
    change (PowerSeries.mk fun _ ↦ (1 : ℤ)) * _ = _ at h
    rw [pow_succ, mul_assoc, mul_comm (1 - PowerSeries.X : ℤ⟦X⟧), h, mul_one]
  · exact p2J_tail_eq 4 (by norm_num) s

/-- **(eq:four-shell)** For `N ≥ m ≥ 1` the ordered boxes of side lengths `a, b, c, ℓ ≥ 1` (here `s
= ![a, b, c, ℓ]`) give `G_m^{(4)} = -Σ (-1)^r binom(7, r) H_m[Q_{abcℓ}^{(4)}]`, `r = N + 3 - a - b -
c - ℓ`, "where the weight vanishes outside `0 ≤ r ≤ 7`": the sum runs over the boxes with `a + b + c
+ ℓ ≤ N + 3`, whose sides are at most `N`, and `binom(7, r) = 0` for `r > 7`. Boxes with sides equal
to one are included. -/
theorem p2O_four_shell (N m : ℕ) (hm : 1 ≤ m) (hN : m ≤ N) :
    p2N_G 4 m = -∑ s ∈ (Fintype.piFinset fun _ : Fin 4 ↦ Finset.Icc 1 N).filter
        (fun s ↦ ∑ i, s i ≤ N + 3),
      ((-1 : ℤ) ^ (N + 3 - ∑ i, s i) * ((Nat.choose 7 (N + 3 - ∑ i, s i) : ℕ) : ℤ)) •
        p2B_H (p2N_QBX (p2N_box s)) m := by
  rw [p2O_shell_dir (by norm_num) m hm ((N : ℤ) + 3) (by push_cast; omega)]
  refine congrArg Neg.neg ?_
  symm
  refine Finset.sum_bij (fun s _ ↦ fun i ↦ (s i : ℤ)) ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hs
    rw [p2J_mem_posBox]
    refine ⟨fun i ↦ ?_, ?_⟩
    · have := (Finset.mem_Icc.1 (hs.1 i)).1
      exact_mod_cast this
    · exact_mod_cast hs.2
  · intro s _ s' _ h
    funext i
    exact_mod_cast congrFun h i
  · intro a ha
    rw [p2J_mem_posBox] at ha
    have h0 : ∀ i, ((a i).toNat : ℤ) = a i := fun i ↦ Int.toNat_of_nonneg (by
      have := ha.1 i
      omega)
    refine ⟨fun i ↦ (a i).toNat, ?_, funext h0⟩
    have h1 : ∑ i, (a i).toNat ≤ N + 3 := by
      zify
      rw [Finset.sum_congr rfl fun i _ ↦ h0 i]
      exact ha.2
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i ↦ ?_, h1⟩
    rw [Finset.mem_Icc]
    have h2 : ∀ j, 1 ≤ (a j).toNat := fun j ↦ by
      have := ha.1 j
      omega
    refine ⟨h2 i, ?_⟩
    rw [Fin.sum_univ_four] at h1
    have h3 := h2 0
    have h4 := h2 1
    have h5 := h2 2
    have h6 := h2 3
    fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
  · intro s hs
    rw [Finset.mem_filter] at hs
    have h1 : ((N : ℤ) + 3 - ∑ i, (s i : ℤ)).toNat = N + 3 - ∑ i, s i := by
      rw [← Nat.cast_sum]
      omega
    rw [p2J_shellWt, h1]
    rfl

/-! ### The cyclotomic norms (H.09) -/

/-- The cyclotomic polynomials are irreducible over `E(t)`, `E = ℚ(y_1, …, y_d)`. -/
theorem p2O_cyclotomic_irreducible (d k : ℕ) (hk : 0 < k) :
    Irreducible (cyclotomic k (RatFunc (p2N_E d))) := by
  have h1 : Irreducible (cyclotomic k (MvPolynomial (Fin d) ℚ)) := by
    refine (cyclotomic.monic k _).irreducible_of_irreducible_map
      (MvPolynomial.aeval fun _ : Fin d ↦ (0 : ℚ)).toRingHom _ ?_
    rw [map_cyclotomic]
    exact cyclotomic.irreducible_rat hk
  have hm := cyclotomic.monic k (MvPolynomial (Fin d) ℚ)
  have h2 := (hm.irreducible_iff_irreducible_map_fraction_map (K := p2N_E d)).1 h1
  rw [map_cyclotomic] at h2
  have h3 := p2B_irreducible_map_ratFunc (cyclotomic k (p2N_E d)) (cyclotomic.monic k _) h2
  rwa [map_cyclotomic] at h3

/-- The polynomial `Q_V^{(d)} ∈ ℤ[𝐲][t]` of a finite `V ⊆ ℤ^d` has constant term one. -/
theorem p2O_QBX_coeff_zero (V : Finset (Fin d → ℤ)) : (p2N_QBX V).coeff 0 = 1 := by
  change (p2N_Q (p2N_lu d) V (X : (MvPolynomial (Fin d) ℤ)[X])
    fun i ↦ C (MvPolynomial.X i)).coeff 0 = 1
  rw [← p2O_gen_sw, exAH_gen_coeff_zero, p2O_sw_empty]

/-- **(Appendix H l.92-104)** For every box with sides `a, b, c, ℓ` (`s = ![a, b, c, ℓ]`; sides
equal to one are allowed) and every `m ≥ 1`, with `E = ℚ(𝐲)` and `Q = Q_{abcℓ}^{(4)} ∈ E[t]`: `∏_{k
∣ m} Nm_{E(t)(ζ_k)/E(t)} Q(ζ_k t)` is a polynomial `𝒞_m ∈ E[t]`, and its coefficient of `t^m` is
`H_m[Q_{abcℓ}^{(4)}]`. Each norm is the one of `E(t)(ζ_k)` for any model `L` of this field and any
primitive root `ζ`, and "the norm includes every primitive `k`th root even when `3 ∣ k`": it is the
product of `Q(ζ^a t)` over all `a ∈ (ℤ/k)^×`. -/
theorem p2O_H_norm (s : Fin 4 → ℕ) (m : ℕ) (hm : 1 ≤ m) (Q : (p2N_E 4)[X])
    (hQ : Q = (p2N_QBX (p2N_box s)).map (p2N_emb 4)) :
    algebraMap (p2N_E 4)[X] (RatFunc (p2N_E 4)) (p2B_cycPoly (p2N_E 4) Q m) =
        ∏ k ∈ m.divisors, p2B_cycFactor (p2N_E 4) Q k ∧
      p2N_emb 4 (p2B_H (p2N_QBX (p2N_box s)) m) = (p2B_cycPoly (p2N_E 4) Q m).coeff m ∧
      ∀ k ∈ m.divisors, ∀ (L : Type) [Field L] [Algebra (RatFunc (p2N_E 4)) L]
        [IsCyclotomicExtension {k} (RatFunc (p2N_E 4)) L] (ζ : L), IsPrimitiveRoot ζ k →
        p2B_cycFactor (p2N_E 4) Q k = Algebra.norm (RatFunc (p2N_E 4)) (p2B_evalRot Q ζ) ∧
          algebraMap (RatFunc (p2N_E 4)) L (p2B_cycFactor (p2N_E 4) Q k) =
            ∏ η ∈ primitiveRoots k L, p2B_evalRot Q η := by
  have hirr : ∀ k ∈ m.divisors, Irreducible (cyclotomic k (RatFunc (p2N_E 4))) := fun k hk ↦
    p2O_cyclotomic_irreducible 4 k (Nat.pos_of_mem_divisors hk)
  have hQ0 : Q.coeff 0 = 1 := by
    rw [hQ, coeff_map, p2O_QBX_coeff_zero, map_one]
  refine ⟨p2B_cycNorm_eq_cycPoly Q m hm hirr, ?_, fun k hk L _ _ _ ζ hζ ↦ ?_⟩
  · rw [p2B_cyclo Q hQ0 m hm hirr, hQ, p2B_H_map _ _ (p2O_QBX_coeff_zero _)]
  · have : NeZero k := ⟨(Nat.pos_of_mem_divisors hk).ne'⟩
    have h1 := p2B_cycFactor_eq (hirr k hk) hζ Q
    refine ⟨h1.symm, ?_⟩
    rw [← h1, p2B_cycFactor_conj (hirr k hk) hζ Q]
    exact p2B_prod_units hζ fun η ↦ p2B_evalRot Q η

end Ising3D
