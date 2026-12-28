import ExtremalRamsey.Search

/-!
# Ramsey's theorem and exact small Ramsey numbers

`Arrows N s t` says that every graph on `N` vertices has a clique with `s` vertices or an independent
set with `t` vertices. A graph and its complement are the two colours of a colouring of the edges of
the complete graph.
-/

namespace ExtremalRamsey

universe u

open Graph

/-- Every graph on `N` vertices contains `K_s` or `t` independent vertices. -/
def Arrows (N s t : Nat) : Prop := ∀ G : Graph (Fin N), G.HasClique s ∨ G.HasIndep t

/-! ## From graphs on `Fin N` to subsets of any finite graph -/

/-- The statement for `N` vertices applies inside every set with at least `N` vertices. -/
theorem Arrows.inside {N s t : Nat} (h : Arrows N s t) {V : Type u} [Fintype V] (G : Graph V)
    (S : V → Prop) (hS : N ≤ card S) : G.CliqueIn S s ∨ G.IndepIn S t := by
  obtain ⟨l, h1, h2, h3⟩ := exists_list S
  let f : Fin N → V := fun i => l[i.1]'(by have := i.2; omega)
  have hf : ∀ i, S (f i) := fun i => (h3 _).1 (List.getElem_mem _)
  exact (h (G.pullback f)).imp (cliqueIn_of_pullback hf)
    (indepIn_of_pullback (fun i j e => Fin.ext (h1.getElem_inj.1 e)) hf)

/-- More vertices keep the property. -/
theorem Arrows.mono {N M s t : Nat} (h : Arrows N s t) (hM : N ≤ M) : Arrows M s t := fun G =>
  (h.inside G (fun _ => True) (by rw [card_univ, size_fin]; exact hM)).imp CliqueIn.toClique IndepIn.toIndep

/-- Exchanging the colours. -/
theorem Arrows.symm {N s t : Nat} (h : Arrows N s t) : Arrows N t s := fun G =>
  (h G.compl).elim (fun h => .inr (hasIndep_iff_compl.2 h)) fun h => .inl (hasClique_iff_compl.2 h)

theorem arrows_zero_left (t : Nat) : Arrows 0 0 t := fun _ => .inl ⟨[], rfl, .nil⟩

theorem arrows_one_left (t : Nat) : Arrows 1 1 t := fun _ => .inl ⟨[0], rfl, by simp⟩

/-- `R(2, t) ≤ t`. -/
theorem arrows_two_left (t : Nat) : Arrows t 2 t := by
  intro G
  by_cases h : ∃ x y, G.adj x y = true
  · obtain ⟨x, y, h⟩ := h
    exact .inl ⟨[x, y], rfl, by simpa using h⟩
  · refine .inr (hasIndep_iff_set.2 ⟨fun _ => True, by rw [card_univ, size_fin], fun x y _ _ _ => ?_⟩)
    exact Bool.eq_false_iff.2 fun hxy => h ⟨x, y, hxy⟩

/-! ## The recursion of Erdős and Szekeres -/

/-- The neighbours and the non-neighbours of a vertex make up all other vertices. -/
theorem deg_add_codeg {N : Nat} (G : Graph (Fin N)) (v : Fin N) :
    G.deg v + (card fun y => True ∧ v ≠ y ∧ G.adj v y = false) + 1 = N := by
  have h1 := card_compl fun y => G.adj v y = true
  rw [size_fin] at h1
  have h2 := card_erase (s := fun y => ¬ G.adj v y = true) (a := v) (by simp [G.irrefl])
  have h3 : (card fun y => ¬ G.adj v y = true ∧ y ≠ v) =
      card fun y => True ∧ v ≠ y ∧ G.adj v y = false :=
    card_congr fun y => by rw [Bool.not_eq_true]; exact ⟨fun h => ⟨trivial, h.2.symm, h.1⟩, fun h => ⟨h.2.2, h.2.1.symm⟩⟩
  rw [← h3]
  unfold deg
  omega

/-- A vertex with enough neighbours, or with enough non-neighbours, gives the clique or the
independent set. -/
theorem clique_or_indep_of_vertex {M N L s t : Nat} (hM : Arrows M s (t + 1)) (hN : Arrows N (s + 1) t)
    (G : Graph (Fin L)) (v : Fin L)
    (h : M ≤ G.deg v ∨ N ≤ card fun y => True ∧ v ≠ y ∧ G.adj v y = false) :
    G.HasClique (s + 1) ∨ G.HasIndep (t + 1) := by
  rcases h with h | h
  · have h : M ≤ card fun y => True ∧ G.adj v y = true :=
      Nat.le_trans h (card_mono fun y hy => ⟨trivial, hy⟩)
    exact (hM.inside G _ h).imp (fun h => (h.cons (S := fun _ => True) trivial).toClique) IndepIn.toIndep
  · exact (hN.inside G _ h).imp CliqueIn.toClique fun h => (h.cons (S := fun _ => True) trivial).toIndep

/-- **The recursion** `R(s+1, t+1) ≤ R(s, t+1) + R(s+1, t)`. The sum must be positive; it is `0` only
for `s = t = 0`. -/
theorem Arrows.step {M N s t : Nat} (hM : Arrows M s (t + 1)) (hN : Arrows N (s + 1) t)
    (hpos : 0 < M + N) : Arrows (M + N) (s + 1) (t + 1) := by
  intro G
  have h := deg_add_codeg G ⟨0, hpos⟩
  exact clique_or_indep_of_vertex hM hN G ⟨0, hpos⟩ (by omega)

/-- **The parity refinement**: when both bounds are even and the first is
positive, one vertex fewer is enough.
A counterexample would be regular of odd degree on an odd number of vertices. -/
theorem Arrows.step_even {a b s t : Nat} (hM : Arrows (2 * a) s (t + 1)) (hN : Arrows (2 * b) (s + 1) t)
    (ha : 0 < a) : Arrows (2 * a + 2 * b - 1) (s + 1) (t + 1) := by
  intro G
  by_cases h : ∃ v, 2 * a ≤ G.deg v ∨ 2 * b ≤ card fun y => True ∧ v ≠ y ∧ G.adj v y = false
  · obtain ⟨v, hv⟩ := h
    exact clique_or_indep_of_vertex hM hN G v hv
  · have hreg : ∀ v, G.deg v = 2 * a - 1 := by
      intro v
      have h1 := deg_add_codeg G v
      have h2 := not_or.1 fun h' => h ⟨v, h'⟩
      omega
    have h1 := G.even_of_regular hreg
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt ha
    have h2 : (2 * (0 + c + 1) + 2 * b - 1) * (2 * (0 + c + 1) - 1) =
        2 * ((c + b) * (2 * c + 1) + c) + 1 := by
      rw [show 2 * (0 + c + 1) + 2 * b - 1 = 2 * (c + b) + 1 by omega,
        show 2 * (0 + c + 1) - 1 = 2 * c + 1 by omega]
      grind
    omega

/-- The binomial bound with shifted indices. -/
theorem arrows_choose : ∀ s t : Nat, Arrows (choose (s + t) s) (s + 1) (t + 1)
  | 0, t => by rw [choose_zero_right]; exact arrows_one_left _
  | s + 1, 0 => by rw [Nat.add_zero, choose_self]; exact (arrows_one_left _).symm
  | s + 1, t + 1 => by
    have h1 := arrows_choose s (t + 1)
    have h2 := arrows_choose (s + 1) t
    have e : choose (s + 1 + (t + 1)) (s + 1) = choose (s + (t + 1)) s + choose (s + 1 + t) (s + 1) := by
      rw [show s + 1 + (t + 1) = (s + (t + 1)) + 1 by omega, choose, show s + 1 + t = s + (t + 1) by omega]
    rw [e]
    exact h1.step h2 (Nat.lt_of_lt_of_le (choose_pos (by omega)) (Nat.le_add_right _ _))

/-- **Ramsey's theorem with the bound of Erdős and Szekeres**: for `s, t ≥ 1`, every graph with at
least `C(s + t - 2, s - 1)` vertices contains `K_s` or `t` independent vertices. -/
theorem erdos_szekeres {s t n : Nat} (hs : 1 ≤ s) (ht : 1 ≤ t) (hn : choose (s + t - 2) (s - 1) ≤ n)
    (G : Graph (Fin n)) : G.HasClique s ∨ G.HasIndep t := by
  have h := arrows_choose (s - 1) (t - 1)
  rw [show s - 1 + (t - 1) = s + t - 2 by omega, Nat.sub_add_cancel hs, Nat.sub_add_cancel ht] at h
  exact h.mono hn G

/-- **The same statement for colourings.** Colour every pair of `n` points red or blue. If
`n ≥ C(s + t - 2, s - 1)`, there are `s` points with all pairs red or `t` points with all pairs blue. -/
theorem erdos_szekeres_colouring {s t n : Nat} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hn : choose (s + t - 2) (s - 1) ≤ n) (red : Fin n → Fin n → Bool) (hsymm : ∀ x y, red x y = red y x) :
    (∃ A : Fin n → Prop, card A = s ∧ ∀ x y, A x → A y → x ≠ y → red x y = true) ∨
      ∃ B : Fin n → Prop, card B = t ∧ ∀ x y, B x → B y → x ≠ y → red x y = false := by
  let G : Graph (Fin n) :=
    { adj := fun x y => !decide (x = y) && red x y
      symm := fun x y => by rw [hsymm x y, decide_eq_decide.2 (eq_comm (a := x) (b := y))]
      irrefl := fun x => by simp }
  rcases erdos_szekeres hs ht hn G with h | h
  · obtain ⟨A, h1, h2⟩ := hasClique_iff_set.1 h
    exact .inl ⟨A, h1, fun x y hx hy hne => by simpa [G, hne] using h2 x y hx hy hne⟩
  · obtain ⟨B, h1, h2⟩ := hasIndep_iff_set.1 h
    exact .inr ⟨B, h1, fun x y hx hy hne => by simpa [G, hne] using h2 x y hx hy hne⟩

/-! ## Ramsey numbers -/

theorem exists_arrows : ∀ s t : Nat, ∃ N, Arrows N s t
  | 0, t => ⟨0, arrows_zero_left t⟩
  | _ + 1, 0 => ⟨0, (arrows_zero_left _).symm⟩
  | s + 1, t + 1 => ⟨_, arrows_choose s t⟩

/-- The Ramsey number `R(s, t)`: the least `N` such that every graph on `N` vertices contains `K_s` or
`t` independent vertices. -/
noncomputable def ramsey (s t : Nat) : Nat := least fun N => Arrows N s t

/-- `N` vertices are enough exactly when `R(s, t) ≤ N`. -/
theorem arrows_iff {N s t : Nat} : Arrows N s t ↔ ramsey s t ≤ N := by
  obtain ⟨M, hM⟩ := exists_arrows s t
  have h := isLeast_least (p := fun N => Arrows N s t) hM
  exact ⟨h.2 N, fun hN => h.1.mono hN⟩

theorem arrows_ramsey (s t : Nat) : Arrows (ramsey s t) s t := arrows_iff.2 (Nat.le_refl _)

/-- An exact value from an upper bound and one graph. -/
theorem ramsey_eq {N s t : Nat} (h1 : Arrows (N + 1) s t) (G : Graph (Fin N)) (h2 : ¬ G.HasClique s)
    (h3 : ¬ G.HasIndep t) : ramsey s t = N + 1 := by
  have h4 := arrows_iff.1 h1
  have h5 : ¬ ramsey s t ≤ N := fun h => (arrows_iff.2 h G).elim h2 h3
  omega

theorem ramsey_symm (s t : Nat) : ramsey s t = ramsey t s :=
  Nat.le_antisymm (arrows_iff.1 (arrows_ramsey t s).symm) (arrows_iff.1 (arrows_ramsey s t).symm)

theorem ramsey_zero (t : Nat) : ramsey 0 t = 0 := Nat.le_zero.1 (arrows_iff.1 (arrows_zero_left t))

theorem ramsey_pos {s t : Nat} (hs : 1 ≤ s) (ht : 1 ≤ t) : 1 ≤ ramsey s t := by
  apply Classical.byContradiction
  intro h
  have h0 : Arrows 0 s t := arrows_iff.2 (by omega)
  have key : ∀ l : List (Fin 0), l.length = 0 := fun l => match l with
    | [] => rfl
    | x :: _ => x.elim0
  rcases h0 ⟨fun _ _ => false, fun _ _ => rfl, fun _ => rfl⟩ with ⟨l, h1, _⟩ | ⟨l, h1, _⟩ <;>
    have := key l <;> omega

/-- `R(1, t) = 1` for `t ≥ 1`. -/
theorem ramsey_one {t : Nat} (ht : 1 ≤ t) : ramsey 1 t = 1 :=
  Nat.le_antisymm (arrows_iff.1 (arrows_one_left t)) (ramsey_pos (Nat.le_refl _) ht)

/-- `R(2, t) = t` for `t ≥ 1`: a graph without edges on `t - 1` vertices is too small. -/
theorem ramsey_two {t : Nat} (ht : 1 ≤ t) : ramsey 2 t = t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [Nat.add_comm]
  refine ramsey_eq (arrows_two_left _) ⟨fun _ _ => false, fun _ _ => rfl, fun _ => rfl⟩ ?_ ?_
  · rintro ⟨l, h1, h2⟩
    match l, h1 with
    | [x, y], _ => simp at h2
  · rw [hasIndep_iff_compl]
    intro h
    have := clique_le_size h
    rw [size_fin] at this
    omega

/-- The binomial bound for Ramsey numbers. -/
theorem ramsey_le_choose {s t : Nat} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ramsey s t ≤ choose (s + t - 2) (s - 1) := arrows_iff.1 fun G => erdos_szekeres hs ht (Nat.le_refl _) G

/-- **The recursion for Ramsey numbers**, for `s, t ≥ 1` with `s + t ≥ 3`. -/
theorem ramsey_step {s t : Nat} (hs : 1 ≤ s) (ht : 1 ≤ t) (h : 3 ≤ s + t) :
    ramsey s t ≤ ramsey (s - 1) t + ramsey s (t - 1) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hs
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' ht
  refine arrows_iff.1 (Arrows.step (arrows_ramsey _ _) (arrows_ramsey _ _) ?_)
  rcases Nat.eq_zero_or_pos a with e | e
  · exact Nat.lt_of_lt_of_le (ramsey_pos (s := a + 1) (t := b) hs (by omega)) (Nat.le_add_left _ _)
  · exact Nat.lt_of_lt_of_le (ramsey_pos (s := a) (t := b + 1) e ht) (Nat.le_add_right _ _)

/-- **The parity refinement for Ramsey numbers**, for `s, t ≥ 2`. -/
theorem ramsey_step_even {s t : Nat} (hs : 2 ≤ s) (ht : 2 ≤ t) (h1 : ramsey (s - 1) t % 2 = 0)
    (h2 : ramsey s (t - 1) % 2 = 0) : ramsey s t ≤ ramsey (s - 1) t + ramsey s (t - 1) - 1 := by
  have h3 := ramsey_pos (s := s - 1) (t := t) (by omega) (by omega)
  have h4 := ramsey_pos (s := s) (t := t - 1) (by omega) (by omega)
  obtain ⟨a, ha⟩ : ∃ a, ramsey (s - 1) t = 2 * a := ⟨ramsey (s - 1) t / 2, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, ramsey s (t - 1) = 2 * b := ⟨ramsey s (t - 1) / 2, by omega⟩
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ s by omega)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ t by omega)
  rw [ha, hb]
  refine arrows_iff.1 (Arrows.step_even ?_ ?_ (by omega))
  · rw [← ha]; exact arrows_ramsey _ _
  · rw [← hb]; exact arrows_ramsey _ _

/-- For `s = t = 1` both recursions fail: `R(0, 1) = R(1, 0) = 0` are even and `R(1, 1) = 1`. -/
theorem ramsey_step_fails_at_one :
    ramsey 0 1 = 0 ∧ ramsey 1 0 = 0 ∧ ramsey 1 1 = 1 ∧ ¬ ramsey 1 1 ≤ ramsey 0 1 + ramsey 1 0 := by
  have h1 := ramsey_zero 1
  have h2 := (ramsey_symm 1 0).trans h1
  have h3 := ramsey_one (Nat.le_refl 1)
  omega

/-! ## Four exact values -/

/-- The circulant graph on the residues modulo `n`: the difference of two neighbours lies in `D` in
one of the two directions. -/
def circulant (n : Nat) (D : List Nat) : Graph (Fin n) := ofFn n fun i j => D.contains ((j + n - i) % n)

/-- The function that describes `circulant n D`. -/
def circ (n : Nat) (D : List Nat) (i j : Nat) : Bool :=
  i != j && (D.contains ((j + n - i) % n) || D.contains ((i + n - j) % n))

theorem describes_circ (n : Nat) (D : List Nat) : Describes (circ n D) (circulant n D) := fun _ _ => rfl

/-- An evaluated test that a graph has neither `K_s` nor `t` independent vertices. -/
def avoids (n : Nat) (a : Nat → Nat → Bool) (s t : Nat) : Bool :=
  noClique a (List.range n) [] s && noClique (coAdj a) (List.range n) [] t

theorem avoids_sound {n s t : Nat} {a : Nat → Nat → Bool} {G : Graph (Fin n)} (h : Describes a G)
    (hc : avoids n a s t = true) : ¬ G.HasClique s ∧ ¬ G.HasIndep t := by
  rw [avoids, Bool.and_eq_true] at hc
  exact ⟨not_hasClique h hc.1, not_hasIndep h hc.2⟩

theorem c5_avoids : ¬ (circulant 5 [1]).HasClique 3 ∧ ¬ (circulant 5 [1]).HasIndep 3 :=
  avoids_sound (describes_circ _ _) (by decide +kernel)

/-- The differences `±1` and `4` modulo 8. Since `-4 = 4`, every vertex has degree 3. -/
theorem c8_avoids : ¬ (circulant 8 [1, 4]).HasClique 3 ∧ ¬ (circulant 8 [1, 4]).HasIndep 4 :=
  avoids_sound (describes_circ _ _) (by decide +kernel)

/-- The differences `±1, ±5` modulo 13. -/
theorem c13_avoids : ¬ (circulant 13 [1, 5]).HasClique 3 ∧ ¬ (circulant 13 [1, 5]).HasIndep 5 :=
  avoids_sound (describes_circ _ _) (by decide +kernel)

/-- The Paley graph on the residues modulo 17: neighbours differ by a nonzero square. -/
def paley17 : Graph (Fin 17) := circulant 17 [1, 2, 4, 8, 9, 13, 15, 16]

/-- The Paley graph has neither `K_4` nor four independent vertices. -/
theorem paley17_avoids : ¬ paley17.HasClique 4 ∧ ¬ paley17.HasIndep 4 :=
  avoids_sound (describes_circ _ _) (by decide +kernel)

/-- The listed differences are the nonzero squares modulo 17. -/
theorem paley17_squares (x y : Fin 17) : paley17.adj x y = true ↔
    x ≠ y ∧ ∃ z : Fin 17, (z.1 * z.1 + x.1) % 17 = y.1 := by
  revert x y
  decide +kernel

/-- Multiplication by 3 exchanges edges and non-edges, so the graph is isomorphic to its complement. -/
theorem paley17_selfcomplementary (x y : Fin 17) (h : x ≠ y) :
    paley17.adj ⟨3 * x.1 % 17, Nat.mod_lt _ (by omega)⟩ ⟨3 * y.1 % 17, Nat.mod_lt _ (by omega)⟩ =
      !paley17.adj x y := by
  revert x y
  decide +kernel

/-- Modulo 13 the differences `1, 5, 8, 12` are the nonzero cubes. They are neither the squares nor the
non-squares: `1` and `12` are squares, `5` and `8` are not. -/
theorem differences13 :
    (∀ d : Fin 13, d.1 ∈ [1, 5, 8, 12] ↔ d.1 ≠ 0 ∧ ∃ z : Fin 13, z.1 * z.1 * z.1 % 13 = d.1) ∧
      (∃ z : Fin 13, z.1 * z.1 % 13 = 1) ∧ (∃ z : Fin 13, z.1 * z.1 % 13 = 12) ∧
      (¬ ∃ z : Fin 13, z.1 * z.1 % 13 = 5) ∧ ¬ ∃ z : Fin 13, z.1 * z.1 % 13 = 8 := by
  decide +kernel

/-- `R(3, 3) = 6`. -/
theorem ramsey_3_3 : ramsey 3 3 = 6 :=
  ramsey_eq ((arrows_two_left 3).step (arrows_two_left 3).symm (by omega)) _ c5_avoids.1 c5_avoids.2

/-- `R(3, 4) = 9`. The upper bound uses parity: `R(2, 4) = 4` and `R(3, 3) = 6` are even. -/
theorem ramsey_3_4 : ramsey 3 4 = 9 :=
  ramsey_eq ((arrows_two_left 4).step_even (a := 2) (b := 3) (arrows_iff.2 (Nat.le_of_eq ramsey_3_3))
    (by omega)) _ c8_avoids.1 c8_avoids.2

/-- `R(3, 5) = 14`. -/
theorem ramsey_3_5 : ramsey 3 5 = 14 :=
  ramsey_eq ((arrows_two_left 5).step (arrows_iff.2 (Nat.le_of_eq ramsey_3_4)) (by omega)) _
    c13_avoids.1 c13_avoids.2

/-- `R(4, 4) = 18`. -/
theorem ramsey_4_4 : ramsey 4 4 = 18 :=
  ramsey_eq ((arrows_iff.2 (Nat.le_of_eq ramsey_3_4)).step
    (arrows_iff.2 (Nat.le_of_eq ramsey_3_4)).symm (by omega)) _ paley17_avoids.1 paley17_avoids.2

/-- The binomial bound is not sharp from `R(3, 4)` on: it gives 6, 10, 15 and 20. -/
theorem binomial_bound_values :
    choose 4 2 = 6 ∧ choose 5 2 = 10 ∧ choose 6 2 = 15 ∧ choose 6 3 = 20 := by decide

end ExtremalRamsey
