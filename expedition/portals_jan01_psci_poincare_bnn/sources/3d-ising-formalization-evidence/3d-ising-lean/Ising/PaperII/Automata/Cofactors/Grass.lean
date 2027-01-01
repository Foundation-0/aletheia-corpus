import Ising.PaperII.Automata.Cofactors.Comb

/-!
# Stage AI: the exterior-algebra calculus of the proof of `mod:lem-cofactor` (tex l.2030-2089)

In the coefficient model of the exterior algebra (file `CubAIDefs`): an element is a function
`x : Finset V → R`, `θ_j` acts by `cubAI_theta j`, the left derivative `∂_a` by `cubAI_deriv a`,
the top coefficient `𝓘_V x` is `x univ`, and `exp Ω_A` is `cubAI_expOmega A`
(`S ↦ Pf(A_S)`).

* `cubAI_deriv_theta`, `cubAI_theta_theta`: `∂_a θ_b = δ_{ab} - θ_b ∂_a`, `θ_a θ_b = -θ_b θ_a`;
* `cubAI_deriv_univ`: the top coefficient of `∂_a x` vanishes;
* `cubAI_deriv_expOmega`: `∂_a exp Ω_A = (∑_j A_{aj} θ_j) exp Ω_A` for skew-symmetric `A` with
  zero diagonal (row expansion and alien row expansion, file `CubAIComb`);
* `cubAI_thetaList_jacobi`: the claim `C_A(I) = (-1)^r Pf(G_I)` of the paper (l.2043), in the
  form `𝓘_V(θ_{I 0} ⋯ θ_{I (2m-1)} exp Ω_A) = Pf A · (-1)^m · Pf(G_I)` for every list `I`
  (repeated entries allowed) and every left inverse `G` of `A`;
* `cubAI_pfAdj_mul`: `∑_j A_{aj} 𝓘_V(θ_u θ_j exp Ω_A) = δ_{au} Pf A` (no inverse needed);
* `cubAI_constrained_eq`, `cubAI_constrained_one`: the constrained matching sums as top
  coefficients (l.2078-2088);
* `cubAI_thetaList_castAdd`: the top coefficient for the increasing list of the first `2m`
  points of `Fin (2m + 2)`.

Auxiliary results (prefix `cubAI_gr_`): the behaviour of `cubAI_pos` under insertion and
removal of a point, linearity of `θ_j` and of `θ_{T 0} ⋯ θ_{T (n-1)}`, the sign for moving `θ_j`
past a list, the graded Leibniz rule for `∂_a` through a list (`cubAI_gr_leibniz`), one
induction step of the minor identity (`cubAI_gr_jacobi_step`), and the constrained matching sums
on an arbitrary finite set (`cubAI_gr_constrained_on`).
-/

set_option autoImplicit false

open Finset

namespace Ising3D

variable {V : Type*} [Fintype V] [LinearOrder V] {R : Type*} [CommRing R]

omit [Fintype V] in
/-- Inserting a point `a ∉ S` raises the number of points of `S` below `b` by one if `a < b`
and leaves it unchanged otherwise. -/
theorem cubAI_gr_pos_insert {S : Finset V} {a : V} (ha : a ∉ S) (b : V) :
    cubAI_pos (insert a S) b = cubAI_pos S b + if a < b then 1 else 0 := by
  unfold cubAI_pos
  rw [Finset.filter_insert]
  by_cases h : a < b
  · simp only [h, ↓reduceIte]
    rw [Finset.card_insert_of_notMem (by simp [ha])]
  · simp [h]

omit [Fintype V] in
/-- For `b ∈ S`, the number of points of `S` below `a` is the number of points of `S \ {b}`
below `a`, plus one if `b < a`. -/
theorem cubAI_gr_pos_erase {S : Finset V} {b : V} (hb : b ∈ S) (a : V) :
    cubAI_pos S a = cubAI_pos (S.erase b) a + if b < a then 1 else 0 := by
  conv_lhs => rw [← Finset.insert_erase hb]
  exact cubAI_gr_pos_insert (Finset.notMem_erase b S) a

omit [Fintype V] in
/-- Removing the point `a` itself does not change the number of points below `a`. -/
theorem cubAI_gr_pos_erase_self (S : Finset V) (a : V) :
    cubAI_pos (S.erase a) a = cubAI_pos S a := by
  by_cases ha : a ∈ S
  · rw [cubAI_gr_pos_erase ha a]
    simp
  · rw [Finset.erase_eq_of_notMem ha]

omit [Fintype V] in
/-- For `a < b` with `a ∈ S`, the points of `S` below `b` are those below `a`, the point `a`, and
the points strictly between `a` and `b`. -/
theorem cubAI_gr_pos_split {S : Finset V} {a b : V} (hab : a < b) (ha : a ∈ S) :
    cubAI_pos S b = cubAI_pos S a + 1 + (S.filter fun w ↦ a < w ∧ w < b).card := by
  unfold cubAI_pos
  rw [← Finset.card_filter_add_card_filter_not (p := fun w ↦ w ≤ a)]
  rw [Finset.filter_filter, Finset.filter_filter]
  congr 1
  · have h1 : (S.filter fun w ↦ w < b ∧ w ≤ a) = insert a (S.filter fun w ↦ w < a) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hw, hwb, hwa⟩
        rcases hwa.lt_or_eq with h | h
        · exact Or.inr ⟨hw, h⟩
        · exact Or.inl h
      · rintro (rfl | ⟨hw, hwa⟩)
        · exact ⟨ha, hab, le_rfl⟩
        · exact ⟨hw, hwa.trans hab, hwa.le⟩
    rw [h1, Finset.card_insert_of_notMem (by simp)]
  · congr 1
    ext w
    simp only [Finset.mem_filter, not_le]
    tauto

omit [Fintype V] in
/-- The anticommutation relation `∂_a θ_b = δ_{ab} - θ_b ∂_a`. -/
theorem cubAI_deriv_theta (a b : V) (x : Finset V → R) :
    cubAI_deriv a (cubAI_theta b x) =
      fun S ↦ (if a = b then x S else 0) - cubAI_theta b (cubAI_deriv a x) S := by
  funext S
  unfold cubAI_deriv cubAI_theta
  by_cases hab : a = b
  · subst hab
    by_cases ha : a ∈ S
    · simp only [ha, ↓reduceIte, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
        cubAI_gr_pos_erase_self, Finset.insert_erase ha]
      rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
      simp
    · simp only [ha, ↓reduceIte, Finset.mem_insert, true_or, Finset.erase_insert ha]
      rw [cubAI_gr_pos_insert ha a]
      simp only [lt_irrefl, ↓reduceIte, add_zero]
      rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
      simp
  · simp only [hab, ↓reduceIte, zero_sub]
    by_cases ha : a ∈ S
    · have : a ∈ S.erase b := Finset.mem_erase.mpr ⟨hab, ha⟩
      simp [ha, this]
    · by_cases hb : b ∈ S
      · have h1 : a ∉ S.erase b := fun h ↦ ha (Finset.mem_of_mem_erase h)
        have h2 : b ∈ insert a S := Finset.mem_insert_of_mem hb
        simp only [ha, h1, hb, h2, ↓reduceIte, Finset.erase_insert_of_ne hab]
        rw [cubAI_gr_pos_insert ha b, cubAI_gr_pos_erase hb a]
        rcases lt_or_gt_of_ne hab with h | h
        · simp only [h, ↓reduceIte, not_lt_of_gt h, add_zero, pow_succ]
          ring
        · simp only [h, ↓reduceIte, not_lt_of_gt h, add_zero, pow_succ]
          ring
      · have h2 : b ∉ insert a S := by
          simp only [Finset.mem_insert, not_or]
          exact ⟨Ne.symm hab, hb⟩
        simp [ha, hb, h2]

omit [Fintype V] in
/-- The anticommutation relation `θ_a θ_b = -θ_b θ_a`. -/
theorem cubAI_theta_theta (a b : V) (x : Finset V → R) :
    cubAI_theta a (cubAI_theta b x) = fun S ↦ -cubAI_theta b (cubAI_theta a x) S := by
  funext S
  unfold cubAI_theta
  by_cases hab : a = b
  · subst hab
    simp
  · by_cases ha : a ∈ S
    · by_cases hb : b ∈ S
      · have h1 : b ∈ S.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩
        have h2 : a ∈ S.erase b := Finset.mem_erase.mpr ⟨hab, ha⟩
        simp only [ha, hb, h1, h2, ↓reduceIte, Finset.erase_right_comm (a := a) (b := b)]
        rw [cubAI_gr_pos_erase hb a, cubAI_gr_pos_erase ha b]
        rcases lt_or_gt_of_ne hab with h | h
        · simp only [h, ↓reduceIte, not_lt_of_gt h, add_zero, pow_succ]
          ring
        · simp only [h, ↓reduceIte, not_lt_of_gt h, add_zero, pow_succ]
          ring
      · have h1 : b ∉ S.erase a := fun h ↦ hb (Finset.mem_of_mem_erase h)
        simp [hb, h1]
    · have h1 : a ∉ S.erase b := fun h ↦ ha (Finset.mem_of_mem_erase h)
      simp [ha, h1]

/-- The top coefficient of a derivative vanishes: `𝓘_V (∂_a x) = 0`. -/
theorem cubAI_deriv_univ (a : V) (x : Finset V → R) : cubAI_deriv a x univ = 0 := by
  simp [cubAI_deriv]

/-- `∂_a exp Ω_A = (∑_j A_{aj} θ_j) exp Ω_A` (paper, l.2056-2059) for a skew-symmetric matrix
with zero diagonal. -/
theorem cubAI_deriv_expOmega (A : Matrix V V R) (hA : cubAI_IsAlt A) (a : V) :
    cubAI_deriv a (cubAI_expOmega A) =
      fun S ↦ ∑ j, A a j * cubAI_theta j (cubAI_expOmega A) S := by
  funext S
  have hsum : ∑ j, A a j * cubAI_theta j (cubAI_expOmega A) S =
      ∑ j ∈ S, A a j * ((-1) ^ cubAI_pos S j * cubAI_pfOn A (S.erase j)) := by
    simp only [cubAI_theta, cubAI_expOmega, mul_ite, mul_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsum]
  unfold cubAI_deriv cubAI_expOmega
  by_cases ha : a ∈ S
  · simp only [ha, ↓reduceIte]
    exact (cubAI_pfOn_alien A hA ha).symm
  · simp only [ha, ↓reduceIte]
    exact cubAI_pfOn_insert_pos A hA ha

omit [Fintype V] in
/-- `θ_j` commutes with finite linear combinations:
`θ_j (∑_k c_k f_k) = ∑_k c_k θ_j f_k`. -/
theorem cubAI_gr_theta_lin {ι : Type*} (j : V) (s : Finset ι) (c : ι → R)
    (f : ι → Finset V → R) :
    cubAI_theta j (fun S ↦ ∑ k ∈ s, c k * f k S) =
      fun S ↦ ∑ k ∈ s, c k * cubAI_theta j (f k) S := by
  funext S
  unfold cubAI_theta
  split_ifs
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  · simp

omit [Fintype V] in
/-- `θ_j` is additive: `θ_j (f + g) = θ_j f + θ_j g`. -/
theorem cubAI_gr_theta_add (j : V) (f g : Finset V → R) :
    cubAI_theta j (fun S ↦ f S + g S) = fun S ↦ cubAI_theta j f S + cubAI_theta j g S := by
  funext S
  unfold cubAI_theta
  split_ifs
  · ring
  · simp

omit [Fintype V] in
/-- `θ_j` commutes with scalar multiplication: `θ_j (c f) = c θ_j f`. -/
theorem cubAI_gr_theta_mul (j : V) (c : R) (f : Finset V → R) :
    cubAI_theta j (fun S ↦ c * f S) = fun S ↦ c * cubAI_theta j f S := by
  funext S
  unfold cubAI_theta
  split_ifs
  · ring
  · simp

omit [Fintype V] in
/-- `θ_j` commutes with finite sums: `θ_j (∑_k f_k) = ∑_k θ_j f_k`. -/
theorem cubAI_gr_theta_sum {ι : Type*} (j : V) (s : Finset ι) (f : ι → Finset V → R) :
    cubAI_theta j (fun S ↦ ∑ k ∈ s, f k S) = fun S ↦ ∑ k ∈ s, cubAI_theta j (f k) S := by
  funext S
  unfold cubAI_theta
  split_ifs
  · rw [Finset.mul_sum]
  · simp

omit [Fintype V] in
/-- `θ_j` applied to `[P] f` (a constant condition `P`) is `[P] θ_j f`. -/
theorem cubAI_gr_theta_ite (j : V) (P : Prop) [Decidable P] (f : Finset V → R) :
    cubAI_theta j (fun S ↦ if P then f S else 0) =
      fun S ↦ if P then cubAI_theta j f S else 0 := by
  funext S
  unfold cubAI_theta
  split_ifs <;> simp

omit [Fintype V] in
/-- Left multiplication by `θ_{T 0} ⋯ θ_{T (n-1)}` commutes with finite linear combinations. -/
theorem cubAI_gr_thetaList_lin {ι : Type*} (n : ℕ) (T : Fin n → V) (s : Finset ι)
    (c : ι → R) (f : ι → Finset V → R) :
    cubAI_thetaList n T (fun S ↦ ∑ k ∈ s, c k * f k S) =
      fun S ↦ ∑ k ∈ s, c k * cubAI_thetaList n T (f k) S := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show cubAI_theta (T 0) (cubAI_thetaList n (Fin.tail T) (fun S ↦ ∑ k ∈ s, c k * f k S)) =
      fun S ↦ ∑ k ∈ s, c k * cubAI_theta (T 0) (cubAI_thetaList n (Fin.tail T) (f k)) S
    rw [ih]
    exact cubAI_gr_theta_lin _ _ _ _

omit [Fintype V] in
/-- Moving `θ_j` to the left past a list of `n` generators costs the sign `(-1)^n`:
`θ_{T 0} ⋯ θ_{T (n-1)} θ_j y = (-1)^n θ_j θ_{T 0} ⋯ θ_{T (n-1)} y`. -/
theorem cubAI_gr_thetaList_theta (n : ℕ) (T : Fin n → V) (j : V) (y : Finset V → R) :
    cubAI_thetaList n T (cubAI_theta j y) =
      fun S ↦ (-1) ^ n * cubAI_theta j (cubAI_thetaList n T y) S := by
  induction n with
  | zero =>
    funext S
    simp [cubAI_thetaList]
  | succ n ih =>
    show cubAI_theta (T 0) (cubAI_thetaList n (Fin.tail T) (cubAI_theta j y)) =
      fun S ↦ (-1) ^ (n + 1) *
        cubAI_theta j (cubAI_theta (T 0) (cubAI_thetaList n (Fin.tail T) y)) S
    rw [ih, cubAI_gr_theta_mul]
    funext S
    rw [cubAI_theta_theta, pow_succ]
    ring

omit [Fintype V] in
/-- **Graded Leibniz rule through a list.** For `T : Fin (n + 1) → V`,
`∂_a (θ_{T 0} ⋯ θ_{T n} x)` equals
`∑_k (-1)^k δ_{a, T k} θ_{T ∖ k} x + (-1)^{n+1} θ_{T 0} ⋯ θ_{T n} ∂_a x`,
where `T ∖ k = T ∘ k.succAbove` is the list with the `k`-th entry omitted. -/
theorem cubAI_gr_leibniz (a : V) (n : ℕ) (T : Fin (n + 1) → V) (x : Finset V → R) :
    cubAI_deriv a (cubAI_thetaList (n + 1) T x) = fun S ↦
      ∑ k : Fin (n + 1), (-1) ^ (k : ℕ) *
          (if a = T k then cubAI_thetaList n (T ∘ k.succAbove) x S else 0) +
        (-1) ^ (n + 1) * cubAI_thetaList (n + 1) T (cubAI_deriv a x) S := by
  induction n with
  | zero =>
    show cubAI_deriv a (cubAI_theta (T 0) x) = _
    rw [cubAI_deriv_theta]
    funext S
    rw [Fin.sum_univ_succ, Fin.sum_univ_zero]
    show _ = (-1) ^ 0 * (if a = T 0 then x S else 0) + 0 +
      (-1) ^ (0 + 1) * cubAI_theta (T 0) (cubAI_deriv a x) S
    ring
  | succ n ih =>
    show cubAI_deriv a (cubAI_theta (T 0) (cubAI_thetaList (n + 1) (Fin.tail T) x)) = _
    rw [cubAI_deriv_theta, ih (Fin.tail T)]
    simp only [cubAI_gr_theta_add, cubAI_gr_theta_sum, cubAI_gr_theta_mul, cubAI_gr_theta_ite]
    have hk : ∀ k : Fin (n + 1), cubAI_thetaList (n + 1) (T ∘ k.succ.succAbove) x =
        cubAI_theta (T 0) (cubAI_thetaList n (Fin.tail T ∘ k.succAbove) x) := by
      intro k
      show cubAI_theta ((T ∘ k.succ.succAbove) 0)
          (cubAI_thetaList n (Fin.tail (T ∘ k.succ.succAbove)) x) = _
      have h1 : Fin.tail (T ∘ k.succ.succAbove) = Fin.tail T ∘ k.succAbove := by
        funext i
        simp [Fin.tail, Fin.succ_succAbove_succ]
      rw [h1, Function.comp_apply, Fin.succ_succAbove_zero]
    have h0 : T ∘ (0 : Fin (n + 2)).succAbove = Fin.tail T := by
      funext i
      simp [Fin.tail]
    funext S
    have hR : ∑ k : Fin (n + 2), (-1) ^ (k : ℕ) *
        (if a = T k then cubAI_thetaList (n + 1) (T ∘ k.succAbove) x S else 0) =
        (if a = T 0 then cubAI_thetaList (n + 1) (Fin.tail T) x S else 0) -
        ∑ k : Fin (n + 1), (-1) ^ (k : ℕ) * (if a = Fin.tail T k then
          cubAI_theta (T 0) (cubAI_thetaList n (Fin.tail T ∘ k.succAbove) x) S else 0) := by
      rw [Fin.sum_univ_succ, h0]
      simp only [hk, Fin.val_zero, Fin.val_succ, pow_zero, one_mul, pow_succ, mul_neg, mul_one,
        neg_mul, Finset.sum_neg_distrib]
      rw [sub_eq_add_neg]
      rfl
    have hl : cubAI_thetaList (n + 1 + 1) T (cubAI_deriv a x) S =
        cubAI_theta (T 0) (cubAI_thetaList (n + 1) (Fin.tail T) (cubAI_deriv a x)) S := rfl
    rw [hR, hl]
    ring

/-- One step of the induction for the Pfaffian minor identity: if
`𝓘_V(θ_J exp Ω_A) = Pf A (-1)^m Pf(G_J)` for all lists `J` of length `2m`, then the same holds
with `m + 1` for all lists of length `2m + 2` (paper, l.2060-2076). -/
theorem cubAI_gr_jacobi_step (A G : Matrix V V R) (hA : cubAI_IsAlt A) (hGA : G * A = 1)
    (m : ℕ) (ih : ∀ J : Fin (2 * m) → V, cubAI_thetaList (2 * m) J (cubAI_expOmega A) univ =
      cubAI_Pf A * (-1) ^ m * cubAI_Pf (G.submatrix J J))
    (I : Fin (2 * m + 2) → V) :
    cubAI_thetaList (2 * m + 2) I (cubAI_expOmega A) univ =
      cubAI_Pf A * (-1) ^ (m + 1) * cubAI_Pf (G.submatrix I I) := by
  obtain ⟨i, T, rfl⟩ : ∃ (i : V) (T : Fin (2 * m + 1) → V), I = Fin.cons i T :=
    ⟨I 0, Fin.tail I, (Fin.cons_self_tail I).symm⟩
  have key : ∀ a, ∑ j, A a j * cubAI_theta j
      (cubAI_thetaList (2 * m + 1) T (cubAI_expOmega A)) univ =
      -∑ k : Fin (2 * m + 1), (-1) ^ (k : ℕ) * (if a = T k then
        cubAI_thetaList (2 * m) (T ∘ k.succAbove) (cubAI_expOmega A) univ else 0) := by
    intro a
    have h0 := congrFun (cubAI_gr_leibniz a (2 * m) T (cubAI_expOmega A)) univ
    rw [cubAI_deriv_univ, cubAI_deriv_expOmega A hA a, cubAI_gr_thetaList_lin] at h0
    simp only [cubAI_gr_thetaList_theta] at h0
    have hsq : ((-1 : R) ^ (2 * m + 1)) * (-1) ^ (2 * m + 1) = 1 := by
      rw [← pow_add]
      exact Even.neg_one_pow ⟨2 * m + 1, rfl⟩
    have h2 : ∑ j, A a j * ((-1) ^ (2 * m + 1) * cubAI_theta j
        (cubAI_thetaList (2 * m + 1) T (cubAI_expOmega A)) univ) =
        (-1) ^ (2 * m + 1) * ∑ j, A a j * cubAI_theta j
        (cubAI_thetaList (2 * m + 1) T (cubAI_expOmega A)) univ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [h2, ← mul_assoc, hsq, one_mul] at h0
    linear_combination -h0
  have hy : cubAI_theta i (cubAI_thetaList (2 * m + 1) T (cubAI_expOmega A)) univ =
      ∑ a, G i a * ∑ j, A a j * cubAI_theta j
        (cubAI_thetaList (2 * m + 1) T (cubAI_expOmega A)) univ := by
    have h1 : cubAI_theta i (cubAI_thetaList (2 * m + 1) T (cubAI_expOmega A)) univ =
        ∑ j, (G * A) i j * cubAI_theta j
          (cubAI_thetaList (2 * m + 1) T (cubAI_expOmega A)) univ := by
      rw [hGA]
      simp [Matrix.one_apply]
    rw [h1]
    simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hL : ∑ a, G i a * -∑ k : Fin (2 * m + 1), (-1) ^ (k : ℕ) * (if a = T k then
      cubAI_thetaList (2 * m) (T ∘ k.succAbove) (cubAI_expOmega A) univ else 0) =
      -∑ k : Fin (2 * m + 1), (-1) ^ (k : ℕ) * G i (T k) *
        cubAI_thetaList (2 * m) (T ∘ k.succAbove) (cubAI_expOmega A) univ := by
    simp only [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  show cubAI_theta i (cubAI_thetaList (2 * m + 1) T (cubAI_expOmega A)) univ = _
  rw [hy]
  simp only [key]
  rw [hL, cubAI_Pf_succ_succ, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hc : (Fin.cons i T : Fin (2 * m + 2) → V) ∘ (Fin.succ ∘ k.succAbove) =
      T ∘ k.succAbove := by
    funext l
    simp
  rw [Matrix.submatrix_submatrix, hc, ih]
  simp only [Matrix.submatrix_apply, Fin.cons_zero, Fin.cons_succ]
  ring

/-- **Pfaffian minor identity, list form** (the claim `C_A(I) = (-1)^r Pf(G_I)` of the proof of
`mod:lem-cofactor`, l.2043-2076). For a skew-symmetric `A` with zero diagonal, a left inverse
`G` of `A` and any list `I : Fin (2m) → V`,
`𝓘_V(θ_{I 0} ⋯ θ_{I (2m-1)} exp Ω_A) = Pf A · (-1)^m · Pf(G_I)`, `G_I = (G (I a) (I b))_{a,b}`. -/
theorem cubAI_thetaList_jacobi (A G : Matrix V V R) (hA : cubAI_IsAlt A) (hGA : G * A = 1)
    (m : ℕ) (I : Fin (2 * m) → V) :
    cubAI_thetaList (2 * m) I (cubAI_expOmega A) univ =
      cubAI_Pf A * (-1) ^ m * cubAI_Pf (G.submatrix I I) := by
  induction m with
  | zero =>
    have hu : (univ : Finset (Fin (2 * 0))) = ∅ :=
      Finset.univ_eq_empty_iff.mpr ⟨fun i ↦ i.elim0⟩
    show cubAI_pfOn A univ = _
    rw [cubAI_Pf_eq_pfOn (G.submatrix I I), hu, cubAI_pfOn_empty, cubAI_Pf_eq_pfOn]
    ring
  | succ m ih => exact cubAI_gr_jacobi_step A G hA hGA m ih I

/-- **Pfaffian adjugate.** For a skew-symmetric `A` with zero diagonal,
`∑_j A_{aj} 𝓘_V(θ_u θ_j exp Ω_A) = δ_{au} Pf A`. -/
theorem cubAI_pfAdj_mul (A : Matrix V V R) (hA : cubAI_IsAlt A) (a u : V) :
    ∑ j, A a j * cubAI_thetaList 2 ![u, j] (cubAI_expOmega A) univ =
      if a = u then cubAI_Pf A else 0 := by
  show ∑ j, A a j * cubAI_theta u (cubAI_theta j (cubAI_expOmega A)) univ = _
  have h0 := congrFun (cubAI_deriv_theta a u (cubAI_expOmega A)) univ
  rw [cubAI_deriv_univ, cubAI_deriv_expOmega A hA a, cubAI_gr_theta_lin] at h0
  simp only at h0
  rw [cubAI_Pf_eq_pfOn]
  show _ = if a = u then cubAI_expOmega A univ else 0
  linear_combination h0

omit [Fintype V] in
/-- For `a < b` in `S`, the coefficient of `θ_S` in `θ_a θ_b z` is
`(-1)^{#{w ∈ S : a < w < b}} z(S \ {a, b})`. -/
theorem cubAI_gr_theta_theta_lt (z : Finset V → R) {S : Finset V} {a b : V} (hab : a < b)
    (ha : a ∈ S) (hb : b ∈ S) :
    cubAI_theta a (cubAI_theta b z) S =
      (-1) ^ (S.filter fun w ↦ a < w ∧ w < b).card * z ((S.erase a).erase b) := by
  have hb' : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.ne', hb⟩
  have h1 := cubAI_gr_pos_erase ha b
  have h2 := cubAI_gr_pos_split hab ha
  simp only [hab, ↓reduceIte] at h1
  have h3 : cubAI_pos (S.erase a) b =
      cubAI_pos S a + (S.filter fun w ↦ a < w ∧ w < b).card := by omega
  unfold cubAI_theta
  simp only [ha, hb', ↓reduceIte]
  rw [h3, ← mul_assoc, ← pow_add, ← add_assoc, ← two_mul, pow_add, pow_mul]
  simp

/-- Every perfect matching of `S` consists of pairs of points of `S`. -/
theorem cubAI_gr_subset_sym2 {S : Finset V} {M : Finset (Sym2 V)}
    (hM : M ∈ cubAI_matchingsOn S) : M ⊆ S.sym2 :=
  Finset.mem_powerset.mp (Finset.mem_filter.mp hM).1

omit [Fintype V] [LinearOrder V] in
/-- Every endpoint `u i`, `v i` occurs in the endpoint list `cubAI_pairList r u v`. -/
theorem cubAI_gr_mem_range_pairList (r : ℕ) (u v : Fin r → V) (i : Fin r) :
    u i ∈ Set.range (cubAI_pairList r u v) ∧ v i ∈ Set.range (cubAI_pairList r u v) := by
  induction r with
  | zero => exact i.elim0
  | succ r ih =>
    rw [cubAI_pairList_succ]
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact ⟨⟨(0 : Fin (2 * r + 2)), by simp⟩, ⟨(0 : Fin (2 * r + 1)).succ, by simp⟩⟩
    · obtain ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ := ih (Fin.tail u) (Fin.tail v) j
      refine ⟨⟨k.succ.succ, ?_⟩, ⟨l.succ.succ, ?_⟩⟩
      · simp only [Fin.cons_succ]
        exact hk
      · simp only [Fin.cons_succ]
        exact hl

/-- Set version of the constrained matching sums: for every finite set `S` and oriented edges
`(u i, v i)` with injective endpoint list, the signed sum over the perfect matchings of `S`
containing every `{u i, v i}` is `(∏_i A_{u_i v_i})` times the coefficient of `θ_S` in
`θ_{u_0} θ_{v_0} ⋯ θ_{u_{r-1}} θ_{v_{r-1}} exp Ω_A`. -/
theorem cubAI_gr_constrained_on (A : Matrix V V R) (hA : cubAI_IsAlt A) (r : ℕ) :
    ∀ (u v : Fin r → V), Function.Injective (cubAI_pairList r u v) → ∀ S : Finset V,
      ∑ M ∈ (cubAI_matchingsOn S).filter (fun M ↦ ∀ i, s(u i, v i) ∈ M),
          (-1) ^ cubAI_cr M * ∏ e ∈ M, A e.inf e.sup =
        (∏ i, A (u i) (v i)) *
          cubAI_thetaList (2 * r) (cubAI_pairList r u v) (cubAI_expOmega A) S := by
  induction r with
  | zero =>
    intro u v _ S
    simp only [IsEmpty.forall_iff, Finset.filter_true, Finset.univ_eq_empty,
      Finset.prod_empty, one_mul]
    rfl
  | succ r ih =>
    intro u v hI S
    have hI' : Function.Injective (Fin.cons (u 0) (Fin.cons (v 0)
        (cubAI_pairList r (Fin.tail u) (Fin.tail v))) : Fin (2 * r + 1 + 1) → V) := hI
    rw [Fin.cons_injective_iff, Fin.cons_injective_iff] at hI'
    obtain ⟨hu0, hv0, hP⟩ := hI'
    have hne : u 0 ≠ v 0 := fun h ↦ hu0 ⟨0, by simp [h]⟩
    have hedge : ∀ i : Fin r, s(u i.succ, v i.succ) ≠ s(u 0, v 0) := by
      intro i h
      obtain ⟨hui, -⟩ := cubAI_gr_mem_range_pairList r (Fin.tail u) (Fin.tail v) i
      have hu' : u i.succ ∈ Set.range (cubAI_pairList r (Fin.tail u) (Fin.tail v)) := hui
      rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
      · obtain ⟨k, hk⟩ := hu'
        exact hu0 ⟨k.succ, by simp [hk, h1]⟩
      · exact hv0 (h1 ▸ hu')
    have hRHS : cubAI_thetaList (2 * (r + 1)) (cubAI_pairList (r + 1) u v) (cubAI_expOmega A) S =
        cubAI_theta (u 0) (cubAI_theta (v 0) (cubAI_thetaList (2 * r)
          (cubAI_pairList r (Fin.tail u) (Fin.tail v)) (cubAI_expOmega A))) S := rfl
    rw [hRHS]
    by_cases hS : u 0 ∈ S ∧ v 0 ∈ S
    · obtain ⟨hu, hv⟩ := hS
      have hLHS : ∀ a b, a < b → s(u 0, v 0) = s(a, b) → a ∈ S → b ∈ S →
          ∑ M ∈ (cubAI_matchingsOn S).filter (fun M ↦ ∀ i, s(u i, v i) ∈ M),
            (-1) ^ cubAI_cr M * ∏ e ∈ M, A e.inf e.sup =
          (-1) ^ (S.filter fun w ↦ a < w ∧ w < b).card * A a b *
            ((∏ i, A (Fin.tail u i) (Fin.tail v i)) * cubAI_thetaList (2 * r)
              (cubAI_pairList r (Fin.tail u) (Fin.tail v)) (cubAI_expOmega A)
              ((S.erase a).erase b)) := by
        intro a b hab hs ha hb
        have h1 : ∑ M ∈ (cubAI_matchingsOn S).filter (fun M ↦ ∀ i, s(u i, v i) ∈ M),
            (-1) ^ cubAI_cr M * ∏ e ∈ M, A e.inf e.sup =
            ∑ M ∈ (cubAI_matchingsOn S).filter (fun M ↦ s(a, b) ∈ M), (-1) ^ cubAI_cr M *
              (if ∀ i : Fin r, s(u i.succ, v i.succ) ∈ M then ∏ e ∈ M, A e.inf e.sup
                else 0) := by
          rw [Finset.sum_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun M _ ↦ ?_
          have hiff : (∀ i, s(u i, v i) ∈ M) ↔
              s(a, b) ∈ M ∧ ∀ i : Fin r, s(u i.succ, v i.succ) ∈ M := by
            rw [Fin.forall_fin_succ, ← hs]
          by_cases h0 : s(a, b) ∈ M <;>
            by_cases h' : ∀ i : Fin r, s(u i.succ, v i.succ) ∈ M <;> simp [hiff, h0, h']
        rw [h1, cubAI_sum_matchingsOn_edge S hab ha hb]
        rw [← ih (Fin.tail u) (Fin.tail v) hP, Finset.sum_filter, Finset.mul_sum,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun M hM ↦ ?_
        have hnot : s(a, b) ∉ M := by
          intro h
          have h2 := Finset.mk_mem_sym2_iff.mp (cubAI_gr_subset_sym2 hM h)
          simp at h2
        have hcond : (∀ i : Fin r, s(u i.succ, v i.succ) ∈ insert s(a, b) M) ↔
            ∀ i : Fin r, s(Fin.tail u i, Fin.tail v i) ∈ M := by
          refine forall_congr' fun i ↦ ?_
          rw [Finset.mem_insert]
          have h3 := hedge i
          rw [hs] at h3
          simp only [h3, false_or]
          rfl
        rw [Finset.prod_insert hnot]
        simp only [hcond, Sym2.inf_mk, Sym2.sup_mk, inf_of_le_left hab.le,
          sup_of_le_right hab.le]
        split_ifs <;> ring
      have hprod : ∏ i : Fin r, A (Fin.tail u i) (Fin.tail v i) =
          ∏ i : Fin r, A (u i.succ) (v i.succ) := rfl
      rw [Fin.prod_univ_succ]
      rcases lt_or_gt_of_ne hne with h | h
      · rw [hLHS (u 0) (v 0) h rfl hu hv, cubAI_gr_theta_theta_lt _ h hu hv, hprod]
        ring
      · rw [hLHS (v 0) (u 0) h Sym2.eq_swap hv hu, congrFun (cubAI_theta_theta _ _ _) S,
          cubAI_gr_theta_theta_lt _ h hv hu, hprod, hA.1 (v 0) (u 0)]
        ring
    · have h1 : ∑ M ∈ (cubAI_matchingsOn S).filter (fun M ↦ ∀ i, s(u i, v i) ∈ M),
          (-1) ^ cubAI_cr M * ∏ e ∈ M, A e.inf e.sup = 0 := by
        refine Finset.sum_eq_zero fun M hM ↦ ?_
        obtain ⟨hMS, hall⟩ := Finset.mem_filter.mp hM
        exact absurd (Finset.mk_mem_sym2_iff.mp (cubAI_gr_subset_sym2 hMS (hall 0))) hS
      rw [h1]
      unfold cubAI_theta
      by_cases hu : u 0 ∈ S
      · have hv : v 0 ∉ S.erase (u 0) := fun h ↦ hS ⟨hu, Finset.mem_of_mem_erase h⟩
        simp [hv]
      · simp [hu]

/-- **Constrained matching sums** (paper, l.2078-2088). For a skew-symmetric `A` with zero
diagonal and oriented edges `(u i, v i)` whose endpoint list `(u 0, v 0, …)` has no repetition,
the signed sum over the perfect matchings containing every `{u i, v i}` is
`(∏_i A_{u_i v_i}) 𝓘_V(θ_{u_0} θ_{v_0} ⋯ θ_{u_{r-1}} θ_{v_{r-1}} exp Ω_A)`. -/
theorem cubAI_constrained_eq (A : Matrix V V R) (hA : cubAI_IsAlt A) (r : ℕ) (u v : Fin r → V)
    (hI : Function.Injective (cubAI_pairList r u v)) :
    ∑ M ∈ (evenDetMatchings V).filter (fun M ↦ ∀ i, s(u i, v i) ∈ M),
        (-1) ^ cubAI_cr M * ∏ e ∈ M, A e.inf e.sup =
      (∏ i, A (u i) (v i)) *
        cubAI_thetaList (2 * r) (cubAI_pairList r u v) (cubAI_expOmega A) univ := by
  rw [← cubAI_matchingsOn_univ]
  exact cubAI_gr_constrained_on A hA r u v hI univ

/-- **One prescribed pair.** For any matrix `A` and `u < v`, the signed sum over the perfect
matchings `M ∋ {u, v}` of `∏_{e ∈ M, e ≠ {u, v}} A_e` is `𝓘_V(θ_u θ_v exp Ω_A)`. -/
theorem cubAI_constrained_one (A : Matrix V V R) {u v : V} (huv : u < v) :
    ∑ M ∈ (evenDetMatchings V).filter (fun M ↦ s(u, v) ∈ M),
        (-1) ^ cubAI_cr M * ∏ e ∈ M.erase s(u, v), A e.inf e.sup =
      cubAI_thetaList 2 ![u, v] (cubAI_expOmega A) univ := by
  rw [← cubAI_matchingsOn_univ,
    cubAI_sum_matchingsOn_edge univ huv (Finset.mem_univ u) (Finset.mem_univ v)]
  have h1 : ∀ M ∈ cubAI_matchingsOn ((univ.erase u).erase v),
      (-1) ^ cubAI_cr M * ∏ e ∈ (insert s(u, v) M).erase s(u, v), A e.inf e.sup =
        (-1) ^ cubAI_cr M * ∏ e ∈ M, A e.inf e.sup := by
    intro M hM
    have hnot : s(u, v) ∉ M := by
      intro h
      have h2 := Finset.mk_mem_sym2_iff.mp (cubAI_gr_subset_sym2 hM h)
      simp at h2
    rw [Finset.erase_insert hnot]
  rw [Finset.sum_congr rfl h1]
  show _ = cubAI_theta u (cubAI_theta v (cubAI_expOmega A)) univ
  rw [cubAI_gr_theta_theta_lt _ huv (Finset.mem_univ u) (Finset.mem_univ v)]
  rfl

/-- For a list `L : Fin k → Fin N` of the consecutive points `c, c + 1, …, c + k - 1`, the
coefficient of `θ_{S_c}`, `S_c = {j : c ≤ j}`, in `θ_{L 0} ⋯ θ_{L (k-1)} x` is `x(S_{c+k})`:
each generator is applied at a set whose least element is the generator itself. -/
theorem cubAI_gr_thetaList_consecutive {N : ℕ} (x : Finset (Fin N) → R) (k : ℕ) :
    ∀ (c : ℕ) (L : Fin k → Fin N), (∀ i, (L i : ℕ) = c + i) →
      cubAI_thetaList k L x (univ.filter fun j : Fin N ↦ c ≤ (j : ℕ)) =
        x (univ.filter fun j : Fin N ↦ c + k ≤ (j : ℕ)) := by
  induction k with
  | zero =>
    intro c L _
    rfl
  | succ k ih =>
    intro c L hL
    show cubAI_theta (L 0) (cubAI_thetaList k (Fin.tail L) x) _ = _
    have hL0 : (L 0 : ℕ) = c := by simpa using hL 0
    have hmem : L 0 ∈ univ.filter fun j : Fin N ↦ c ≤ (j : ℕ) := by simp [hL0]
    have hpos : cubAI_pos (univ.filter fun j : Fin N ↦ c ≤ (j : ℕ)) (L 0) = 0 := by
      unfold cubAI_pos
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [not_lt, Fin.le_iff_val_le_val, hL0]
      exact hj
    have herase : (univ.filter fun j : Fin N ↦ c ≤ (j : ℕ)).erase (L 0) =
        univ.filter fun j : Fin N ↦ c + 1 ≤ (j : ℕ) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
        Fin.ext_iff, hL0]
      omega
    have htail : ∀ i, (Fin.tail L i : ℕ) = c + 1 + i := by
      intro i
      simp only [Fin.tail, hL, Fin.val_succ]
      ring
    unfold cubAI_theta
    simp only [hmem, ↓reduceIte]
    rw [hpos, pow_zero, one_mul, herase, ih (c + 1) (Fin.tail L) htail,
      show c + 1 + k = c + (k + 1) by omega]

/-- For the increasing list of the first `2m` points of `Fin (2m + 2)`,
`𝓘(θ_0 θ_1 ⋯ θ_{2m-1} exp Ω_A) = A_{2m, 2m+1}`. -/
theorem cubAI_thetaList_castAdd {m : ℕ} (A : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) R) :
    cubAI_thetaList (2 * m) (fun i : Fin (2 * m) ↦ Fin.castAdd 2 i) (cubAI_expOmega A) univ =
      A (Fin.natAdd (2 * m) 0) (Fin.natAdd (2 * m) 1) := by
  have h := cubAI_gr_thetaList_consecutive (cubAI_expOmega A) (2 * m) 0
    (fun i : Fin (2 * m) ↦ Fin.castAdd 2 i) (fun i ↦ by simp)
  have h0 : (univ.filter fun j : Fin (2 * m + 2) ↦ 0 ≤ (j : ℕ)) = univ := by simp
  have h1 : (univ.filter fun j : Fin (2 * m + 2) ↦ 0 + 2 * m ≤ (j : ℕ)) =
      {Fin.natAdd (2 * m) 0, Fin.natAdd (2 * m) 1} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, Fin.val_natAdd, Fin.val_zero, Fin.val_one]
    have := j.isLt
    omega
  rw [h0, h1] at h
  rw [h]
  exact cubAI_pfOn_pair A (by simp [Fin.lt_def])

end Ising3D
