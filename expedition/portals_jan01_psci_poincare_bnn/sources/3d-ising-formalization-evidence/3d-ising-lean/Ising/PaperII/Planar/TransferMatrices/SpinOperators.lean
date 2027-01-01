import Ising.PaperII.Planar.TransferMatrices.Strip

/-!
# Spin operators, the row weight and its square root (stage AT, operator API)

Basic algebra of the operators of `CubATDefs.lean` (tex 3979-4001):

* `X_i |T⟩ = |T ∆ {i}⟩` (`cubAT_d_X_mulVec`), `X_i² = I`, the `X_i` commute and are symmetric;
  `Z_i` is diagonal, `Z_i² = I`; `2 N_W = Σ (I - Z_i)` (the paper's formula for `N_W`);
  the parity operator `Π = ∏ Z_i` anticommutes with every `X_i`;
* `J_e = X_e X_{e+1}`: `J_e² = I`, the `J_e` commute with each other and with every `X_i`, and
  with `Π`; hence all factors of `H_W` and of `H_W^{1/2}` commute (tex 3996-3997);
* `(p I + q J)² = (p² + q²) I + 2pq J`, so `∏ (p_e I + q_e J_e)` squares to `∏ (I + b_e J_e)`
  when `p_e² + q_e² = 1`, `2 p_e q_e = b_e`;
* general facts on products of lists of pairwise commuting matrices.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset Matrix

/-! ### Symmetric differences with a singleton -/

/-- `S = T ∆ {i}` iff `T = S ∆ {i}`. -/
theorem cubAT_d_eq_symmDiff_comm {W : ℕ} {S T : Finset (Fin W)} {i : Fin W} :
    S = symmDiff T {i} ↔ T = symmDiff S {i} := by
  constructor <;> rintro rfl <;> rw [symmDiff_symmDiff_cancel_right]

/-- `S ∆ {i} = T ∆ {j}` iff `S ∆ {j} = T ∆ {i}`. -/
theorem cubAT_d_symmDiff_swap {W : ℕ} {S T : Finset (Fin W)} {i j : Fin W} :
    symmDiff S {i} = symmDiff T {j} ↔ symmDiff S {j} = symmDiff T {i} := by
  have key : ∀ A B : Finset (Fin W), symmDiff A {i} = symmDiff B {j} →
      symmDiff A {j} = symmDiff B {i} := by
    intro A B h
    calc symmDiff A {j} = symmDiff (symmDiff (symmDiff A {i}) {i}) {j} := by
          rw [symmDiff_symmDiff_cancel_right]
      _ = symmDiff (symmDiff (symmDiff B {j}) {i}) {j} := by rw [h]
      _ = symmDiff B {i} := by
          rw [symmDiff_right_comm B {j} {i}, symmDiff_symmDiff_cancel_right]
  exact ⟨key S T, fun h ↦ (key T S h.symm).symm⟩

/-- Adding or removing one element flips the parity of the cardinality:
`(-1)^{|T ∆ {i}|} = -(-1)^{|T|}`. -/
theorem cubAT_d_neg_one_pow_card_symmDiff {R : Type*} [Ring R] {W : ℕ} (T : Finset (Fin W))
    (i : Fin W) : (-1 : R) ^ (symmDiff T {i}).card = -(-1) ^ T.card := by
  by_cases hi : i ∈ T
  · have hT : symmDiff T {i} = T.erase i := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
      constructor
      · rintro (⟨hx, hxi⟩ | ⟨rfl, hx⟩)
        · exact ⟨hxi, hx⟩
        · exact absurd hi hx
      · rintro ⟨hxi, hx⟩
        exact Or.inl ⟨hx, hxi⟩
    have hc := Finset.card_pos.2 ⟨i, hi⟩
    rw [hT, Finset.card_erase_of_mem hi]
    obtain ⟨n, hn⟩ : ∃ n, T.card = n + 1 := ⟨T.card - 1, by omega⟩
    rw [hn, Nat.add_sub_cancel, pow_succ]
    simp
  · have hT : symmDiff T {i} = insert i T := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      constructor
      · rintro (⟨hx, _⟩ | ⟨rfl, _⟩)
        · exact Or.inr hx
        · exact Or.inl rfl
      · rintro (rfl | hx)
        · exact Or.inr ⟨rfl, hi⟩
        · exact Or.inl ⟨hx, fun h ↦ hi (h ▸ hx)⟩
    rw [hT, Finset.card_insert_of_notMem hi, pow_succ]
    simp

/-- `|T ∆ {i}|` is odd iff `|T|` is even. -/
theorem cubAT_d_odd_card_symmDiff_iff {W : ℕ} (T : Finset (Fin W)) (i : Fin W) :
    Odd (symmDiff T {i}).card ↔ Even T.card := by
  have h := cubAT_d_neg_one_pow_card_symmDiff (R := ℤ) T i
  rcases Nat.even_or_odd T.card with hT | hT
  · rw [hT.neg_one_pow] at h
    simp only [hT, iff_true]
    rcases Nat.even_or_odd (symmDiff T {i}).card with h' | h'
    · rw [h'.neg_one_pow] at h
      norm_num at h
    · exact h'
  · rw [hT.neg_one_pow, neg_neg] at h
    simp only [Nat.not_even_iff_odd.2 hT, iff_false, Nat.not_odd_iff_even]
    rcases Nat.even_or_odd (symmDiff T {i}).card with h' | h'
    · exact h'
    · rw [h'.neg_one_pow] at h
      norm_num at h

/-! ### The operators `X_i`, `Z_i`, `N_W`, `Π` -/

section Ring

variable {R : Type*} [Ring R] {W : ℕ}

/-- The entries of `X_i`. -/
theorem cubAT_d_X_apply (i : Fin W) (S T : Finset (Fin W)) :
    cubAT_X R W i S T = if S = symmDiff T {i} then 1 else 0 := rfl

/-- `X_i` acts on vectors by `(X_i v)_S = v_{S ∆ {i}}`. -/
theorem cubAT_d_X_mulVec (i : Fin W) (v : Finset (Fin W) → R) (S : Finset (Fin W)) :
    (cubAT_X R W i *ᵥ v) S = v (symmDiff S {i}) := by
  simp only [Matrix.mulVec, dotProduct, cubAT_d_X_apply, ite_mul, one_mul, zero_mul,
    cubAT_d_eq_symmDiff_comm (S := S), Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Left multiplication by `X_i` permutes the rows: `(X_i M)_{S,T} = M_{S ∆ {i}, T}`. -/
theorem cubAT_d_X_mul_apply (i : Fin W) (M : Matrix (Finset (Fin W)) (Finset (Fin W)) R)
    (S T : Finset (Fin W)) : (cubAT_X R W i * M) S T = M (symmDiff S {i}) T := by
  simp only [Matrix.mul_apply, cubAT_d_X_apply, ite_mul, one_mul, zero_mul,
    cubAT_d_eq_symmDiff_comm (S := S), Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Right multiplication by `X_i` permutes the columns: `(M X_i)_{S,T} = M_{S, T ∆ {i}}`. -/
theorem cubAT_d_mul_X_apply (i : Fin W) (M : Matrix (Finset (Fin W)) (Finset (Fin W)) R)
    (S T : Finset (Fin W)) : (M * cubAT_X R W i) S T = M S (symmDiff T {i}) := by
  simp only [Matrix.mul_apply, cubAT_d_X_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- `X_i² = I`. -/
theorem cubAT_d_X_mul_self (i : Fin W) : cubAT_X R W i * cubAT_X R W i = 1 := by
  ext S T
  simp only [cubAT_d_X_mul_apply, cubAT_d_X_apply, Matrix.one_apply, symmDiff_left_inj]

/-- The operators `X_i` and `X_j` commute. -/
theorem cubAT_d_X_commute (i j : Fin W) : Commute (cubAT_X R W i) (cubAT_X R W j) := by
  ext S T
  simp only [cubAT_d_X_mul_apply, cubAT_d_X_apply]
  simp only [cubAT_d_eq_symmDiff_comm (S := symmDiff S _), eq_comm (a := T)]
  rw [symmDiff_right_comm S {i} {j}]

/-- `X_i` is symmetric. -/
theorem cubAT_d_X_transpose (i : Fin W) : (cubAT_X R W i)ᵀ = cubAT_X R W i := by
  ext S T
  simp only [Matrix.transpose_apply, cubAT_d_X_apply, cubAT_d_eq_symmDiff_comm (S := T)]

/-- `Z_i² = I`. -/
theorem cubAT_d_Z_mul_self (i : Fin W) : cubAT_Z R W i * cubAT_Z R W i = 1 := by
  rw [cubAT_Z, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext S
  split_ifs <;> simp

/-- `Z_i` is symmetric. -/
theorem cubAT_d_Z_transpose (i : Fin W) : (cubAT_Z R W i)ᵀ = cubAT_Z R W i :=
  Matrix.diagonal_transpose _

/-- The parity operator anticommutes with `X_i`: `Π X_i = -X_i Π`. -/
theorem cubAT_d_Pi_mul_X (i : Fin W) :
    cubAT_Pi R W * cubAT_X R W i = -(cubAT_X R W i * cubAT_Pi R W) := by
  ext S T
  simp only [cubAT_d_mul_X_apply, Matrix.neg_apply, cubAT_d_X_mul_apply, cubAT_Pi,
    Matrix.diagonal_apply]
  by_cases h : symmDiff S {i} = T
  · subst h
    simp [symmDiff_symmDiff_cancel_right, cubAT_d_neg_one_pow_card_symmDiff]
  · have h' : S ≠ symmDiff T {i} := fun h'' ↦ h (cubAT_d_eq_symmDiff_comm.1 h'').symm
    simp [h, h']

end Ring

section CommRing

variable {R : Type*} [CommRing R] {W : ℕ}

/-- The parity operator is the product of the `Z_i`: `Π = ∏_i Z_i` (tex 4022). -/
theorem cubAT_d_Pi_eq_prod_Z :
    cubAT_Pi R W = ((List.finRange W).map (cubAT_Z R W)).prod := by
  have hmap : ∀ l : List (Fin W), (l.map (cubAT_Z R W)).prod =
      Matrix.diagonal fun S ↦ (l.map fun i ↦ if i ∈ S then (-1 : R) else 1).prod := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons, ih, cubAT_Z, Matrix.diagonal_mul_diagonal]
      simp
  rw [hmap, cubAT_Pi]
  congr 1
  ext S
  rw [← Fin.prod_univ_def, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- `2 N_W = Σ_i (I - Z_i)`: the paper's formula `N_W = Σ_i (I - Z_i)/2` (tex 3991-3993) without
division. -/
theorem cubAT_d_two_smul_N : (2 : R) • cubAT_N R W = ∑ i : Fin W, (1 - cubAT_Z R W i) := by
  ext S T
  simp only [Matrix.smul_apply, cubAT_N, cubAT_Z, Matrix.diagonal_apply, Matrix.sum_apply,
    Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : S = T
  · subst h
    simp only [↓reduceIte]
    have hi : ∀ i : Fin W, (1 - if i ∈ S then (-1 : R) else 1) = if i ∈ S then 2 else 0 := by
      intro i
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun i _ ↦ hi i, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  · simp [h]

/-- The paper's formula `N_W = Σ_i (I - Z_i)/2` (tex 3991-3993) over a `ℚ`-algebra. -/
theorem cubAT_d_N_eq_sum [Algebra ℚ R] :
    cubAT_N R W = ∑ i : Fin W, (2⁻¹ : ℚ) • (1 - cubAT_Z R W i) := by
  rw [← Finset.smul_sum, ← cubAT_d_two_smul_N, two_smul, ← two_smul ℚ, smul_smul]
  norm_num

/-- `Π² = I`. -/
theorem cubAT_d_Pi_mul_self : cubAT_Pi R W * cubAT_Pi R W = 1 := by
  rw [cubAT_Pi, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext S
  rw [← pow_add, ← two_mul, pow_mul]
  simp

/-- `Π` is symmetric. -/
theorem cubAT_d_Pi_transpose : (cubAT_Pi R W)ᵀ = cubAT_Pi R W :=
  Matrix.diagonal_transpose _

/-- `Π` acts on vectors by `(Π v)_S = (-1)^{|S|} v_S`. -/
theorem cubAT_d_Pi_mulVec (v : Finset (Fin W) → R) (S : Finset (Fin W)) :
    (cubAT_Pi R W *ᵥ v) S = (-1) ^ S.card * v S := by
  rw [cubAT_Pi, Matrix.mulVec_diagonal]

/-! ### The bond operators `J_e = X_e X_{e+1}` -/

/-- `J_e² = I` (tex 4202, `(X_i X_{i+1})² = I`). -/
theorem cubAT_d_J_mul_self (e : Fin (W - 1)) : cubAT_J R W e * cubAT_J R W e = 1 := by
  rw [cubAT_J, mul_assoc, ← mul_assoc (cubAT_X R W _) (cubAT_X R W _) (cubAT_X R W _),
    (cubAT_d_X_commute _ _).eq, mul_assoc, cubAT_d_X_mul_self, mul_one, cubAT_d_X_mul_self]

/-- `X_i` commutes with every bond operator `J_e`. -/
theorem cubAT_d_X_commute_J (i : Fin W) (e : Fin (W - 1)) :
    Commute (cubAT_X R W i) (cubAT_J R W e) :=
  (cubAT_d_X_commute _ _).mul_right (cubAT_d_X_commute _ _)

/-- The bond operators commute with each other. -/
theorem cubAT_d_J_commute (e e' : Fin (W - 1)) : Commute (cubAT_J R W e) (cubAT_J R W e') :=
  (cubAT_d_X_commute_J _ _).mul_left (cubAT_d_X_commute_J _ _)

/-- `J_e` is symmetric. -/
theorem cubAT_d_J_transpose (e : Fin (W - 1)) : (cubAT_J R W e)ᵀ = cubAT_J R W e := by
  rw [cubAT_J, Matrix.transpose_mul, cubAT_d_X_transpose, cubAT_d_X_transpose,
    (cubAT_d_X_commute _ _).eq]

/-- The parity operator commutes with every bond operator. -/
theorem cubAT_d_Pi_commute_J (e : Fin (W - 1)) : Commute (cubAT_Pi R W) (cubAT_J R W e) := by
  rw [Commute, SemiconjBy, cubAT_J, ← mul_assoc, cubAT_d_Pi_mul_X, neg_mul, mul_assoc,
    cubAT_d_Pi_mul_X, mul_neg, neg_neg, mul_assoc]

/-! ### Products of commuting factors -/

/-- For families `f`, `g` whose values commute, `(∏ f)(∏ g) = ∏ (f g)` over a list. -/
theorem cubAT_d_prod_map_mul_prod_map {ι M : Type*} [Monoid M] (l : List ι) (f g : ι → M)
    (h : ∀ a b, Commute (f a) (g b)) :
    (l.map f).prod * (l.map g).prod = (l.map fun a ↦ f a * g a).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    have hc : Commute (l.map f).prod (g a) :=
      Commute.list_prod_left _ _ fun x hx ↦ by
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
        exact h b a
    rw [← ih, mul_assoc, ← mul_assoc (l.map f).prod, hc.eq, mul_assoc, mul_assoc]

/-- The product of a list of pairwise commuting values does not depend on the order: the
reversed list has the same product. -/
theorem cubAT_d_prod_reverse {ι M : Type*} [Monoid M] (l : List ι) (f : ι → M)
    (h : ∀ a b, Commute (f a) (f b)) : ((l.map f).reverse).prod = (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.reverse_cons, List.prod_append, ih]
    simp only [List.prod_cons, List.prod_nil, mul_one]
    exact (Commute.list_prod_left _ _ fun x hx ↦ by
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
      exact h b a).eq

/-- A value commuting with every value of `f` commutes with the product over a list. -/
theorem cubAT_d_commute_prod_map {ι M : Type*} [Monoid M] (l : List ι) (f : ι → M) (x : M)
    (h : ∀ a, Commute x (f a)) : Commute x (l.map f).prod :=
  Commute.list_prod_right _ _ fun y hy ↦ by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
    exact h b

/-! ### The factors `p I + q J_e` and the row weights -/

/-- A matrix commuting with `J_e` commutes with `p I + q J_e`. -/
theorem cubAT_d_commute_factor {e : Fin (W - 1)} {A : Matrix (Finset (Fin W)) (Finset (Fin W)) R}
    (hA : Commute A (cubAT_J R W e)) (p q : R) :
    Commute A (p • (1 : Matrix (Finset (Fin W)) (Finset (Fin W)) R) + q • cubAT_J R W e) :=
  ((Commute.one_right A).smul_right p).add_right (hA.smul_right q)

/-- All factors `p I + q J_e` of `H_W` and `H_W^{1/2}` commute (tex 3996-3997). -/
theorem cubAT_d_commute_factors (e e' : Fin (W - 1)) (p q p' q' : R) :
    Commute (p • (1 : Matrix (Finset (Fin W)) (Finset (Fin W)) R) + q • cubAT_J R W e)
      (p' • (1 : Matrix (Finset (Fin W)) (Finset (Fin W)) R) + q' • cubAT_J R W e') :=
  cubAT_d_commute_factor (((Commute.one_left _).smul_left p).add_left
    ((cubAT_d_J_commute e e').smul_left q)) p' q'

/-- `(p I + q J_e)² = (p² + q²) I + 2pq J_e`, since `J_e² = I`. -/
theorem cubAT_d_factor_mul_self (e : Fin (W - 1)) (p q : R) :
    (p • (1 : Matrix (Finset (Fin W)) (Finset (Fin W)) R) + q • cubAT_J R W e) *
        (p • 1 + q • cubAT_J R W e) =
      (p * p + q * q) • (1 : Matrix (Finset (Fin W)) (Finset (Fin W)) R) +
        (2 * p * q) • cubAT_J R W e := by
  simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, cubAT_d_J_mul_self]
  module

/-- `(p I + q J_e)(p I - q J_e) = (p² - q²) I`: the factor `p I + q J_e` is invertible when
`p² - q²` is a unit, with inverse `(p² - q²)⁻¹ (p I - q J_e)`. -/
theorem cubAT_d_factor_mul_conj (e : Fin (W - 1)) (p q : R) :
    (p • (1 : Matrix (Finset (Fin W)) (Finset (Fin W)) R) + q • cubAT_J R W e) *
        (p • 1 - q • cubAT_J R W e) =
      (p * p - q * q) • (1 : Matrix (Finset (Fin W)) (Finset (Fin W)) R) := by
  simp only [add_mul, mul_sub, smul_mul_smul_comm, one_mul, mul_one, cubAT_d_J_mul_self]
  rw [mul_comm q p]
  module

/-- A matrix commuting with every `J_e` commutes with `∏_e (p_e I + q_e J_e)`. -/
theorem cubAT_d_commute_HhalfGen {A : Matrix (Finset (Fin W)) (Finset (Fin W)) R}
    (hA : ∀ e, Commute A (cubAT_J R W e)) (p q : Fin (W - 1) → R) :
    Commute A (cubAT_HhalfGen W p q) :=
  cubAT_d_commute_prod_map _ _ _ fun e ↦ cubAT_d_commute_factor (hA e) _ _

/-- A matrix commuting with every `J_e` commutes with `∏_e (I + b_e J_e)`. -/
theorem cubAT_d_commute_Hgen {A : Matrix (Finset (Fin W)) (Finset (Fin W)) R}
    (hA : ∀ e, Commute A (cubAT_J R W e)) (b : Fin (W - 1) → R) :
    Commute A (cubAT_Hgen W b) := by
  refine cubAT_d_commute_prod_map _ _ _ fun e ↦ ?_
  simpa using cubAT_d_commute_factor (hA e) 1 (b e)

/-- `X_i` commutes with `H^{1/2}` (tex 4065). -/
theorem cubAT_d_X_commute_HhalfGen (i : Fin W) (p q : Fin (W - 1) → R) :
    Commute (cubAT_X R W i) (cubAT_HhalfGen W p q) :=
  cubAT_d_commute_HhalfGen (fun e ↦ cubAT_d_X_commute_J i e) p q

/-- `X_i` commutes with `H(b)`. -/
theorem cubAT_d_X_commute_Hgen (i : Fin W) (b : Fin (W - 1) → R) :
    Commute (cubAT_X R W i) (cubAT_Hgen W b) :=
  cubAT_d_commute_Hgen (fun e ↦ cubAT_d_X_commute_J i e) b

/-- The parity operator commutes with `H^{1/2}`. -/
theorem cubAT_d_Pi_commute_HhalfGen (p q : Fin (W - 1) → R) :
    Commute (cubAT_Pi R W) (cubAT_HhalfGen W p q) :=
  cubAT_d_commute_HhalfGen (fun e ↦ cubAT_d_Pi_commute_J e) p q

/-- With `p_e² + q_e² = 1`, the product `∏_e (p_e I + q_e J_e)` is a square root of
`∏_e (I + 2 p_e q_e J_e)`. -/
theorem cubAT_d_HhalfGen_mul_self (p q : Fin (W - 1) → R) (hpq : ∀ e, p e * p e + q e * q e = 1) :
    cubAT_HhalfGen W p q * cubAT_HhalfGen W p q =
      cubAT_Hgen W fun e ↦ 2 * p e * q e := by
  rw [cubAT_HhalfGen, cubAT_d_prod_map_mul_prod_map _ _ _
    fun e e' ↦ cubAT_d_commute_factors e e' _ _ _ _, cubAT_Hgen]
  congr 1
  refine List.map_congr_left fun e _ ↦ ?_
  rw [cubAT_d_factor_mul_self, hpq, one_smul]

/-- `H^{1/2}` is symmetric. -/
theorem cubAT_d_HhalfGen_transpose (p q : Fin (W - 1) → R) :
    (cubAT_HhalfGen W p q)ᵀ = cubAT_HhalfGen W p q := by
  rw [cubAT_HhalfGen, Matrix.transpose_list_prod, List.map_map]
  have hf : ((fun M : Matrix (Finset (Fin W)) (Finset (Fin W)) R ↦ Mᵀ) ∘
      fun e ↦ p e • (1 : Matrix (Finset (Fin W)) (Finset (Fin W)) R) + q e • cubAT_J R W e) =
      fun e ↦ p e • (1 : Matrix (Finset (Fin W)) (Finset (Fin W)) R) + q e • cubAT_J R W e := by
    funext e
    simp [Matrix.transpose_add, Matrix.transpose_smul, cubAT_d_J_transpose]
  rw [hf, cubAT_d_prod_reverse _ _ fun e e' ↦ cubAT_d_commute_factors e e' _ _ _ _]

/-- `H(b)` is symmetric. -/
theorem cubAT_d_Hgen_transpose (b : Fin (W - 1) → R) :
    (cubAT_Hgen W b)ᵀ = cubAT_Hgen W b := by
  have h : cubAT_Hgen W b = cubAT_HhalfGen W (fun _ ↦ 1) b := by
    simp [cubAT_Hgen, cubAT_HhalfGen]
  rw [h, cubAT_d_HhalfGen_transpose]

/-- The transfer matrix `H^{1/2} c^{N_W} H^{1/2}` is symmetric (tex 4069). -/
theorem cubAT_d_TGen_transpose (p q : Fin (W - 1) → R) (c : R) :
    (cubAT_TGen W p q c)ᵀ = cubAT_TGen W p q c := by
  rw [cubAT_TGen, Matrix.transpose_mul, Matrix.transpose_mul, cubAT_d_HhalfGen_transpose,
    cubAT_cPowN, Matrix.diagonal_transpose, mul_assoc]

/-- The parity operator commutes with the transfer matrix (tex 4022). -/
theorem cubAT_d_Pi_commute_TGen (p q : Fin (W - 1) → R) (c : R) :
    Commute (cubAT_Pi R W) (cubAT_TGen W p q c) := by
  refine ((cubAT_d_Pi_commute_HhalfGen p q).mul_right ?_).mul_right
    (cubAT_d_Pi_commute_HhalfGen p q)
  rw [cubAT_Pi, cubAT_cPowN]
  exact Matrix.commute_diagonal _ _

/-! ### Change of coefficient ring -/

section Map

variable {S : Type*} [CommRing S] (f : R →+* S)

/-- `X_i` is defined over `ℤ`: its image under a ring homomorphism is `X_i`. -/
theorem cubAT_d_map_X (i : Fin W) : (cubAT_X R W i).map f = cubAT_X S W i := by
  ext A B
  simp only [Matrix.map_apply, cubAT_d_X_apply]
  split_ifs <;> simp

/-- The image of `J_e` under a ring homomorphism is `J_e`. -/
theorem cubAT_d_map_J (e : Fin (W - 1)) : (cubAT_J R W e).map f = cubAT_J S W e := by
  rw [cubAT_J, Matrix.map_mul, cubAT_d_map_X, cubAT_d_map_X, cubAT_J]

/-- The image of `p I + q J_e` under a ring homomorphism is `f(p) I + f(q) J_e`. -/
theorem cubAT_d_map_factor (e : Fin (W - 1)) (p q : R) :
    (p • (1 : Matrix (Finset (Fin W)) (Finset (Fin W)) R) + q • cubAT_J R W e).map f =
      f p • (1 : Matrix (Finset (Fin W)) (Finset (Fin W)) S) + f q • cubAT_J S W e := by
  rw [← cubAT_d_map_J f e]
  ext A B
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, map_add, map_mul]
  split_ifs <;> simp

/-- The image of `∏_e (p_e I + q_e J_e)` under a ring homomorphism. -/
theorem cubAT_d_map_HhalfGen (p q : Fin (W - 1) → R) :
    (cubAT_HhalfGen W p q).map f = cubAT_HhalfGen W (fun e ↦ f (p e)) fun e ↦ f (q e) := by
  rw [← RingHom.mapMatrix_apply, cubAT_HhalfGen, map_list_prod, List.map_map, cubAT_HhalfGen]
  congr 1
  refine List.map_congr_left fun e _ ↦ ?_
  exact cubAT_d_map_factor f e (p e) (q e)

/-- The image of `c^{N_W}` under a ring homomorphism is `f(c)^{N_W}`. -/
theorem cubAT_d_map_cPowN (c : R) : (cubAT_cPowN W c).map f = cubAT_cPowN W (f c) := by
  rw [cubAT_cPowN, Matrix.diagonal_map (map_zero f), cubAT_cPowN]
  simp

/-- The image of the transfer matrix `H^{1/2} c^{N_W} H^{1/2}` under a ring homomorphism. -/
theorem cubAT_d_map_TGen (p q : Fin (W - 1) → R) (c : R) :
    (cubAT_TGen W p q c).map f =
      cubAT_TGen W (fun e ↦ f (p e)) (fun e ↦ f (q e)) (f c) := by
  rw [cubAT_TGen, Matrix.map_mul, Matrix.map_mul, cubAT_d_map_HhalfGen, cubAT_d_map_cPowN,
    cubAT_TGen]

end Map

end CommRing

end

end Ising3D
