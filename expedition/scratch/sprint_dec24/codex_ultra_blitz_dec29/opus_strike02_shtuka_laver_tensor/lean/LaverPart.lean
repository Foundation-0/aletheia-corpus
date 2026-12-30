
/-! ## The free linearization of the width-3 Laver table -/
section Laver3
variable {K : Type} [Field K]

/-- Finite sums, unfolded from the left. -/
def fsum : (n : Nat) → (Fin n → K) → K
  | 0, _ => 0
  | n+1, f => f 0 + fsum n (fun i => f i.succ)

/-- Label `k` is the element `k+1` of the ordinary Laver table `A₃` on `{1,…,8}`. -/
def lvN : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, 1 => 3
  | 0, 2 => 5
  | 0, 3 => 7
  | 0, 4 => 1
  | 0, 5 => 3
  | 0, 6 => 5
  | 0, 7 => 7
  | 1, 0 => 2
  | 1, 1 => 3
  | 1, 2 => 6
  | 1, 3 => 7
  | 1, 4 => 2
  | 1, 5 => 3
  | 1, 6 => 6
  | 1, 7 => 7
  | 2, 0 => 3
  | 2, 1 => 7
  | 2, 2 => 3
  | 2, 3 => 7
  | 2, 4 => 3
  | 2, 5 => 7
  | 2, 6 => 3
  | 2, 7 => 7
  | 3, 0 => 4
  | 3, 1 => 5
  | 3, 2 => 6
  | 3, 3 => 7
  | 3, 4 => 4
  | 3, 5 => 5
  | 3, 6 => 6
  | 3, 7 => 7
  | 4, 0 => 5
  | 4, 1 => 7
  | 4, 2 => 5
  | 4, 3 => 7
  | 4, 4 => 5
  | 4, 5 => 7
  | 4, 6 => 5
  | 4, 7 => 7
  | 5, 0 => 6
  | 5, 1 => 7
  | 5, 2 => 6
  | 5, 3 => 7
  | 5, 4 => 6
  | 5, 5 => 7
  | 5, 6 => 6
  | 5, 7 => 7
  | 6, 0 => 7
  | 6, 1 => 7
  | 6, 2 => 7
  | 6, 3 => 7
  | 6, 4 => 7
  | 6, 5 => 7
  | 6, 6 => 7
  | 6, 7 => 7
  | 7, 0 => 0
  | 7, 1 => 1
  | 7, 2 => 2
  | 7, 3 => 3
  | 7, 4 => 4
  | 7, 5 => 5
  | 7, 6 => 6
  | 7, 7 => 7
  | _, _ => 0

def lv (p q : Fin 8) : Fin 8 := ⟨lvN p.val q.val % 8, Nat.mod_lt _ (by decide)⟩

/-- `a ⋆ 1 = a + 1` (with `8 ⋆ 1 = 1`) and `a ⋆ (b+1) = (a ⋆ b) ⋆ (a+1)`: Laver's recursion,
    which determines the table uniquely. -/
theorem lv_recursion : (∀ p : Fin 8, lv p 0 = p + 1) ∧
    ∀ p q : Fin 8, q ≠ 7 → lv p (q + 1) = lv (lv p q) (p + 1) := by decide

theorem lv_left_distributive : ∀ a b c : Fin 8, lv a (lv b c) = lv (lv a b) (lv a c) := by decide

theorem lv_identity_row : ∀ q : Fin 8, lv 7 q = q := by decide

/-- Every row other than the identity row has period dividing 4. -/
theorem lv_period : ∀ p q : Fin 8, p ≠ 7 → lv p (q + 4) = lv p q := by decide

/-- Outputs `2, 3, 5` occur only at `(1,1), (2,1), (4,1)`. -/
theorem lv_column_one_only : ∀ p q : Fin 8, p ≠ 7 →
    (lv p q = 1 → p = 0 ∧ (q = 0 ∨ q = 4)) ∧ (lv p q = 2 → p = 1 ∧ (q = 0 ∨ q = 4)) ∧
    (lv p q = 4 → p = 3 ∧ (q = 0 ∨ q = 4)) := by decide

/-- The trilinear form of `μ(b_p, b_q) = b_{p ⋆ q}`. -/
def LT (x y w : Vec K 8) : K := fsum 8 fun p => fsum 8 fun q => x p * y q * w (lv p q)

theorem LT_expand (x y w : Vec K 8) : LT x y w =
  ((x 0 * y 0 * w 1 + (x 0 * y 1 * w 3 + (x 0 * y 2 * w 5 + (x 0 * y 3 * w 7 + (x 0 * y 4 * w 1 + (x 0 * y 5 * w 3 + (x 0 * y 6 * w 5 + (x 0 * y 7 * w 7 + 0)))))))) + ((x 1 * y 0 * w 2 + (x 1 * y 1 * w 3 + (x 1 * y 2 * w 6 + (x 1 * y 3 * w 7 + (x 1 * y 4 * w 2 + (x 1 * y 5 * w 3 + (x 1 * y 6 * w 6 + (x 1 * y 7 * w 7 + 0)))))))) + ((x 2 * y 0 * w 3 + (x 2 * y 1 * w 7 + (x 2 * y 2 * w 3 + (x 2 * y 3 * w 7 + (x 2 * y 4 * w 3 + (x 2 * y 5 * w 7 + (x 2 * y 6 * w 3 + (x 2 * y 7 * w 7 + 0)))))))) + ((x 3 * y 0 * w 4 + (x 3 * y 1 * w 5 + (x 3 * y 2 * w 6 + (x 3 * y 3 * w 7 + (x 3 * y 4 * w 4 + (x 3 * y 5 * w 5 + (x 3 * y 6 * w 6 + (x 3 * y 7 * w 7 + 0)))))))) + ((x 4 * y 0 * w 5 + (x 4 * y 1 * w 7 + (x 4 * y 2 * w 5 + (x 4 * y 3 * w 7 + (x 4 * y 4 * w 5 + (x 4 * y 5 * w 7 + (x 4 * y 6 * w 5 + (x 4 * y 7 * w 7 + 0)))))))) + ((x 5 * y 0 * w 6 + (x 5 * y 1 * w 7 + (x 5 * y 2 * w 6 + (x 5 * y 3 * w 7 + (x 5 * y 4 * w 6 + (x 5 * y 5 * w 7 + (x 5 * y 6 * w 6 + (x 5 * y 7 * w 7 + 0)))))))) + ((x 6 * y 0 * w 7 + (x 6 * y 1 * w 7 + (x 6 * y 2 * w 7 + (x 6 * y 3 * w 7 + (x 6 * y 4 * w 7 + (x 6 * y 5 * w 7 + (x 6 * y 6 * w 7 + (x 6 * y 7 * w 7 + 0)))))))) + ((x 7 * y 0 * w 0 + (x 7 * y 1 * w 1 + (x 7 * y 2 * w 2 + (x 7 * y 3 * w 3 + (x 7 * y 4 * w 4 + (x 7 * y 5 * w 5 + (x 7 * y 6 * w 6 + (x 7 * y 7 * w 7 + 0)))))))) + 0)))))))) := rfl

/-- **Upper bound.** Thirteen products with coefficients `0, ±1`. -/
theorem laver3_upper : CP 13 (LT (K := K)) := by
  refine ((CP.term (fun x : Vec K 8 => (x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7)) (fun y : Vec K 8 => (y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6 + y 7)) (fun w : Vec K 8 => w 7)
      (by intro u v t; grind) (by intro u v t; grind) (by intro u v t; grind)
      (CP.term (fun x : Vec K 8 => x 7) (fun y : Vec K 8 => y 3) (fun w : Vec K 8 => (w 3 - w 7))
      (by intro u v t; grind) (by intro u v t; grind) (by intro u v t; grind)
      (CP.term (fun x : Vec K 8 => x 7) (fun y : Vec K 8 => y 2) (fun w : Vec K 8 => (w 2 - w 6))
      (by intro u v t; grind) (by intro u v t; grind) (by intro u v t; grind)
      (CP.term (fun x : Vec K 8 => x 7) (fun y : Vec K 8 => y 1) (fun w : Vec K 8 => (w 1 - w 5))
      (by intro u v t; grind) (by intro u v t; grind) (by intro u v t; grind)
      (CP.term (fun x : Vec K 8 => x 7) (fun y : Vec K 8 => y 0) (fun w : Vec K 8 => (w 0 - w 4))
      (by intro u v t; grind) (by intro u v t; grind) (by intro u v t; grind)
      (CP.term (fun x : Vec K 8 => (x 0 + x 1)) (fun y : Vec K 8 => (y 1 + y 5)) (fun w : Vec K 8 => (w 3 - w 7))
      (by intro u v t; grind) (by intro u v t; grind) (by intro u v t; grind)
      (CP.term (fun x : Vec K 8 => (x 3 + x 7)) (fun y : Vec K 8 => (y 1 + y 5)) (fun w : Vec K 8 => (w 5 - w 7))
      (by intro u v t; grind) (by intro u v t; grind) (by intro u v t; grind)
      (CP.term (fun x : Vec K 8 => (x 0 + x 4)) (fun y : Vec K 8 => (y 0 + y 2 + y 4 + y 6)) (fun w : Vec K 8 => (w 5 - w 7))
      (by intro u v t; grind) (by intro u v t; grind) (by intro u v t; grind)
      (CP.term (fun x : Vec K 8 => (x 1 + x 3 + x 5 + x 7)) (fun y : Vec K 8 => (y 0 + y 2 + y 4 + y 6)) (fun w : Vec K 8 => (w 6 - w 7))
      (by intro u v t; grind) (by intro u v t; grind) (by intro u v t; grind)
      (CP.term (fun x : Vec K 8 => x 2) (fun y : Vec K 8 => (y 0 + y 2 + y 4 + y 6)) (fun w : Vec K 8 => (w 3 - w 7))
      (by intro u v t; grind) (by intro u v t; grind) (by intro u v t; grind)
      (CP.term (fun x : Vec K 8 => x 0) (fun y : Vec K 8 => (y 0 + y 4)) (fun w : Vec K 8 => (w 1 - w 5))
      (by intro u v t; grind) (by intro u v t; grind) (by intro u v t; grind)
      (CP.term (fun x : Vec K 8 => x 1) (fun y : Vec K 8 => (y 0 + y 4)) (fun w : Vec K 8 => (w 2 - w 6))
      (by intro u v t; grind) (by intro u v t; grind) (by intro u v t; grind)
      (CP.term (fun x : Vec K 8 => (x 3 + x 7)) (fun y : Vec K 8 => (y 0 + y 4)) (fun w : Vec K 8 => (w 4 - w 6))
      (by intro u v t; grind) (by intro u v t; grind) (by intro u v t; grind)
      CP.zero)))))))))))))).congr ?_
  funext x y w
  rw [LT_expand]
  grind

/-- Coordinates `(d₀,…,d₃,s₀,…,s₃)` on the second input: `y_j = s_j - d_j`, `y_{j+4} = d_j`. -/
def Φ (v : Vec K 8) : Vec K 8 := fun i =>
  match i with
  | ⟨0, _⟩ => v 4 - v 0
  | ⟨1, _⟩ => v 5 - v 1
  | ⟨2, _⟩ => v 6 - v 2
  | ⟨3, _⟩ => v 7 - v 3
  | ⟨4, _⟩ => v 0
  | ⟨5, _⟩ => v 1
  | ⟨6, _⟩ => v 2
  | _ => v 3

theorem Φ_lin : IsLinMap (Φ (K := K)) := by
  intro u v t
  funext i
  rcases i with ⟨_|_|_|_|_|_|_|_|n, h⟩ <;> simp only [Φ] <;> grind

/-- Rows `1,…,7` on columns `1,…,4`: independent of the coordinates `d`. -/
def T0 (x : Vec K 7) (v : Vec K 4) (w : Vec K 8) : K :=
  fsum 7 fun p => fsum 4 fun j =>
    x p * v j * w (lv ⟨p.val, by omega⟩ ⟨j.val, by omega⟩)

theorem T0_expand (x : Vec K 7) (v : Vec K 4) (w : Vec K 8) : T0 x v w =
  ((x 0 * v 0 * w 1 + (x 0 * v 1 * w 3 + (x 0 * v 2 * w 5 + (x 0 * v 3 * w 7 + 0)))) + ((x 1 * v 0 * w 2 + (x 1 * v 1 * w 3 + (x 1 * v 2 * w 6 + (x 1 * v 3 * w 7 + 0)))) + ((x 2 * v 0 * w 3 + (x 2 * v 1 * w 7 + (x 2 * v 2 * w 3 + (x 2 * v 3 * w 7 + 0)))) + ((x 3 * v 0 * w 4 + (x 3 * v 1 * w 5 + (x 3 * v 2 * w 6 + (x 3 * v 3 * w 7 + 0)))) + ((x 4 * v 0 * w 5 + (x 4 * v 1 * w 7 + (x 4 * v 2 * w 5 + (x 4 * v 3 * w 7 + 0)))) + ((x 5 * v 0 * w 6 + (x 5 * v 1 * w 7 + (x 5 * v 2 * w 6 + (x 5 * v 3 * w 7 + 0)))) + ((x 6 * v 0 * w 7 + (x 6 * v 1 * w 7 + (x 6 * v 2 * w 7 + (x 6 * v 3 * w 7 + 0)))) + 0))))))) := rfl

/-- Drop the identity row. -/
def ι (x : Vec K 7) : Vec K 8 := fun i =>
  match i with
  | ⟨0, _⟩ => x 0
  | ⟨1, _⟩ => x 1
  | ⟨2, _⟩ => x 2
  | ⟨3, _⟩ => x 3
  | ⟨4, _⟩ => x 4
  | ⟨5, _⟩ => x 5
  | ⟨6, _⟩ => x 6
  | _ => 0

theorem ι_lin : IsLinMap (ι (K := K)) := by
  intro u v t
  funext i
  rcases i with ⟨_|_|_|_|_|_|_|_|n, h⟩ <;> simp only [ι] <;> grind

/-- Output coordinates reordered: first the outputs `2, 3, 5`, then `1, 4, 6, 7, 8`. -/
def Ψ (u : Vec K 8) : Vec K 8 := fun i =>
  match i with
  | ⟨0, _⟩ => u 3
  | ⟨1, _⟩ => u 0
  | ⟨2, _⟩ => u 1
  | ⟨3, _⟩ => u 4
  | ⟨4, _⟩ => u 2
  | ⟨5, _⟩ => u 5
  | ⟨6, _⟩ => u 6
  | _ => u 7

theorem Ψ_lin : IsLinMap (Ψ (K := K)) := by
  intro u v t
  funext i
  rcases i with ⟨_|_|_|_|_|_|_|_|n, h⟩ <;> simp only [Ψ] <;> grind

/-- Rows `7, 3, 5, 6, 1, 4` (row `2` omitted). -/
def κ (z : Vec K 6) : Vec K 7 := fun i =>
  match i with
  | ⟨0, _⟩ => z 4
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => z 1
  | ⟨3, _⟩ => z 5
  | ⟨4, _⟩ => z 2
  | ⟨5, _⟩ => z 3
  | _ => z 0

theorem κ_lin : IsLinMap (κ (K := K)) := by
  intro u v t
  funext i
  rcases i with ⟨_|_|_|_|_|_|_|n, h⟩ <;> simp only [κ] <;> grind

def ev (n : Nat) (j : Fin n) : Vec K n := fun i => if i = j then 1 else 0

theorem lift_cover {n k : Nat} (i : Fin (n+k)) (h : k ≤ i.val) :
    i = lift k ⟨i.val - k, by omega⟩ := by
  apply Fin.ext
  rw [lift_val]
  show i.val = i.val - k + k
  omega

/-- Stage 1: the slices along `d` are `x₈ ⊗ (e_{j+4} - e_j)`, hence separating. -/
theorem stage1_sep (v : Vec K (4+4)) (hv : ∀ i : Fin 4, v (lift 4 i) = 0)
    (nz : ∃ i, v i ≠ 0) : ¬ ∀ w x, LT x (Φ v) w = 0 := by
  intro all
  obtain ⟨i, hi⟩ := nz
  have small : i.val < 4 := by
    apply Classical.byContradiction
    intro big
    exact hi ((congrArg v (lift_cover i (by omega))).trans (hv _))
  have e0 := all (ev 8 4) (ev 8 7)
  have e1 := all (ev 8 5) (ev 8 7)
  have e2 := all (ev 8 6) (ev 8 7)
  have e3 := all (ev 8 7) (ev 8 7)
  simp only [LT_expand, ev, Φ] at e0 e1 e2 e3
  rcases i with ⟨_|_|_|_|n, h⟩
  · exact hi (by simp at e0; grind)
  · exact hi (by simp at e1; grind)
  · exact hi (by simp at e2; grind)
  · exact hi (by simp at e3; grind)
  · omega

/-- Stage 2: deleting the identity row leaves `T0`, whatever the killed coordinates were. -/
theorem stage2_eq (x : Vec K 7) (v : Vec K 4) (w : Vec K 8) (u : Vec K 8)
    (hu : ∀ j : Fin 4, u (lift 4 j) = v j) : LT (ι x) (Φ u) w = T0 x v w := by
  have h0 : u 4 = v 0 := hu 0
  have h1 : u 5 = v 1 := hu 1
  have h2 : u 6 = v 2 := hu 2
  have h3 : u 7 = v 3 := hu 3
  rw [LT_expand, T0_expand]
  simp only [ι, Φ]
  grind

/-- Stage 3: the output slices for `2, 3, 5` are `x₁s₁, x₂s₁, x₄s₁`, hence separating. -/
theorem stage3_sep (u : Vec K (5+3)) (hu : ∀ i : Fin 5, u (lift 3 i) = 0)
    (nz : ∃ i, u i ≠ 0) : ¬ ∀ (x : Vec K 7) (v : Vec K 4), T0 x v (Ψ u) = 0 := by
  intro all
  obtain ⟨i, hi⟩ := nz
  have small : i.val < 3 := by
    apply Classical.byContradiction
    intro big
    exact hi ((congrArg u (lift_cover i (by omega))).trans (hu _))
  have e0 := all (ev 7 0) (ev 4 0)
  have e1 := all (ev 7 1) (ev 4 0)
  have e2 := all (ev 7 3) (ev 4 0)
  simp only [T0_expand, ev, Ψ] at e0 e1 e2
  rcases i with ⟨_|_|_|n, h⟩
  · exact hi (by simp at e0; grind)
  · exact hi (by simp at e1; grind)
  · exact hi (by simp at e2; grind)
  · omega

/-- Stage 4: rows `7, 3, 5, 6, 1, 4` remain independent for every complement. -/
theorem stage4_sep (s : Vec K 5 → Vec K (5+3)) (hs : ∀ x (i : Fin 5), s x (lift 3 i) = x i)
    (z : Vec K 6) (zero : ∀ (ω : Vec K 5) (v : Vec K 4), T0 (κ z) v (Ψ (s ω)) = 0) :
    ∀ i, z i = 0 := by
  have tail : ∀ (ω : Vec K 5), s ω 3 = ω 0 ∧ s ω 4 = ω 1 ∧ s ω 5 = ω 2 ∧ s ω 6 = ω 3 ∧
      s ω 7 = ω 4 := fun ω => ⟨hs ω 0, hs ω 1, hs ω 2, hs ω 3, hs ω 4⟩
  obtain ⟨a3, a4, a5, a6, a7⟩ := tail (ev 5 1)
  obtain ⟨b3, b4, b5, b6, b7⟩ := tail (ev 5 2)
  obtain ⟨c3, c4, c5, c6, c7⟩ := tail (ev 5 3)
  obtain ⟨d3, d4, d5, d6, d7⟩ := tail (ev 5 4)
  have za1 := zero (ev 5 1) (ev 4 1)
  have zb1 := zero (ev 5 2) (ev 4 1)
  have za0 := zero (ev 5 1) (ev 4 0)
  have zb0 := zero (ev 5 2) (ev 4 0)
  have zc0 := zero (ev 5 3) (ev 4 0)
  have zd0 := zero (ev 5 4) (ev 4 0)
  simp only [T0_expand, ev, Ψ, κ] at za1 zb1 za0 zb0 zc0 zd0
  simp only [ev] at a3 a4 a5 a6 a7 b3 b4 b5 b6 b7 c3 c4 c5 c6 c7 d3 d4 d5 d6 d7
  simp at za1 zb1 za0 zb0 zc0 zd0 a3 a4 a5 a6 a7 b3 b4 b5 b6 b7 c3 c4 c5 c6 c7 d3 d4 d5 d6 d7
  have z4 : z 4 = 0 := by grind
  have z5 : z 5 = 0 := by grind
  have z1 : z 1 = 0 := by grind
  have z2 : z 2 = 0 := by grind
  have z3 : z 3 = 0 := by grind
  have z0 : z 0 = 0 := by grind
  intro i
  rcases i with ⟨_|_|_|_|_|_|n, h⟩
  · exact z0
  · exact z1
  · exact z2
  · exact z3
  · exact z4
  · exact z5
  · omega

/-- **Lower bound.** Any decomposition of the width-3 Laver tensor has at least 13 terms. -/
theorem laver3_lower {r : Nat} (h : CP r (LT (K := K))) : 13 ≤ r := by
  -- stage 1: second input first, in coordinates `(d, s)`
  have c1 : CP r (fun (v : Vec K (4+4)) (w : Vec K 8) (x : Vec K 8) => LT x (Φ v) w) :=
    h.rot.pre Φ Φ_lin
  obtain ⟨s4, l4, t4, r1, e1, cp1⟩ := kill 4 c1 stage1_sep
  -- stage 2: first input first, identity row deleted
  have c2 : CP r1 (fun (x : Vec K 7) (v : Vec K 4) (w : Vec K 8) => T0 x v w) := by
    refine (cp1.rot.rot.pre ι ι_lin).congr ?_
    funext x v w
    exact stage2_eq x v w (s4 v) (t4 v)
  -- stage 3: output first, coordinates `2, 3, 5` killed
  have c3 : CP r1 (fun (u : Vec K (5+3)) (x : Vec K 7) (v : Vec K 4) => T0 x v (Ψ u)) :=
    c2.rot.rot.pre Ψ Ψ_lin
  obtain ⟨s3, l3, t3, r2, e2, cp2⟩ := kill 3 c3 stage3_sep
  -- stage 4: six independent rows
  have c4 : CP r2 (fun (z : Vec K 6) (ω : Vec K 5) (v : Vec K 4) => T0 (κ z) v (Ψ (s3 ω))) := by
    refine (cp2.rot.pre κ κ_lin).congr ?_
    rfl
  have six : 6 ≤ r2 := flat_lower (cp2.rot.pre κ κ_lin) fun z e => stage4_sep s3 t3 z
    fun ω v => e ω v
  omega

/-- **Exact rank.** Over every field the width-3 Laver tensor has rank exactly 13. -/
theorem laver3_rank : CP 13 (LT (K := K)) ∧ ∀ r, CP r (LT (K := K)) → 13 ≤ r :=
  ⟨laver3_upper, fun _ h => laver3_lower h⟩

end Laver3
