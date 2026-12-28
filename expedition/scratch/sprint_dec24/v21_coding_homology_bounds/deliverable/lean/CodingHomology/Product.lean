import CodingHomology.Chain
/-
The hypergraph product of two classical check matrices (Tillich and Zémor): the chain condition for all matrices, the
dimension of the homology, the weights of the checks, and the distance.

A vector of length `n₁ n₂ + r₁ r₂` is read as two tables, `X` with `n₁` rows and `n₂` columns and `Y` with `r₁` rows and
`r₂` columns.
-/
namespace CodingHomology

section Product
variable {K : Type} [Field K] {r1 n1 r2 n2 : Nat}

/-- `Hx = [H₁ ⊗ 1 | 1 ⊗ H₂ᵀ]`. -/
def productX (H1 : Mat K r1 n1) (H2 : Mat K r2 n2) : Mat K (r1 * n2) (n1 * n2 + r1 * r2) :=
  beside (kron H1 (one K n2)) (kron (one K r1) (tr H2))

/-- `Hz = [1 ⊗ H₂ | -H₁ᵀ ⊗ 1]`. The sign is needed over general fields and disappears over the field with 2 elements. -/
def productZ (H1 : Mat K r1 n1) (H2 : Mat K r2 n2) : Mat K (n1 * r2) (n1 * n2 + r1 * r2) :=
  beside (kron (one K n1) H2) (kron (-tr H1) (one K r2))

/-- Two tables behind each other, as one vector. -/
def pack (X : Mat K n1 n2) (Y : Mat K r1 r2) : Vec K (n1 * n2 + r1 * r2) := join (flat X) (flat Y)

omit [Field K] in
theorem pack_surjective (z : Vec K (n1 * n2 + r1 * r2)) : ∃ X Y, z = pack (n1 := n1) (n2 := n2) (r1 := r1) (r2 := r2) X Y :=
  ⟨table (left z), table (right z), by unfold pack; rw [flat_table, flat_table, join_left_right]⟩

omit [Field K] in
theorem pack_inj {X X' : Mat K n1 n2} {Y Y' : Mat K r1 r2} : pack X Y = pack X' Y' ↔ X = X' ∧ Y = Y' := by
  constructor
  · intro h
    have h1 := congrArg left h
    have h2 := congrArg right h
    unfold pack at h1 h2
    rw [left_join, left_join] at h1
    rw [right_join, right_join] at h2
    exact ⟨flat_inj h1, flat_inj h2⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem pack_zero : pack (0 : Mat K n1 n2) (0 : Mat K r1 r2) = 0 := by
  funext i; unfold pack join; split <;> rfl

variable (H1 : Mat K r1 n1) (H2 : Mat K r2 n2)

theorem productX_mv (X : Mat K n1 n2) (Y : Mat K r1 r2) :
    mv (productX H1 H2) (pack X Y) = flat (mm H1 X + mm Y H2) := by
  unfold productX pack
  rw [beside_mv, kron_flat, kron_flat, tr_one, mm_one, one_mm, tr_tr]; rfl

theorem tr_neg {m n : Nat} (A : Mat K m n) : tr (-A) = -tr A := rfl
theorem neg_mm {m n p : Nat} (A : Mat K m n) (B : Mat K n p) : mm (-A) B = -mm A B := by
  funext i j; show sum _ = -sum _; rw [← sum_neg]; exact sum_congr fun k => by simp only [neg_at]; grind
theorem neg_neg_mat {m n : Nat} (A : Mat K m n) : - -A = A := by funext i j; simp only [neg_at]; grind

theorem productZ_tr_mv (W : Mat K n1 r2) :
    mv (tr (productZ H1 H2)) (flat W) = pack (mm W H2) (-mm H1 W) := by
  unfold productZ pack
  rw [tr_beside_mv, tr_kron, tr_kron, kron_flat, kron_flat, tr_one, tr_one, one_mm, tr_tr, tr_one, mm_one, tr_neg, tr_tr,
    neg_mm]

theorem productX_tr_mv (V : Mat K r1 n2) :
    mv (tr (productX H1 H2)) (flat V) = pack (mm (tr H1) V) (mm V (tr H2)) := by
  unfold productX pack
  rw [tr_beside_mv, tr_kron, tr_kron, kron_flat, kron_flat]
  simp only [tr_one, one_mm, mm_one, tr_tr]

theorem productZ_mv (X : Mat K n1 n2) (Y : Mat K r1 r2) :
    mv (productZ H1 H2) (pack X Y) = flat (mm X (tr H2) - mm (tr H1) Y) := by
  unfold productZ pack
  rw [beside_mv, kron_flat, kron_flat, tr_one, mm_one, one_mm, neg_mm]
  funext i
  show flat (mm X (tr H2)) i + -(flat (mm (tr H1) Y) i) = flat (mm X (tr H2)) i - flat (mm (tr H1) Y) i
  grind

/-- **The product is a chain complex, for all matrices over every field.** -/
theorem product_complex : IsComplex (productX H1 H2) (productZ H1 H2) := by
  unfold IsComplex
  rw [mm_eq_zero]
  intro w
  rw [← flat_table w, productZ_tr_mv, productX_mv, ← mm_assoc]
  funext i
  show mm (mm H1 (table w)) H2 (rowOf i) (colOf i) + mm (-mm H1 (table w)) H2 (rowOf i) (colOf i) = 0
  rw [neg_mm, neg_at, neg_at]; grind

/-! ### Dimension of the homology -/

theorem kron_injective {m n p q : Nat} {A : Mat K m n} {B : Mat K p q} (hA : Injective A) (hB : Injective B) :
    Injective (kron A B) := by
  intro x hx
  rw [← flat_table x, kron_flat, ← flat_zero] at hx
  have hx := flat_inj hx
  obtain ⟨L, hL⟩ := hA.left_inverse
  obtain ⟨M, hM⟩ := hB.left_inverse
  have h1 : mm (mm L (mm (mm A (table x)) (tr B))) (tr M) = table x := by
    rw [mm_assoc A, ← mm_assoc L, hL, one_mm, mm_assoc, ← tr_mm, hM, tr_one, mm_one]
  rw [hx, mm_zero, zero_mm] at h1
  rw [← flat_table x, ← h1]; rfl

/-- The tables with columns in `ker A` and rows in `ker B` form a space of dimension `a b`. -/
theorem tensor_dim {m n p q a b : Nat} {A : Mat K m n} {B : Mat K p q} (ha : HasDim (Ker A) a) (hb : HasDim (Ker B) b) :
    HasDim (fun v : Vec K (n * q) => mm A (table v) = 0 ∧ mm (table v) (tr B) = 0) (a * b) := by
  obtain ⟨P, hP, ha⟩ := ha
  obtain ⟨Q, hQ, hb⟩ := hb
  refine ⟨kron P Q, kron_injective hP hQ, fun v => ⟨?_, ?_⟩⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨X, hX⟩ := lift P (table v) fun j => (ha _).1 (funext fun i => congrFun (congrFun h1 i) j)
    obtain ⟨L, hL⟩ := hP.left_inverse
    have h3 : X = mm L (table v) := by rw [← hX, ← mm_assoc, hL, one_mm]
    have h4 : mm B (tr X) = 0 := by
      have := congrArg tr (show mm X (tr B) = 0 by rw [h3, mm_assoc, h2, mm_zero])
      rwa [tr_mm, tr_tr] at this
    obtain ⟨Z, hZ⟩ := lift Q (tr X) fun j => (hb _).1 (funext fun i => congrFun (congrFun h4 i) j)
    refine ⟨flat (tr Z), ?_⟩
    have h5 : X = mm (tr Z) (tr Q) := by rw [← tr_mm, hZ, tr_tr]
    rw [kron_flat, mm_assoc, ← h5, hX, flat_table]
  · rintro ⟨z, rfl⟩
    rw [← flat_table z, kron_flat, table_flat]
    have hAP : mm A P = 0 := mm_eq_zero.2 fun x => (ha _).2 ⟨x, rfl⟩
    have hBQ : mm B Q = 0 := mm_eq_zero.2 fun x => (hb _).2 ⟨x, rfl⟩
    constructor
    · rw [← mm_assoc, ← mm_assoc, hAP, zero_mm, zero_mm]
    · rw [mm_assoc, ← tr_mm, hBQ, tr_zero, mm_zero]

theorem rank_of_left_kernel {m n r k : Nat} {A : Mat K m n} (hr : Rank A r) (hk : HasDim (Ker (tr A)) k) : r + k = m :=
  rank_nullity (rank_tr hr) hk

variable {H1 H2}

/-- **Künneth formula.** With `k₁ = dim ker H₁`, `k₂ = dim ker H₂` and `t₁ = dim ker H₁ᵀ`, `t₂ = dim ker H₂ᵀ`, the
homology of the product has dimension `k₁ k₂ + t₁ t₂`. -/
theorem kunneth {k1 k2 t1 t2 : Nat} (h1 : HasDim (Ker H1) k1) (h2 : HasDim (Ker H2) k2) (h1t : HasDim (Ker (tr H1)) t1)
    (h2t : HasDim (Ker (tr H2)) t2) : Homology (productX H1 H2) (productZ H1 H2) (k1 * k2 + t1 * t2) := by
  obtain ⟨rx, _, hx⟩ := exists_rank (productX H1 H2)
  obtain ⟨rz, _, hz⟩ := exists_rank (productZ H1 H2)
  obtain ⟨p1, _, hp1⟩ := exists_rank H1
  obtain ⟨p2, _, hp2⟩ := exists_rank H2
  have hx' : HasDim (Ker (tr (productX H1 H2))) (t1 * k2) := by
    refine (HasDim.congr fun v => ?_).2 (tensor_dim h1t h2)
    unfold Ker
    conv => lhs; rw [← flat_table v]
    rw [productX_tr_mv, ← pack_zero, pack_inj]
  have hz' : HasDim (Ker (tr (productZ H1 H2))) (k1 * t2) := by
    refine (HasDim.congr fun v => ?_).2 (tensor_dim h1 h2t)
    unfold Ker
    conv => lhs; rw [← flat_table v]
    rw [productZ_tr_mv, ← pack_zero, pack_inj, tr_tr]
    have : -mm H1 (table v) = 0 ↔ mm H1 (table v) = 0 := by
      constructor
      · intro h; rw [← neg_neg_mat (mm H1 (table v)), h]; funext i j; simp only [neg_at, zero_at]; grind
      · intro h; rw [h]; funext i j; simp only [neg_at, zero_at]; grind
    rw [this]; exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  rw [homology_iff (product_complex H1 H2) hx hz]
  have e1 := rank_of_left_kernel hx hx'
  have e2 := rank_of_left_kernel hz hz'
  have e3 := rank_nullity hp1 h1
  have e4 := rank_nullity hp2 h2
  have e5 := rank_of_left_kernel hp1 h1t
  have e6 := rank_of_left_kernel hp2 h2t
  rw [← e5, ← e4, Nat.add_mul, Nat.mul_add, Nat.mul_add] at e1
  rw [← e3, ← e6, Nat.add_mul, Nat.mul_add, Nat.mul_add] at e2
  rw [← e3, ← e4, ← e5, ← e6]
  simp only [Nat.add_mul, Nat.mul_add]
  omega

/-! ### Distance -/

section Weights
variable [DecidableEq K]

theorem wt_mv_le {m n : Nat} (A : Mat K m n) (x : Vec K n) : wt (mv A x) ≤ wt (flat A) := by
  rw [wt_flat]
  refine sum_le fun i => ?_
  split
  · omega
  · rename_i h
    exact wt_pos fun e => h (by show dot (A i) x = 0; rw [e, zero_dot])

theorem wt_flat_tr {m n : Nat} (A : Mat K m n) : wt (flat (tr A)) = wt (flat A) := by
  rw [wt_flat, wt_flat]; exact sum_comm _

theorem wt_pack (X : Mat K n1 n2) (Y : Mat K r1 r2) : wt (pack X Y) = wt (flat X) + wt (flat Y) := wt_join _ _

/-- Light solutions of `H₁ X + Y H₂ = 0` are of the form `X = W H₂`, `Y = -H₁ W`, if the words of `ker H₁` and of
`ker H₂ᵀ` are heavy. -/
theorem light_solution {d : Nat} (h1 : DistGe (Ker H1) d) (h2 : DistGe (Ker (tr H2)) d) (X : Mat K n1 n2) (Y : Mat K r1 r2)
    (h : mm H1 X + mm Y H2 = 0) (hX : wt (flat X) < d) (hY : wt (flat Y) < d) :
    ∃ W, X = mm W H2 ∧ Y = -mm H1 W := by
  have e1 : ∀ v, mv H1 (mv X v) = -mv Y (mv H2 v) := fun v => by
    have := congrArg (fun M => mv M v) h
    simp only [add_mv, mm_mv, zero_mv] at this
    funext i; have := congrFun this i; simp only [add_at, zero_at, neg_at] at *; grind
  -- X kills the kernel of H₂
  have h3 : ∀ v, Ker H2 v → mv X v = 0 := fun v hv => Classical.byContradiction fun h0 => by
    have := h1 (mv X v) (by unfold Ker at *; rw [e1, hv, mv_zero]; funext i; simp only [neg_at, zero_at]; grind) h0
    have := wt_mv_le X v; omega
  -- Yᵀ kills the kernel of H₁ᵀ
  have e2 : ∀ s, mv (tr H2) (mv (tr Y) s) = -mv (tr X) (mv (tr H1) s) := fun s => by
    have h' := congrArg tr h
    have h' : mm (tr X) (tr H1) + mm (tr H2) (tr Y) = 0 := by rw [← tr_mm, ← tr_mm]; exact h'
    have := congrArg (fun M => mv M s) h'
    simp only [add_mv, mm_mv, zero_mv] at this
    funext i; have := congrFun this i; simp only [add_at, zero_at, neg_at] at *; grind
  have h4 : ∀ s, Ker (tr H1) s → mv (tr Y) s = 0 := fun s hs => Classical.byContradiction fun h0 => by
    have := h2 (mv (tr Y) s) (by unfold Ker at *; rw [e2, hs, mv_zero]; funext i; simp only [neg_at, zero_at]; grind) h0
    have := wt_mv_le (tr Y) s
    rw [wt_flat_tr] at this; omega
  -- so the rows of X are combinations of the rows of H₂, and the columns of Y are combinations of the columns of H₁
  obtain ⟨W, hW⟩ := lift (tr H2) (tr X) fun i => (perp_ker H2 _).1 fun s hs => by
    have := congrFun (h3 s hs) i
    rw [dot_comm]; exact this
  obtain ⟨U, hU⟩ := lift H1 Y fun j => (perp_ker (tr H1) _).1 fun s hs => by
    have := congrFun (h4 s hs) j
    rw [dot_comm]; exact this
  have hW : X = mm (tr W) H2 := by rw [← tr_tr X, ← hW, tr_mm, tr_tr]
  -- the rest Y' = Y + H₁ W has rows in the kernel of H₂ᵀ, and splits
  obtain ⟨q, _, Q, hQ, hq⟩ := exists_dim (ker_subspace (tr H2))
  obtain ⟨L, hL⟩ := hQ.left_inverse
  let Y' := mm H1 (U + tr W)
  have hY' : Y' = Y + mm H1 (tr W) := by show mm H1 (U + tr W) = _; rw [mm_add, hU]
  have h5 : mm (tr H2) (tr Y') = 0 := by
    have : mm Y' H2 = 0 := by rw [hY', add_mm, mm_assoc, ← hW, ← h]; exact vec_add_comm' _ _
    have := congrArg tr this
    rwa [tr_mm] at this
  obtain ⟨Z, hZ⟩ := lift Q (tr Y') fun j => (hq _).1 (funext fun i => congrFun (congrFun h5 i) j)
  have h6 : Y' = mm (tr Z) (tr Q) := by rw [← tr_mm, hZ, tr_tr]
  have h7 : mm Y' (mm (tr L) (tr Q)) = Y' := by
    conv => lhs; rw [h6]
    rw [mm_assoc, ← mm_assoc (tr Q), ← tr_mm L Q, hL, tr_one, one_mm, ← h6]
  let T := mm (U + tr W) (mm (tr L) (tr Q))
  have h8 : mm T H2 = 0 := by
    have : mm (tr Q) H2 = 0 := by
      have := congrArg tr (mm_eq_zero.2 fun x => (hq _).2 ⟨x, rfl⟩ : mm (tr H2) Q = 0)
      rwa [tr_mm, tr_tr] at this
    show mm (mm (U + tr W) (mm (tr L) (tr Q))) H2 = 0
    rw [mm_assoc, mm_assoc, this, mm_zero, mm_zero]
  have h9 : mm H1 T = Y' := by
    show mm H1 (mm (U + tr W) (mm (tr L) (tr Q))) = Y'
    rw [← mm_assoc]; exact h7
  refine ⟨tr W - T, ?_, ?_⟩
  · rw [sub_mm, h8, ← hW]; funext i j; simp only [sub_at, zero_at]; grind
  · rw [mm_sub, h9, hY']; funext i j; simp only [sub_at, neg_at, add_at]; grind
where
  vec_add_comm' {m n : Nat} (A B : Mat K m n) : A + B = B + A := by funext i j; simp only [add_at]; grind

/-- **Distance of the product, cycles.** Every nontrivial cycle has at least the weight `d` if all nonzero words of
`ker H₁` and of `ker H₂ᵀ` have. -/
theorem product_cycles {d : Nat} (h1 : DistGe (Ker H1) d) (h2 : DistGe (Ker (tr H2)) d) :
    CycleGe (productX H1 H2) (productZ H1 H2) d := by
  rintro z ⟨hz, hn⟩
  obtain ⟨X, Y, rfl⟩ := pack_surjective z
  apply Nat.le_of_not_lt
  intro hlt
  rw [wt_pack] at hlt
  have hz : flat (mm H1 X + mm Y H2) = 0 := by rw [← productX_mv]; exact hz
  obtain ⟨W, hW, hW'⟩ := light_solution h1 h2 X Y (flat_inj (hz.trans flat_zero.symm)) (by omega) (by omega)
  exact hn ⟨flat W, by rw [productZ_tr_mv, ← hW, ← hW']⟩

/-- **Distance of the product, cocycles.** Every nontrivial cocycle has at least the weight `d` if all nonzero words of
`ker H₁ᵀ` and of `ker H₂` have. -/
theorem product_cocycles {d : Nat} (h1 : DistGe (Ker (tr H1)) d) (h2 : DistGe (Ker H2) d) :
    CycleGe (productZ H1 H2) (productX H1 H2) d := by
  rintro z ⟨hz, hn⟩
  obtain ⟨X, Y, rfl⟩ := pack_surjective z
  apply Nat.le_of_not_lt
  intro hlt
  rw [wt_pack] at hlt
  have hz : flat (mm X (tr H2) - mm (tr H1) Y) = 0 := by rw [← productZ_mv]; exact hz
  have hz := flat_inj (hz.trans flat_zero.symm)
  have hneg : wt (flat (-Y)) = wt (flat Y) := wt_neg (flat Y)
  obtain ⟨W, hW, hW'⟩ := light_solution (H1 := tr H1) (H2 := tr H2) h1 h2 (-Y) X (by
    rw [← hz]; funext i j
    show mm (tr H1) (-Y) i j + _ = _ - _
    have : mm (tr H1) (-Y) i j = -mm (tr H1) Y i j := by
      show sum _ = -sum _
      rw [← sum_neg]; exact sum_congr fun k => by simp only [neg_at]; grind
    rw [this]; grind) (by omega) (by omega)
  refine hn ⟨flat (-W), ?_⟩
  rw [productX_tr_mv, pack_inj]
  constructor
  · rw [hW']; funext i j; show sum _ = -sum _
    rw [← sum_neg]; exact sum_congr fun k => by simp only [neg_at]; grind
  · rw [neg_mm, ← hW, neg_neg_mat]

/-- If `ker H₂` contains more than 0, every word of `ker H₁` occurs as a nontrivial cycle of the same weight, in one
column of the first table. -/
theorem cycle_from_first {x : Vec K n1} (hx : Ker H1 x) (h0 : x ≠ 0) {v : Vec K n2} (hv : Ker H2 v) (hv0 : v ≠ 0) :
    ∃ z, Nontrivial (productX H1 H2) (productZ H1 H2) z ∧ wt z = wt x := by
  obtain ⟨j, hj⟩ := exists_entry hv0
  obtain ⟨i, hi⟩ := exists_entry h0
  let X : Mat K n1 n2 := fun i l => x i * unit j l
  refine ⟨pack X 0, ⟨?_, ?_⟩, ?_⟩
  · unfold Cycle Ker
    rw [productX_mv, zero_mm]
    have : mm H1 X = 0 := by
      funext a b
      show sum (fun k => H1 a k * (x k * unit j b)) = 0
      have e : ∀ k, H1 a k * (x k * unit j b) = H1 a k * x k * unit j b := fun k => by grind
      rw [sum_congr e, sum_mul_right]
      have : sum (fun k => H1 a k * x k) = 0 := congrFun hx a
      rw [this]; grind
    rw [this]; funext a; show (0 : K) + 0 = 0; grind
  · rintro ⟨w, hw⟩
    rw [← flat_table w, productZ_tr_mv, pack_inj] at hw
    have h1 : mv X v = 0 := by
      have hv : mv H2 v = 0 := hv
      rw [← hw.1, mm_mv, hv, mv_zero]
    have h2 := congrFun h1 i
    have h3 : mv X v i = x i * v j := by
      show sum (fun l => x i * unit j l * v l) = _
      have e : ∀ l, x i * unit j l * v l = x i * (unit j l * v l) := fun l => by grind
      rw [sum_congr e, sum_mul_left]; congr 1; exact unit_dot j v
    rw [h3] at h2
    simp only [zero_at] at h2
    have : x i = 0 ∨ v j = 0 := by grind
    exact this.elim hi hj
  · rw [wt_pack, wt_flat, wt_flat]
    have e0 : sum (fun i => wt ((0 : Mat K r1 r2) i)) = 0 := sum_eq_zero.2 fun i => wt_zero
    rw [e0, Nat.add_zero]
    refine sum_congr fun a => ?_
    by_cases ha : x a = 0
    · rw [ite_eq_left ha]
      refine wt_eq_zero.2 (funext fun l => ?_)
      show x a * unit j l = 0
      rw [ha]; grind
    · rw [ite_eq_right ha]
      have : wt (X a) = wt (unit j : Vec K n2) := by
        refine Nat.le_antisymm (wt_mono fun l h => ?_) (wt_mono fun l h => ?_)
        · show x a * unit j l = 0; rw [h]; grind
        · have h : x a * unit j l = 0 := h
          have : x a = 0 ∨ (unit j : Vec K n2) l = 0 := by grind
          exact this.resolve_left ha
      rw [this, wt_unit]

/-! ### Weights of rows and columns -/

theorem wt_kron {m n p q : Nat} (A : Mat K m n) (B : Mat K p q) (i : Fin (m * p)) :
    wt (kron A B i) = wt (A (rowOf i)) * wt (B (colOf i)) := by
  have h : kron A B i = flat fun a b => A (rowOf i) a * B (colOf i) b := rfl
  rw [h, wt_flat]
  unfold wt
  rw [← sum_mul_right]
  refine sum_congr fun a => ?_
  rw [← sum_mul_left]
  refine sum_congr fun b => ?_
  show (if A (rowOf i) a * B (colOf i) b = 0 then 0 else 1) = _
  generalize A (rowOf i) a = x
  generalize B (colOf i) b = y
  by_cases h1 : x = 0
  · rw [ite_eq_left h1, ite_eq_left (by rw [h1]; grind), Nat.zero_mul]
  · by_cases h2 : y = 0
    · rw [ite_eq_left h2, ite_eq_left (by rw [h2]; grind), Nat.mul_zero]
    · have : x * y ≠ 0 := fun h => by
        have : x = 0 ∨ y = 0 := by grind
        exact this.elim h1 h2
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right this]; rfl

variable (H1 H2)

/-- **Weights of the checks.** Each row of `Hx` has the weight of a row of `H₁` plus that of a column of `H₂`, and each
row of `Hz` has the weight of a row of `H₂` plus that of a column of `H₁`. -/
theorem product_row_weights :
    (∀ i, wt (productX H1 H2 i) = wt (H1 (rowOf i)) + wt (tr H2 (colOf i))) ∧
    ∀ i, wt (productZ H1 H2 i) = wt (H2 (colOf i)) + wt (tr H1 (rowOf i)) := by
  have hone : ∀ {n : Nat} (i : Fin n), wt (one K n i) = 1 := wt_unit
  constructor
  · intro i
    show wt (join (kron H1 (one K n2) i) (kron (one K r1) (tr H2) i)) = _
    rw [wt_join, wt_kron, wt_kron, hone, hone, Nat.mul_one, Nat.one_mul]
  · intro i
    show wt (join (kron (one K n1) H2 i) (kron (-tr H1) (one K r2) i)) = _
    rw [wt_join, wt_kron, wt_kron, hone, hone, Nat.mul_one, Nat.one_mul]
    congr 1; exact wt_neg _

/-- **Sparse factors give sparse products.** If the rows and the columns of both matrices have weight at most `w`, then
the rows of `Hx` and `Hz` have weight at most `2 w`. -/
theorem product_sparse {w : Nat} (h1 : ∀ i, wt (H1 i) ≤ w) (h1t : ∀ j, wt (tr H1 j) ≤ w) (h2 : ∀ i, wt (H2 i) ≤ w)
    (h2t : ∀ j, wt (tr H2 j) ≤ w) :
    (∀ i, wt (productX H1 H2 i) ≤ 2 * w) ∧ ∀ i, wt (productZ H1 H2 i) ≤ 2 * w := by
  obtain ⟨hx, hz⟩ := product_row_weights H1 H2
  constructor
  · intro i; rw [hx]; have := h1 (rowOf i); have := h2t (colOf i); omega
  · intro i; rw [hz]; have := h2 (colOf i); have := h1t (rowOf i); omega

/-- **Every place lies in few checks.** The columns of `Hx` have the weights of columns of `H₁` and of rows of `H₂`; the
columns of `Hz` have the weights of columns of `H₂` and of rows of `H₁`. -/
theorem product_column_weights (j : Fin (n1 * n2 + r1 * r2)) :
    (wt (tr (productX H1 H2) j) = if h : j.val < n1 * n2 then wt (tr H1 (rowOf (n := n2) ⟨j.val, h⟩))
      else wt (H2 (colOf (m := r1) (n := r2) ⟨j.val - n1 * n2, by omega⟩))) ∧
    wt (tr (productZ H1 H2) j) = if h : j.val < n1 * n2 then wt (tr H2 (colOf (m := n1) (n := n2) ⟨j.val, h⟩))
      else wt (H1 (rowOf (m := r1) (n := r2) ⟨j.val - n1 * n2, by omega⟩)) := by
  have hone : ∀ {n : Nat} (i : Fin n), wt (one K n i) = 1 := wt_unit
  have col : ∀ {m p q : Nat} (A : Mat K m p) (B : Mat K m q) (j : Fin (p + q)), tr (beside A B) j
      = if h : j.val < p then tr A ⟨j.val, h⟩ else tr B ⟨j.val - p, by omega⟩ := by
    intro m p q A B j
    funext i
    unfold tr beside join
    split <;> rfl
  unfold productX productZ
  rw [col, col]
  by_cases h : j.val < n1 * n2
  · simp only [dite_eq_left h, tr_kron, tr_one, wt_kron, hone, Nat.mul_one, Nat.one_mul, and_self]
  · simp only [dite_eq_right h, tr_kron, tr_one, wt_kron, hone, Nat.mul_one, Nat.one_mul, tr_tr, tr_neg, true_and]
    exact wt_neg _
end Weights
end Product

/-! ### The field with two elements -/

/-- Over the field with two elements the sign disappears. -/
theorem productZ_f2 {r1 n1 r2 n2 : Nat} (H1 : Mat F2 r1 n1) (H2 : Mat F2 r2 n2) :
    productZ H1 H2 = beside (kron (one F2 n1) H2) (kron (tr H1) (one F2 r2)) := by
  unfold productZ
  have : -tr H1 = tr H1 := by funext i j; simp only [neg_at]; grind
  rw [this]

/-- **`Hx Hzᵀ = 0` for all binary matrices `H₁` and `H₂`.** -/
theorem hypergraph_product {r1 n1 r2 n2 : Nat} (H1 : Mat F2 r1 n1) (H2 : Mat F2 r2 n2) :
    mm (beside (kron H1 (one F2 n2)) (kron (one F2 r1) (tr H2)))
      (tr (beside (kron (one F2 n1) H2) (kron (tr H1) (one F2 r2)))) = 0 := by
  rw [← productZ_f2]; exact product_complex H1 H2

/-- Over the field with three elements the formula without the sign fails, already for `H₁ = H₂ = [1]`. -/
theorem sign_needed : mm (beside (kron (one F3 1) (one F3 1)) (kron (one F3 1) (tr (one F3 1))))
    (tr (beside (kron (one F3 1) (one F3 1)) (kron (tr (one F3 1)) (one F3 1)))) ≠ 0 := by decide

end CodingHomology
