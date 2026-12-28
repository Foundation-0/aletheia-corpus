import CodingHomology.Product
/-
The cycle and the path as check matrices, and the codes that their products give: the toric code of every size with the
parameters `[[2 L², 2, L]]` and the planar code with the parameters `[[L² + (L - 1)², 1, L]]`.
-/
namespace CodingHomology

section Factors
variable {K : Type} [Field K]

/-- The checks `x i = x (i + 1)` around a cycle of length `L = m + 1`. -/
def ring (K : Type) [Field K] (m : Nat) : Mat K (m + 1) (m + 1) := fun i => unit i - unit (i + 1)

/-- The checks `x i = x (i + 1)` along a path with `m + 1` places. -/
def path (K : Type) [Field K] (m : Nat) : Mat K m (m + 1) := fun i => unit i.castSucc - unit i.succ

theorem ring_mv {m : Nat} (x : Vec K (m + 1)) (i : Fin (m + 1)) : mv (ring K m) x i = x i - x (i + 1) := by
  show dot (unit i - unit (i + 1)) x = _
  rw [sub_dot, unit_dot, unit_dot]

theorem path_mv {m : Nat} (x : Vec K (m + 1)) (i : Fin m) : mv (path K m) x i = x i.castSucc - x i.succ := by
  show dot (unit i.castSucc - unit i.succ) x = _
  rw [sub_dot, unit_dot, unit_dot]

omit [Field K] in
/-- Equal neighbours make a constant vector. -/
theorem constant_of_steps {m : Nat} (x : Vec K (m + 1)) (h : ∀ i : Fin m, x i.castSucc = x i.succ) : x = fun _ => x 0 := by
  have h1 : ∀ j (hj : j < m + 1), x ⟨j, hj⟩ = x 0 := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih => intro hj; rw [← ih (by omega)]; exact (h ⟨j, by omega⟩).symm
  funext i; exact h1 i.val i.isLt

theorem castSucc_add_one {m : Nat} (i : Fin m) : i.castSucc + 1 = i.succ := by
  refine Fin.ext ?_
  rw [Fin.val_add_one_of_lt (Fin.castSucc_lt_last i)]; rfl

/-- The kernel of the path is the repetition code. -/
theorem path_ker {m : Nat} (x : Vec K (m + 1)) : Ker (path K m) x ↔ Constant x := by
  constructor
  · intro h
    exact ⟨x 0, constant_of_steps x fun i => by have := congrFun h i; rw [path_mv, zero_at] at this; grind⟩
  · rintro ⟨a, rfl⟩; funext i; rw [path_mv, zero_at]; grind

/-- The kernel of the cycle is the repetition code. -/
theorem ring_ker {m : Nat} (x : Vec K (m + 1)) : Ker (ring K m) x ↔ Constant x := by
  constructor
  · intro h
    refine ⟨x 0, constant_of_steps x fun i => ?_⟩
    have := congrFun h i.castSucc
    rw [ring_mv, castSucc_add_one, zero_at] at this; grind
  · rintro ⟨a, rfl⟩; funext i; rw [ring_mv, zero_at]; grind

theorem ring_rank (m : Nat) : Rank (ring K m) m := by
  classical
  obtain ⟨r, _, hr⟩ := exists_rank (ring K m)
  have h1 := rank_nullity hr ((HasDim.congr ring_ker).2 (repetition (m + 1) (by omega)).dim)
  have : r = m := by omega
  exact this ▸ hr

theorem path_rank (m : Nat) : Rank (path K m) m := by
  classical
  obtain ⟨r, _, hr⟩ := exists_rank (path K m)
  have h1 := rank_nullity hr ((HasDim.congr path_ker).2 (repetition (m + 1) (by omega)).dim)
  have : r = m := by omega
  exact this ▸ hr

/-- The columns of the cycle have the constant vectors as their only relations too. -/
theorem ring_tr_ker {m : Nat} (x : Vec K (m + 1)) : Ker (tr (ring K m)) x ↔ Constant x := by
  classical
  have hC := (repetition (K := K) (m + 1) (by omega)).dim
  have hK := ker_dim (rank_tr (ring_rank (K := K) m))
  have e : m + 1 - m = 1 := by omega
  rw [e] at hK
  refine (HasDim.full hC hK ?_ x).symm
  rintro _ ⟨a, rfl⟩
  refine vec_ext fun z => ?_
  rw [dot_zero, dot_mv, tr_tr]
  -- the sum of the entries of a difference vector is 0
  have shift : ∀ x : Vec K (m + 1), sum (fun i => x (i + 1)) = sum x := by
    intro x
    have h2 : ∀ (n : Nat) (f : Nat → K), sum (fun i : Fin (n + 1) => f i.val) = sum (fun i : Fin n => f i.val) + f n := by
      intro n f; rw [sum_val, sum_val]; rfl
    have h3 : sum (fun i : Fin (m + 1) => x (i + 1)) = sum (fun i : Fin (m + 1) => extend x ((i.val + 1) % (m + 1))) := by
      refine sum_congr fun i => ?_
      rw [← extend_val x (i + 1), Fin.val_add]
      congr 1
      cases m with
      | zero => omega
      | succ m => rfl
    rw [h3, h2 m fun j => extend x ((j + 1) % (m + 1)), Nat.mod_self]
    show _ = x 0 + sum fun i : Fin m => x i.succ
    have h4 : sum (fun i : Fin m => extend x ((i.val + 1) % (m + 1))) = sum fun i : Fin m => x i.succ := by
      refine sum_congr fun i => ?_
      rw [Nat.mod_eq_of_lt (by omega)]
      exact extend_val x i.succ
    rw [h4, show extend x 0 = x 0 from extend_val x 0]; grind
  have h5 : mv (ring K m) z = z - fun i => z (i + 1) := funext fun i => ring_mv z i
  rw [h5, sub_dot]
  unfold dot
  rw [sum_mul_right, sum_mul_right, shift]; grind

end Factors

/-! ### The toric code -/

section Codes
variable {K : Type} [Field K] [DecidableEq K]

theorem constant_dist (n : Nat) (hn : 1 ≤ n) {C : Vec K n → Prop} (h : ∀ v, C v ↔ Constant v) : DistGe C n :=
  fun v hv h0 => (repetition n hn).dist.1 v ((h v).1 hv) h0

/-- **The toric code of size `L = m + 1` has the parameters `[[2 L², 2, L]]`**, for every `L ≥ 1` and over every field. -/
theorem toric (m : Nat) : IsCss (productX (ring K m) (ring K m)) (productZ (ring K m) (ring K m)) 2 (m + 1) := by
  have hC := repetition (K := K) (m + 1) (by omega)
  have h1 := (HasDim.congr ring_ker).2 hC.dim
  have h2 := (HasDim.congr ring_tr_ker).2 hC.dim
  have d1 := constant_dist (m + 1) (by omega) (ring_ker (K := K) (m := m))
  have d2 := constant_dist (m + 1) (by omega) (ring_tr_ker (K := K) (m := m))
  obtain ⟨_, x, hx, h0, hw⟩ := hC.dist
  refine ⟨product_complex _ _, kunneth h1 h1 h2 h2, product_cycles d1 d2, product_cocycles d2 d1, .inl ?_⟩
  exact Eq.mp (by rw [hw]) (cycle_from_first ((ring_ker x).2 hx) h0 ((ring_ker x).2 hx) h0)

/-- **The planar code of size `L = m + 1` has the parameters `[[L² + (L - 1)², 1, L]]`.** -/
theorem planar (m : Nat) : IsCss (productX (path K m) (path K m)) (productZ (path K m) (path K m)) 1 (m + 1) := by
  have hC := repetition (K := K) (m + 1) (by omega)
  have h1 := (HasDim.congr path_ker).2 hC.dim
  have h2 : HasDim (Ker (tr (path K m))) 0 := by
    have := ker_dim (rank_tr (path_rank (K := K) m))
    rwa [Nat.sub_self] at this
  have h3 : ∀ v, Ker (tr (path K m)) v → v = 0 := by
    obtain ⟨B, _, h⟩ := h2
    intro v hv
    obtain ⟨c, rfl⟩ := (h v).1 hv
    rw [show c = 0 from funext fun i => i.elim0, mv_zero]
  have d1 := constant_dist (m + 1) (by omega) (path_ker (K := K) (m := m))
  have d2 : DistGe (Ker (tr (path K m))) (m + 1) := fun v hv h0 => absurd (h3 v hv) h0
  obtain ⟨_, x, hx, h0, hw⟩ := hC.dist
  refine ⟨product_complex _ _, kunneth h1 h1 h2 h2, product_cycles d1 d2, product_cocycles d2 d1, .inl ?_⟩
  exact Eq.mp (by rw [hw]) (cycle_from_first ((path_ker x).2 hx) h0 ((path_ker x).2 hx) h0)

/-- **A classical code times a repetition code.** If `H` has independent rows and `ker H` is an `[n, k, d]` code, the
product with the path of `d` places has the parameters `[[n d + r (d - 1), k, d]]`. -/
theorem times_path {r n k m : Nat} {H : Mat K r n} (hC : IsCode (Ker H) k (m + 1)) (hr : Rank H r) :
    IsCss (productX H (path K m)) (productZ H (path K m)) k (m + 1) := by
  have hR := repetition (K := K) (m + 1) (by omega)
  have h1 := (HasDim.congr path_ker).2 hR.dim
  have h2 : HasDim (Ker (tr (path K m))) 0 := by
    have := ker_dim (rank_tr (path_rank (K := K) m))
    rwa [Nat.sub_self] at this
  have h2' : HasDim (Ker (tr H)) 0 := by
    have := ker_dim (rank_tr hr)
    rwa [Nat.sub_self] at this
  have h3 : ∀ {a : Nat} {S : Vec K a → Prop}, HasDim S 0 → DistGe S (m + 1) := by
    rintro a S ⟨B, _, h⟩ v hv h0
    obtain ⟨c, rfl⟩ := (h v).1 hv
    exact absurd (show mv B c = 0 by rw [show c = 0 from funext fun i => i.elim0, mv_zero]) h0
  have d1 := constant_dist (m + 1) (by omega) (path_ker (K := K) (m := m))
  obtain ⟨_, x, hx, h0, hw⟩ := hC.dist
  obtain ⟨_, y, hy, h0', _⟩ := hR.dist
  refine ⟨product_complex _ _, ?_, product_cycles hC.dist.1 (h3 h2), product_cocycles (h3 h2') d1, .inl ?_⟩
  · have := kunneth hC.dim h1 h2' h2
    exact Eq.mp (congrArg _ (by omega)) this
  · exact Eq.mp (by rw [hw]) (cycle_from_first hx h0 ((path_ker y).2 hy) h0' (H2 := path K m))

end Codes

end CodingHomology
