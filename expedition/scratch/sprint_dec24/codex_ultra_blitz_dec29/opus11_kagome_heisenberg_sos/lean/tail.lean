
/-! ## The certificate: seven spins, seventeen swaps, blocks of size at most 35 -/

/-- Integer coefficients of the swap words on the seven-spin cluster; the first word is the identity. -/
def ws : List Word := [(-1314, 0, 0), (8060, 0, 1), (11170, 0, 2), (6190, 0, 3), (6190, 0, 4), (8060, 1, 2), (6190, 2, 5), (6190, 2, 6), (3975, 3, 4), (3975, 5, 6), (395, 0, 5), (-395, 1, 3), (-395, 1, 6), (395, 2, 4), (395, 0, 6), (-395, 1, 4), (-395, 1, 5), (395, 2, 3)]

/-- The cluster in its twelve lattice orientations, as offsets from a cell. -/
def copies : List (List Site) := [
  [(0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 0, 2), (1, 0, 1), (1, 1, 1), (0, 2, 0)],
  [(1, 0, 1), (0, 0, 2), (0, 1, 0), (1, 0, 0), (1, 0, 2), (0, 1, 2), (0, 1, 1)],
  [(1, 0, 2), (1, 0, 0), (1, 0, 1), (2, 0, 1), (1, 1, 0), (0, 1, 0), (0, 0, 2)],
  [(0, 1, 0), (1, 0, 1), (0, 0, 2), (0, 1, 2), (0, 1, 1), (0, 0, 1), (0, 0, 0)],
  [(1, 1, 1), (1, 1, 2), (1, 1, 0), (0, 2, 0), (0, 1, 2), (1, 0, 2), (2, 0, 1)],
  [(0, 0, 2), (0, 1, 0), (1, 0, 1), (0, 0, 1), (0, 0, 0), (1, 0, 0), (1, 0, 2)],
  [(0, 1, 0), (0, 0, 2), (1, 0, 1), (0, 1, 1), (0, 1, 2), (1, 0, 2), (1, 0, 0)],
  [(1, 0, 1), (1, 0, 0), (1, 0, 2), (0, 0, 2), (0, 1, 0), (1, 1, 0), (2, 0, 1)],
  [(0, 0, 2), (1, 0, 1), (0, 1, 0), (0, 0, 0), (0, 0, 1), (0, 1, 1), (0, 1, 2)],
  [(1, 1, 0), (1, 1, 2), (1, 1, 1), (2, 0, 1), (1, 0, 2), (0, 1, 2), (0, 2, 0)],
  [(1, 0, 1), (0, 1, 0), (0, 0, 2), (1, 0, 2), (1, 0, 0), (0, 0, 0), (0, 0, 1)],
  [(0, 1, 2), (0, 1, 1), (0, 1, 0), (0, 2, 0), (1, 1, 1), (1, 0, 1), (0, 0, 2)]]

theorem block_0 : block ws 7 0 = true := by decide +kernel
theorem block_1 : block ws 7 1 = true := by decide +kernel
theorem block_2 : block ws 7 2 = true := by decide +kernel
theorem block_3 : block ws 7 3 = true := by decide +kernel
theorem block_4 : block ws 7 4 = true := by decide +kernel
theorem block_5 : block ws 7 5 = true := by decide +kernel
theorem block_6 : block ws 7 6 = true := by decide +kernel
theorem block_7 : block ws 7 7 = true := by decide +kernel
theorem cert_ok : ∀ k < 7 + 1, block ws 7 k = true := by
  intro k hk
  match k, hk with
  | 0, _ => exact block_0
  | 1, _ => exact block_1
  | 2, _ => exact block_2
  | 3, _ => exact block_3
  | 4, _ => exact block_4
  | 5, _ => exact block_5
  | 6, _ => exact block_6
  | 7, _ => exact block_7
  | k + 8, h => omega
theorem index_ok : ∀ C ∈ copies, C.length = 7 ∧ C.Nodup ∧ (∀ a ∈ C, a.1 < 3 ∧ a.2.1 < 3 ∧ a.2.2 < 3) := by decide +kernel
theorem word_ok : ∀ w ∈ ws, w.2.1 < 7 ∧ w.2.2 < 7 := by decide +kernel

/-! ## The torus -/

def sites (L : Nat) : List Site :=
  (List.range L).flatMap (fun x => (List.range L).flatMap (fun y => (List.range 3).map (fun s => (x, y, s))))
/-- The site with offset `p` from the cell `(x, y)`, coordinates modulo `L`. -/
def at' (L : Nat) (p : Site) (x y : Nat) : Site := ((x + p.1) % L, (y + p.2.1) % L, p.2.2)
def cellSum (L : Nat) (f : Nat → Nat → Int) : Int := total (List.range L) (fun x => total (List.range L) (f x))

/-- The six nearest-neighbour bonds of a kagome cell: the triangle inside it and the one shared with two neighbours. -/
def bonds : List (Site × Site) := [((0,0,0),(0,0,1)), ((0,0,0),(0,0,2)), ((0,0,1),(0,0,2)),
  ((0,0,2),(1,0,1)), ((0,0,2),(0,1,0)), ((0,1,0),(1,0,1))]

def normSq (L : Nat) (ψ : Cfg → Int) : Int := sumS (sites L) (fun σ => ψ σ * ψ σ) (fun _ => false)
/-- `4 ⟨ψ, H ψ⟩` with `4 S_a·S_b = 2 P_ab - 1`. -/
def energy4 (L : Nat) (ψ : Cfg → Int) : Int :=
  cellSum L (fun x y => total bonds (fun b => 2 * corr (sites L) ψ (at' L b.1 x y) (at' L b.2 x y) - normSq L ψ))

theorem corr_self (L : Nat) (ψ : Cfg → Int) (a : Site) : corr (sites L) ψ a a = normSq L ψ := by
  simp only [corr, sw_self, normSq]

theorem total_range_succ (n : Nat) (f : Nat → Int) : total (List.range (n + 1)) f = total (List.range n) f + f n := by
  rw [List.range_succ, total_append]; simp
theorem total_range_succ' (n : Nat) (f : Nat → Int) : total (List.range (n + 1)) f = f 0 + total (List.range n) (fun x => f (x + 1)) := by
  rw [List.range_succ_eq_map, total_cons, total_map]

theorem shift_one (L : Nat) (f : Nat → Int) : total (List.range L) (fun x => f ((x + 1) % L)) = total (List.range L) f := by
  cases L with
  | zero => rfl
  | succ n =>
    rw [total_range_succ, total_range_succ' n f, Nat.mod_self]
    have : total (List.range n) (fun x => f ((x + 1) % (n + 1))) = total (List.range n) (fun x => f (x + 1)) := by
      apply total_congr; intro x hx; rw [List.mem_range] at hx; rw [Nat.mod_eq_of_lt (by omega)]
    rw [this]; omega

theorem shift (L : Nat) : ∀ (a : Nat) (f : Nat → Int), total (List.range L) (fun x => f ((x + a) % L)) = total (List.range L) f
  | 0, f => by apply total_congr; intro x hx; rw [List.mem_range] at hx; rw [Nat.add_zero, Nat.mod_eq_of_lt hx]
  | a + 1, f => by
    rw [← shift L a f, ← shift_one L (fun x => f ((x + a) % L))]
    apply total_congr; intro x _
    rw [Nat.mod_add_mod]; congr 2; omega

theorem cell_shift (L a b : Nat) (f : Nat → Nat → Int) : cellSum L (fun x y => f ((x + a) % L) ((y + b) % L)) = cellSum L f := by
  unfold cellSum
  rw [← shift L a (fun x => total (List.range L) (f x))]
  apply total_congr; intro x _
  exact shift L b (fun y => f ((x + a) % L) y)

/-- Bring a pair of offsets to a normal form under translations and exchange of its ends. -/
def key (p q : Site) : Site × Site :=
  let a := min p.1 q.1; let b := min p.2.1 q.2.1
  let p' : Site := (p.1 - a, p.2.1 - b, p.2.2); let q' : Site := (q.1 - a, q.2.1 - b, q.2.2)
  if 100 * p'.1 + 10 * p'.2.1 + p'.2.2 ≤ 100 * q'.1 + 10 * q'.2.1 + q'.2.2 then (p', q') else (q', p')

def pairSum (L : Nat) (ψ : Cfg → Int) (k : Site × Site) : Int :=
  cellSum L (fun x y => corr (sites L) ψ (at' L k.1 x y) (at' L k.2 x y))

theorem pairSum_comm (L : Nat) (ψ : Cfg → Int) (p q : Site) : pairSum L ψ (p, q) = pairSum L ψ (q, p) := by
  simp only [pairSum, corr_comm (sites L) ψ (at' L p _ _)]

theorem at_shift (L : Nat) (p : Site) (a b x y : Nat) (ha : a ≤ p.1) (hb : b ≤ p.2.1) :
    at' L p x y = at' L (p.1 - a, p.2.1 - b, p.2.2) ((x + a) % L) ((y + b) % L) := by
  simp only [at', Nat.mod_add_mod]
  rw [show x + a + (p.1 - a) = x + p.1 by omega, show y + b + (p.2.1 - b) = y + p.2.1 by omega]

theorem pairSum_key (L : Nat) (ψ : Cfg → Int) (p q : Site) : pairSum L ψ (p, q) = pairSum L ψ (key p q) := by
  have h : pairSum L ψ (p, q) = pairSum L ψ ((p.1 - min p.1 q.1, p.2.1 - min p.2.1 q.2.1, p.2.2), (q.1 - min p.1 q.1, q.2.1 - min p.2.1 q.2.1, q.2.2)) := by
    unfold pairSum
    refine Eq.trans ?_ (cell_shift L (min p.1 q.1) (min p.2.1 q.2.1) (fun x y => corr (sites L) ψ
      (at' L (p.1 - min p.1 q.1, p.2.1 - min p.2.1 q.2.1, p.2.2) x y) (at' L (q.1 - min p.1 q.1, q.2.1 - min p.2.1 q.2.1, q.2.2) x y)))
    unfold cellSum
    apply total_congr; intro x _; apply total_congr; intro y _
    dsimp only
    rw [← at_shift L p _ _ x y (Nat.min_le_left _ _) (Nat.min_le_left _ _), ← at_shift L q _ _ x y (Nat.min_le_right _ _) (Nat.min_le_right _ _)]
  rw [h, key]
  simp only
  split
  · rfl
  · exact pairSum_comm L ψ _ _

theorem mod_inj {L d e x : Nat} (hd : d < L) (he : e < L) (h : (x + d) % L = (x + e) % L) : d = e := by
  have key : ∀ d < L, (x + d) % L = if x % L + d < L then x % L + d else x % L + d - L := by
    intro d hd
    have hx : x % L < L := Nat.mod_lt _ (by omega)
    rw [Nat.add_mod, Nat.mod_eq_of_lt hd]
    split
    · next h => exact Nat.mod_eq_of_lt h
    · next h => rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [key d hd, key e he] at h
  split at h <;> split at h <;> omega

theorem nodup_map {I J : Type} (g : I → J) : ∀ (xs : List I), xs.Nodup → (∀ a ∈ xs, ∀ b ∈ xs, g a = g b → a = b) → (xs.map g).Nodup
  | [], _, _ => by simp
  | x :: xs, h, hi => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map g xs h.2 (fun a ha b hb => hi a (by simp [ha]) b (by simp [hb]))⟩
    intro hm
    obtain ⟨b, hb, e⟩ := List.mem_map.mp hm
    exact h.1 (hi b (by simp [hb]) x (by simp) e ▸ hb)

/-! ## Collecting equal pair classes -/

def allPairs : List (Int × (Site × Site)) :=
  copies.flatMap (fun C => ws.map (fun w => (w.1, key (C.getD w.2.1 (0, 0, 0)) (C.getD w.2.2 (0, 0, 0)))))
def selfKeys : List (Site × Site) := [((0,0,0),(0,0,0)), ((0,0,1),(0,0,1)), ((0,0,2),(0,0,2))]
def rest : List (Site × Site) := ((allPairs.map (·.2)).eraseDups).filter (fun k => !(bonds ++ selfKeys).contains k)
def keys : List (Site × Site) := bonds ++ selfKeys ++ rest
def weight (k : Site × Site) : Int := total allPairs (fun t => if t.2 = k then t.1 else 0)

theorem keys_nodup : keys.Nodup := by decide +kernel
theorem keys_cover : ∀ t ∈ allPairs, t.2 ∈ keys := by
  have h : allPairs.all (fun t => keys.contains t.2) = true := by decide +kernel
  intro t ht
  exact List.contains_iff_mem.mp (List.all_eq_true.mp h t ht)
/-- Every bond of the lattice receives the same weight. -/
theorem weight_bonds : ∀ k ∈ bonds, weight k = 120000 := by decide +kernel
theorem weight_self : ∀ k ∈ selfKeys, weight k = -5256 := by decide +kernel
/-- All other pair classes cancel exactly. -/
theorem weight_rest : ∀ k ∈ rest, weight k = 0 := by decide +kernel

theorem collect (f : Site × Site → Int) : total allPairs (fun t => t.1 * f t.2) = total keys (fun k => weight k * f k) := by
  have h : ∀ k ∈ keys, weight k * f k = total allPairs (fun t => (if t.2 = k then t.1 else 0) * f k) := by
    intro k _; rw [weight, Int.mul_comm, ← total_mul]; exact total_congr (fun t _ => Int.mul_comm _ _)
  rw [total_congr h, total_comm]
  apply total_congr
  intro t ht
  exact (total_ite keys t.2 t.1 f keys_nodup (keys_cover t ht)).symm

theorem cellSum_const (L : Nat) (c : Int) : cellSum L (fun _ _ => c) = ((L * L : Nat) : Int) * c := by
  have h : ∀ (n : Nat) (c : Int), total (List.range n) (fun _ => c) = (n : Int) * c := by
    intro n c; induction n with
    | zero => simp
    | succ n ih => rw [total_range_succ, ih]; push_cast; rw [Int.add_mul]; omega
  unfold cellSum
  rw [h, h]; push_cast; rw [Int.mul_assoc]

theorem cellSum_total {I : Type} (L : Nat) (xs : List I) (f : I → Nat → Nat → Int) :
    cellSum L (fun x y => total xs (fun i => f i x y)) = total xs (fun i => cellSum L (f i)) := by
  unfold cellSum
  rw [← total_comm (List.range L) xs]
  exact total_congr (fun x _ => total_comm _ _ _)

theorem cellSum_mul (L : Nat) (c : Int) (f : Nat → Nat → Int) : cellSum L (fun x y => c * f x y) = c * cellSum L f := by
  simp only [cellSum, total_mul]

/-- The sum of all placed copies of the positive cluster operator is nonnegative. -/
theorem placed_nonneg (L : Nat) (hL : 3 ≤ L) (ψ : Cfg → Int) : 0 ≤ total allPairs (fun t => t.1 * pairSum L ψ t.2) := by
  rw [allPairs, total_flatMap]
  apply total_nonneg
  intro C hC
  obtain ⟨hlen, hnd, hof⟩ := index_ok C hC
  rw [total_map]
  have h1 : total ws (fun w => w.1 * pairSum L ψ (key (C.getD w.2.1 (0, 0, 0)) (C.getD w.2.2 (0, 0, 0)))) =
      cellSum L (fun x y => total ws (fun w => w.1 * corr (sites L) ψ (at' L (C.getD w.2.1 (0, 0, 0)) x y) (at' L (C.getD w.2.2 (0, 0, 0)) x y))) := by
    rw [cellSum_total]
    apply total_congr; intro w _
    rw [← pairSum_key, cellSum_mul]; rfl
  show 0 ≤ total ws (fun w => w.1 * pairSum L ψ (key (C.getD w.2.1 (0, 0, 0)) (C.getD w.2.2 (0, 0, 0))))
  rw [h1]
  unfold cellSum
  apply total_nonneg; intro x _; apply total_nonneg; intro y _
  have hlen' : (C.map (fun p => at' L p x y)).length = 7 := by simp [hlen]
  have h2 := cluster_nonneg (sites L) ψ (C.map (fun p => at' L p x y)) ws ?_ ?_ ?_ ?_
  · refine Int.le_trans h2 (Int.le_of_eq (total_congr ?_))
    intro w hw
    obtain ⟨hi, hj⟩ := word_ok w hw
    have hi' : w.2.1 < C.length := by omega
    have hj' : w.2.2 < C.length := by omega
    simp [List.getD, hi', hj']
  · intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    have := (hof p hp).2.2
    simp only [sites, List.mem_flatMap, List.mem_map, List.mem_range, at']
    exact ⟨_, Nat.mod_lt _ (by omega), _, Nat.mod_lt _ (by omega), _, this, rfl⟩
  · apply nodup_map _ _ hnd
    intro a ha b hb e
    have oa := hof a ha; have ob := hof b hb
    simp only [at', Prod.mk.injEq] at e
    have e1 := mod_inj (L := L) (by omega) (by omega) e.1
    have e2 := mod_inj (L := L) (by omega) (by omega) e.2.1
    exact Prod.ext e1 (Prod.ext e2 e.2.2)
  · rw [hlen']; exact word_ok
  · rw [hlen']; exact cert_ok

/-- **Kagome lower bound.** For every `L ≥ 3` and every integer wave function `ψ` on the `L × L` torus with `3 L²` spins,
`⟨ψ, H ψ⟩ ≥ -(4781/10000) · 3 L² · ⟨ψ, ψ⟩`. -/
theorem kagome_energy_bound (L : Nat) (hL : 3 ≤ L) (ψ : Cfg → Int) :
    4 * (-4781) * ((3 * (L * L) : Nat) : Int) * normSq L ψ ≤ 10000 * energy4 L ψ := by
  have h := placed_nonneg L hL ψ
  rw [collect (pairSum L ψ)] at h
  simp only [keys, total_append] at h
  rw [total_congr (g := fun k => 120000 * pairSum L ψ k) (fun k hk => by rw [weight_bonds k hk]),
    total_congr (xs := selfKeys) (g := fun k => -5256 * pairSum L ψ k) (fun k hk => by rw [weight_self k hk]),
    total_congr (xs := rest) (g := fun _ => 0) (fun k hk => by rw [weight_rest k hk]; simp), total_zero, total_mul, total_mul] at h
  have hs : ∀ k ∈ selfKeys, pairSum L ψ k = ((L * L : Nat) : Int) * normSq L ψ := by
    intro k hk
    have : k.1 = k.2 := by revert k; decide
    simp only [pairSum, this, corr_self, cellSum_const]
  rw [total_congr (xs := selfKeys) hs] at h
  have he : energy4 L ψ = 2 * total bonds (pairSum L ψ) - 6 * (((L * L : Nat) : Int) * normSq L ψ) := by
    unfold energy4
    rw [cellSum_total]
    have : ∀ b ∈ bonds, cellSum L (fun x y => 2 * corr (sites L) ψ (at' L b.1 x y) (at' L b.2 x y) - normSq L ψ) =
        2 * pairSum L ψ b + (-1) * (((L * L : Nat) : Int) * normSq L ψ) := by
      intro b _
      rw [← cellSum_const, pairSum, ← cellSum_mul, ← cellSum_mul]
      unfold cellSum
      rw [← total_add]; apply total_congr; intro x _
      rw [← total_add]; apply total_congr; intro y _
      dsimp only; omega
    rw [total_congr this, total_add, total_mul]
    simp only [bonds, total_cons, total_nil]; omega
  rw [he]
  have e3 : 4 * (-4781) * ((3 * (L * L) : Nat) : Int) * normSq L ψ = -57372 * (((L * L : Nat) : Int) * normSq L ψ) := by
    push_cast; grind
  rw [e3]
  simp only [selfKeys, total_cons, total_nil] at h
  omega

end Kagome
