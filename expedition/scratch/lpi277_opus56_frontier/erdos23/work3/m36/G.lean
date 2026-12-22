import T12
namespace Erdos23E2E
--BEGIN

theorem ite_t {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by
  split
  · rfl
  · contradiction
theorem ite_f {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬c) : (if c then a else b) = b := by
  split
  · contradiction
  · rfl

/-! ## Graph definitions used in the final statements

A graph on `N` vertices is a Boolean adjacency function on `Fin N`. -/

/-- A simple graph: no loops, and adjacency is symmetric. -/
def Simple (N : Nat) (adj : Fin N → Fin N → Bool) : Prop :=
  (∀ u, adj u u = false) ∧ ∀ u v, adj u v = adj v u

/-- No `K_3`. -/
def TriangleFree (N : Nat) (adj : Fin N → Fin N → Bool) : Prop :=
  ∀ a b c, ¬(adj a b = true ∧ adj b c = true ∧ adj c a = true)

/-- `(a, b, c, d, e)` is a labelled directed five-cycle: five distinct vertices, consecutive
ones adjacent, and `e` adjacent to `a`. -/
def isC5 (N : Nat) (adj : Fin N → Fin N → Bool) (a b c d e : Fin N) : Bool :=
  decide (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e) &&
    (adj a b && (adj b c && (adj c d && (adj d e && adj e a))))

/-- No `C_5` (as a subgraph, not necessarily induced). -/
def C5Free (N : Nat) (adj : Fin N → Fin N → Bool) : Prop :=
  ∀ a b c d e, isC5 N adj a b c d e = false

/-- The number of five-tuples of vertices satisfying `p`. -/
def count5 (N : Nat) (p : Fin N → Fin N → Fin N → Fin N → Fin N → Bool) : Nat :=
  ((List.finRange N).map fun a => ((List.finRange N).map fun b => ((List.finRange N).map fun c =>
    ((List.finRange N).map fun d => (List.finRange N).countP fun e => p a b c d e).sum).sum).sum).sum

/-- Labelled directed five-cycles. Every five-cycle subgraph is counted 10 times:
5 starting points times 2 directions. -/
def orderedC5 (N : Nat) (adj : Fin N → Fin N → Bool) : Nat := count5 N (isC5 N adj)

/-- Unordered five-cycles, that is, five-cycle subgraphs, each counted exactly once: the labelling
starts at the least vertex `a` and is directed so that the neighbour `b` of `a` that comes second
is smaller than the neighbour `e` that comes last. -/
def countC5 (N : Nat) (adj : Fin N → Fin N → Bool) : Nat :=
  count5 N fun a b c d e => isC5 N adj a b c d e &&
    decide (a.val < b.val ∧ a.val < c.val ∧ a.val < d.val ∧ a.val < e.val ∧ b.val < e.val)

/-- The balanced blow-up of the seven-cycle on `7 * m` vertices. The part of `u` is `u % 7`, each
part has `m` vertices, and two vertices are adjacent when their parts are consecutive modulo 7. -/
def c7Blowup (m : Nat) (u v : Fin (7 * m)) : Bool :=
  decide ((u.val % 7 + 1) % 7 = v.val % 7 ∨ (v.val % 7 + 1) % 7 = u.val % 7)

/-! ## Ordered against unordered counts -/

/-- Indicator of a Boolean. -/
def ind (b : Bool) : Int := if b then 1 else 0

theorem mono_cast (N : Nat) (adj : Fin N → Fin N → Bool) (S : Fin N → Bool) :
    (monoEdges N adj S : Int) = lsum (List.finRange N) fun u => lsum (List.finRange N) fun v =>
      ind (decide (u.val < v.val) && (adj u v && (S u == S v))) := sum_countP _ _ _

theorem ordered_cast (N : Nat) (adj : Fin N → Fin N → Bool) (S : Fin N → Bool) :
    (orderedMonoPairs N adj S : Int) = lsum (List.finRange N) fun u => lsum (List.finRange N) fun v =>
      ind (adj u v && (S u == S v)) := sum_countP _ _ _

/-- Each unordered monochromatic edge gives exactly two ordered pairs. -/
theorem orderedMonoPairs_eq (N : Nat) (adj : Fin N → Fin N → Bool) (hG : Simple N adj) (S : Fin N → Bool) :
    orderedMonoPairs N adj S = 2 * monoEdges N adj S := by
  have key : (orderedMonoPairs N adj S : Int) = monoEdges N adj S + monoEdges N adj S := by
    rw [ordered_cast, mono_cast]
    have h2 : (lsum (List.finRange N) fun u => lsum (List.finRange N) fun v =>
        ind (decide (u.val < v.val) && (adj u v && (S u == S v))))
        = lsum (List.finRange N) fun u => lsum (List.finRange N) fun v =>
          ind (decide (v.val < u.val) && (adj u v && (S u == S v))) := by
      rw [lsum_swap]
      apply lsum_ext; intro u; apply lsum_ext; intro v
      rw [hG.2 v u, Bool.beq_comm]
    conv => rhs; rhs; rw [h2]
    rw [← lsum_add]
    apply lsum_ext; intro u
    rw [← lsum_add]
    apply lsum_ext; intro v
    by_cases e : u = v
    · subst e; simp [hG.1, ind]
    · have e' : u.val ≠ v.val := fun h => e (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne e' with h | h
      · have h' : ¬ v.val < u.val := by omega
        simp [h, h', ind]
      · have h' : ¬ u.val < v.val := by omega
        have h'' : v.val < u.val := h
        simp [h', h'', ind]
  omega

theorem sum_cast {α : Type} (l : List α) (f : α → Nat) :
    (((l.map f).sum : Nat) : Int) = lsum l fun a => (f a : Int) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, lsum, Int.natCast_add, ih]

theorem count5_cast (N : Nat) (p : Fin N → Fin N → Fin N → Fin N → Fin N → Bool) :
    (count5 N p : Int) = S5 (List.finRange N) fun a b c d e => ind (p a b c d e) := by
  unfold count5 S5
  rw [sum_cast]; apply lsum_ext; intro a
  rw [sum_cast]; apply lsum_ext; intro b
  rw [sum_cast]; apply lsum_ext; intro c
  exact sum_countP _ _ _

theorem S5_rot {α : Type} (l : List α) (f : α → α → α → α → α → Int) :
    S5 l (fun a b c d e => f b c d e a) = S5 l f :=
  (S5_sw1 l fun a b c d e => f a c d e b).trans <| (S5_sw2 l fun a b c d e => f a b d e c).trans <|
    (S5_sw3 l fun a b c d e => f a b c e d).trans <| S5_sw4 l f

theorem S5_refl {α : Type} (l : List α) (f : α → α → α → α → α → Int) :
    S5 l (fun a b c d e => f a e d c b) = S5 l f :=
  (S5_sw2 l fun a b c d e => f a e d b c).trans <| (S5_sw3 l fun a b c d e => f a e c b d).trans <|
    (S5_sw2 l fun a b c d e => f a e b c d).trans <| (S5_sw4 l fun a b c d e => f a d b c e).trans <|
      (S5_sw3 l fun a b c d e => f a c b d e).trans <| S5_sw2 l f

/-- Exactly one of the ten labellings of a five-cycle is the canonical one. -/
theorem canon_unique (a b c d e : Nat) (h : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧
    c ≠ d ∧ c ≠ e ∧ d ≠ e) :
    let q : Nat → Nat → Nat → Nat → Nat → Int := fun a b c d e =>
      ind (decide (a < b ∧ a < c ∧ a < d ∧ a < e ∧ b < e))
    (q a b c d e + q b c d e a + q c d e a b + q d e a b c + q e a b c d)
      + (q a e d c b + q b a e d c + q c b a e d + q d c b a e + q e d c b a) = 1 := by
  simp only [ind, decide_eq_true_eq]
  have m : (a < b ∧ a < c ∧ a < d ∧ a < e) ∨ (b < a ∧ b < c ∧ b < d ∧ b < e) ∨
      (c < a ∧ c < b ∧ c < d ∧ c < e) ∨ (d < a ∧ d < b ∧ d < c ∧ d < e) ∨
      (e < a ∧ e < b ∧ e < c ∧ e < d) := by omega
  rcases m with m | m | m | m | m
  · rcases Nat.lt_or_gt_of_ne h.2.2.2.2.2.2.1 with n | n <;>
      simp [m, n, Nat.lt_asymm m.1, Nat.lt_asymm m.2.1, Nat.lt_asymm m.2.2.1, Nat.lt_asymm m.2.2.2, Nat.lt_asymm n]
  · rcases Nat.lt_or_gt_of_ne h.2.1 with n | n <;>
      simp [m, n, Nat.lt_asymm m.1, Nat.lt_asymm m.2.1, Nat.lt_asymm m.2.2.1, Nat.lt_asymm m.2.2.2, Nat.lt_asymm n]
  · rcases Nat.lt_or_gt_of_ne h.2.2.2.2.2.1 with n | n <;>
      simp [m, n, Nat.lt_asymm m.1, Nat.lt_asymm m.2.1, Nat.lt_asymm m.2.2.1, Nat.lt_asymm m.2.2.2, Nat.lt_asymm n]
  · rcases Nat.lt_or_gt_of_ne h.2.2.2.2.2.2.2.2.1 with n | n <;>
      simp [m, n, Nat.lt_asymm m.1, Nat.lt_asymm m.2.1, Nat.lt_asymm m.2.2.1, Nat.lt_asymm m.2.2.2, Nat.lt_asymm n]
  · rcases Nat.lt_or_gt_of_ne h.2.2.1 with n | n <;>
      simp [m, n, Nat.lt_asymm m.1, Nat.lt_asymm m.2.1, Nat.lt_asymm m.2.2.1, Nat.lt_asymm m.2.2.2, Nat.lt_asymm n]

theorem isC5_iff {N : Nat} {adj : Fin N → Fin N → Bool} {a b c d e : Fin N} :
    isC5 N adj a b c d e = true ↔
      (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e) ∧
        adj a b = true ∧ adj b c = true ∧ adj c d = true ∧ adj d e = true ∧ adj e a = true := by
  simp only [isC5, Bool.and_eq_true, decide_eq_true_eq]

theorem isC5_rot {N : Nat} {adj : Fin N → Fin N → Bool} (a b c d e : Fin N) :
    isC5 N adj b c d e a = isC5 N adj a b c d e := by
  rw [Bool.eq_iff_iff, isC5_iff, isC5_iff]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, k1, k2, k3, k4, k5⟩
    exact ⟨⟨h4.symm, h7.symm, h9.symm, h10.symm, h1, h2, h3, h5, h6, h8⟩, k5, k1, k2, k3, k4⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, k1, k2, k3, k4, k5⟩
    exact ⟨⟨h5, h6, h7, h1.symm, h8, h9, h2.symm, h10, h3.symm, h4.symm⟩, k2, k3, k4, k5, k1⟩

theorem isC5_refl {N : Nat} {adj : Fin N → Fin N → Bool} (hs : ∀ u v, adj u v = adj v u) (a b c d e : Fin N) :
    isC5 N adj a e d c b = isC5 N adj a b c d e := by
  rw [Bool.eq_iff_iff, isC5_iff, isC5_iff]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, k1, k2, k3, k4, k5⟩
    exact ⟨⟨h4, h3, h2, h1, h10.symm, h9.symm, h7.symm, h8.symm, h6.symm, h5.symm⟩,
      hs b a ▸ k5, hs c b ▸ k4, hs d c ▸ k3, hs e d ▸ k2, hs a e ▸ k1⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, k1, k2, k3, k4, k5⟩
    exact ⟨⟨h4, h3, h2, h1, h10.symm, h9.symm, h7.symm, h8.symm, h6.symm, h5.symm⟩,
      hs e a ▸ k5, hs d e ▸ k4, hs c d ▸ k3, hs b c ▸ k2, hs a b ▸ k1⟩

/-- The factor 10 between labelled directed five-cycles and five-cycle subgraphs. -/
theorem orderedC5_eq (N : Nat) (adj : Fin N → Fin N → Bool) (hG : Simple N adj) :
    orderedC5 N adj = 10 * countC5 N adj := by
  let f : Fin N → Fin N → Fin N → Fin N → Fin N → Int := fun a b c d e =>
    ind (isC5 N adj a b c d e &&
      decide (a.val < b.val ∧ a.val < c.val ∧ a.val < d.val ∧ a.val < e.val ∧ b.val < e.val))
  let l := List.finRange N
  let g : Fin N → Fin N → Fin N → Fin N → Fin N → Int := fun a b c d e => f a e d c b
  have hc : (countC5 N adj : Int) = S5 l f := count5_cast _ _
  have r1 := S5_rot l f
  have r2 := (S5_rot l fun a b c d e => f b c d e a).trans r1
  have r3 := (S5_rot l fun a b c d e => f c d e a b).trans r2
  have r4 := (S5_rot l fun a b c d e => f d e a b c).trans r3
  have s0 : S5 l g = S5 l f := S5_refl l f
  have s1 := (S5_rot l g).trans s0
  have s2 := (S5_rot l fun a b c d e => g b c d e a).trans s1
  have s3 := (S5_rot l fun a b c d e => g c d e a b).trans s2
  have s4 := (S5_rot l fun a b c d e => g d e a b c).trans s3
  have ho : (orderedC5 N adj : Int) = S5 l fun a b c d e =>
      (f a b c d e + (f b c d e a + (f c d e a b + (f d e a b c + f e a b c d))))
        + (g a b c d e + (g b c d e a + (g c d e a b + (g d e a b c + g e a b c d)))) := by
    unfold orderedC5
    rw [count5_cast]
    congr 1
    funext a b c d e
    have t1 := isC5_rot (adj := adj) a b c d e
    have t2 := (isC5_rot (adj := adj) b c d e a).trans t1
    have t3 := (isC5_rot (adj := adj) c d e a b).trans t2
    have t4 := (isC5_rot (adj := adj) d e a b c).trans t3
    have u0 := isC5_refl hG.2 a b c d e
    have u1 := (isC5_refl hG.2 b c d e a).trans t1
    have u2 := (isC5_refl hG.2 c d e a b).trans t2
    have u3 := (isC5_refl hG.2 d e a b c).trans t3
    have u4 := (isC5_refl hG.2 e a b c d).trans t4
    simp only [f, g, t1, t2, t3, t4, u0, u1, u2, u3, u4]
    by_cases h : isC5 N adj a b c d e = true
    · have hd := (isC5_iff.mp h).1
      simp only [ne_eq, ← Fin.val_inj] at hd
      have := canon_unique a.val b.val c.val d.val e.val hd
      simp only [h, Bool.true_and]
      simp only at this
      have i1 : ind true = 1 := rfl
      omega
    · have h' : isC5 N adj a b c d e = false := by simpa using h
      simp [h', ind]
  simp only [S5_add] at ho
  omega

/-! ## Rounding: from half-integral states to a genuine two-colouring -/

def upd {N : Nat} (s : Fin N → Nat) (v : Fin N) (k : Nat) : Fin N → Nat := fun x => if x = v then k else s x

def cost {N : Nat} (E : Fin N → Fin N → Nat) (s : Fin N → Nat) : Int :=
  lsum (List.finRange N) fun x => lsum (List.finRange N) fun y => ((E x y * qn (s x) (s y) : Nat) : Int)

/-- Vertices in state 1 can be moved one at a time to state 0 or 2 without raising the cost. -/
theorem round_step {N : Nat} (E : Fin N → Fin N → Nat) (hE : ∀ x, E x x = 0) (l : List (Fin N)) :
    ∀ s : Fin N → Nat, (∀ x, s x ≤ 2) → ∃ s' : Fin N → Nat, (∀ x, s' x ≤ 2) ∧
      (∀ x, x ∈ l → s' x ≠ 1) ∧ (∀ x, s x ≠ 1 → s' x ≠ 1) ∧ cost E s' ≤ cost E s := by
  induction l with
  | nil => intro s hs; exact ⟨s, hs, by simp, fun _ h => h, Int.le_refl _⟩
  | cons v l ih =>
    intro s hs
    have step : ∃ s1 : Fin N → Nat, (∀ x, s1 x ≤ 2) ∧ s1 v ≠ 1 ∧ (∀ x, s x ≠ 1 → s1 x ≠ 1) ∧
        cost E s1 ≤ cost E s := by
      by_cases hv : s v = 1
      · have havg : cost E (upd s v 0) + cost E (upd s v 2) = 2 * cost E s := by
          unfold cost
          rw [← lsum_add, ← lsum_mul]
          apply lsum_ext; intro x
          rw [← lsum_add, ← lsum_mul]
          apply lsum_ext; intro y
          have hx := hs x
          have hy := hs y
          have q : E x y * qn (upd s v 0 x) (upd s v 0 y) + E x y * qn (upd s v 2 x) (upd s v 2 y)
              = 2 * (E x y * qn (s x) (s y)) := by
            by_cases ex : x = v
            · by_cases ey : y = v
              · rw [ex, ey, hE]; simp
              · subst ex
                simp only [upd, ite_t, ite_f ey, hv, qn, Nat.add_eq, Nat.mul_eq, Nat.sub_eq, ← Nat.mul_add]
                rw [Nat.mul_left_comm]; congr 1; omega
            · by_cases ey : y = v
              · subst ey
                simp only [upd, ite_t, ite_f ex, hv, qn, Nat.add_eq, Nat.mul_eq, Nat.sub_eq, ← Nat.mul_add]
                rw [Nat.mul_left_comm]; congr 1; omega
              · simp only [upd, ite_f ex, ite_f ey]; omega
          omega
        by_cases hle : cost E (upd s v 0) ≤ cost E s
        · refine ⟨upd s v 0, ?_, ?_, ?_, hle⟩
          · intro x; have := hs x; unfold upd; split <;> omega
          · simp [upd]
          · intro x hx; unfold upd; split <;> omega
        · refine ⟨upd s v 2, ?_, ?_, ?_, by omega⟩
          · intro x; have := hs x; unfold upd; split <;> omega
          · simp [upd]
          · intro x hx; unfold upd; split <;> omega
      · exact ⟨s, hs, hv, fun _ h => h, Int.le_refl _⟩
    obtain ⟨s1, a1, a2, a3, a4⟩ := step
    obtain ⟨s2, b1, b2, b3, b4⟩ := ih s1 a1
    refine ⟨s2, b1, ?_, fun x hx => b3 x (a3 x hx), Int.le_trans b4 a4⟩
    intro x hx
    rcases List.mem_cons.mp hx with e | e
    · rw [e]; exact b3 v a2
    · exact b2 x e

/-- If every two-colouring has more than `N ^ 2 / kap` monochromatic edges, then every rooted cut is costly. -/
theorem costly_of {N : Nat} {adj : Fin N → Fin N → Bool} (hG : Simple N adj) {C : Fin N → Fin N → Nat}
    (hC : ∀ x y, C x y % 2 = if adj x y then 1 else 0) {kap : Nat}
    (h : ∀ S : Fin N → Bool, N * N + 1 ≤ kap * monoEdges N adj S) : Costly (List.finRange N) C kap := by
  intro s hs
  obtain ⟨s', a1, a2, _, a4⟩ := round_step (fun x y => C x y % 2)
    (fun x => by simp only [hC, hG.1]; simp) (List.finRange N) s hs
  have hk := h fun x => s' x == 2
  have ho := orderedMonoPairs_eq N adj hG fun x => s' x == 2
  have e : cost (fun x y => C x y % 2) s' = 4 * (orderedMonoPairs N adj (fun x => s' x == 2) : Int) := by
    rw [ordered_cast]
    unfold cost
    rw [← lsum_mul]
    apply lsum_ext; intro x
    rw [← lsum_mul]
    apply lsum_ext; intro y
    have x1 := a1 x; have x2 := a2 x (List.mem_finRange x)
    have y1 := a1 y; have y2 := a2 y (List.mem_finRange y)
    have hx : s' x = 0 ∨ s' x = 2 := by omega
    have hy : s' y = 0 ∨ s' y = 2 := by omega
    simp only [hC]
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] <;>
      cases adj x y <;> simp [qn, ind]
  have h1 : 8 * ((N * N : Nat) : Int) + 8 ≤ kap * cost (fun x y => C x y % 2) s' := by
    rw [e, ho]
    have h2 : ((N * N + 1 : Nat) : Int) ≤ ((kap * monoEdges N adj (fun x => s' x == 2) : Nat) : Int) :=
      Int.ofNat_le.mpr hk
    rw [Int.natCast_add, Int.natCast_mul kap] at h2
    have e3 : (kap : Int) * (4 * ((2 * monoEdges N adj (fun x => s' x == 2) : Nat) : Int))
        = 8 * (kap * (monoEdges N adj (fun x => s' x == 2) : Int)) := by
      rw [Int.natCast_mul]; grind
    rw [e3]; omega
  have h3 := Int.mul_le_mul_of_nonneg_left a4 (Int.natCast_nonneg kap)
  rw [List.length_finRange, ← Int.natCast_mul]
  have h4 : (kap : Int) * cost (fun x y => C x y % 2) s = kap * lsum (List.finRange N) fun x =>
    lsum (List.finRange N) fun y => ((C x y % 2 * qn (s x) (s y) : Nat) : Int) := rfl
  omega

/-! ## The colouring of pairs attached to a graph -/

/-- Colour 1: an edge. Colour 2: not an edge, but equal or with a common neighbour. Colour 0: the rest. -/
def col {N : Nat} (adj : Fin N → Fin N → Bool) (x y : Fin N) : Nat :=
  if adj x y = true then 1
  else if x = y ∨ ((List.finRange N).any fun z => adj x z && adj y z) = true then 2 else 0

section Colour
variable {N : Nat} {adj : Fin N → Fin N → Bool}

theorem col_le (x y : Fin N) : col adj x y ≤ 2 := by
  unfold col; split
  · omega
  · split <;> omega

theorem col_mod (x y : Fin N) : col adj x y % 2 = if adj x y then 1 else 0 := by
  unfold col; split
  · rfl
  · split <;> rfl

theorem col_one {x y : Fin N} (h : col adj x y = 1) : adj x y = true := by
  unfold col at h; split at h
  · assumption
  · split at h <;> omega

theorem col_two {x y : Fin N} (h : col adj x y = 2) : x = y ∨ ∃ z, adj x z = true ∧ adj y z = true := by
  unfold col at h; split at h
  · omega
  · split at h
    · rename_i k
      rcases k with k | k
      · exact Or.inl k
      · obtain ⟨z, _, hz⟩ := List.any_eq_true.mp k
        exact Or.inr ⟨z, (Bool.and_eq_true _ _).mp hz⟩
    · omega

theorem col_common {x y z : Fin N} (h1 : adj x z = true) (h2 : adj y z = true) (h3 : ¬ adj x y = true) :
    col adj x y = 2 := by
  unfold col
  rw [ite_f h3, ite_t]
  exact Or.inr (List.any_eq_true.mpr ⟨z, List.mem_finRange z, by rw [h1, h2]; rfl⟩)

theorem col_symm (hG : Simple N adj) (x y : Fin N) : col adj x y = col adj y x := by
  unfold col
  rw [hG.2 x y]
  have e2 : (fun z => adj x z && adj y z) = fun z => adj y z && adj x z := by
    funext z; exact Bool.and_comm _ _
  rw [e2]
  by_cases h : x = y
  · subst h; rfl
  · have h' : ¬ y = x := fun k => h k.symm
    simp only [h, h', false_or]

theorem col_diag (hG : Simple N adj) (x : Fin N) : col adj x x = 2 := by
  unfold col
  rw [ite_f (by rw [hG.1]; exact Bool.false_ne_true), ite_t (Or.inl rfl)]

/-- Two edges at a common vertex force colour 2 on the third pair. -/
theorem col_cherry (hG : Simple N adj) (hT : TriangleFree N adj) {x y z : Fin N}
    (h1 : col adj x y = 1) (h2 : col adj x z = 1) : col adj y z = 2 := by
  have a1 := col_one h1
  have a2 := col_one h2
  exact col_common (z := x) (by rw [hG.2]; exact a1) (by rw [hG.2]; exact a2)
    fun h => hT x y z ⟨a1, h, by rw [hG.2]; exact a2⟩

/-- In a triangle-free graph the five vertices of a closed 5-walk are distinct. -/
theorem walk_isC5 (hG : Simple N adj) (hT : TriangleFree N adj) {a b c d e : Fin N}
    (h1 : adj a b = true) (h2 : adj b c = true) (h3 : adj c d = true) (h4 : adj d e = true)
    (h5 : adj e a = true) : isC5 N adj a b c d e = true := by
  have ne : ∀ {u v}, adj u v = true → u ≠ v := fun {u v} h e => by
    rw [e, hG.1] at h; exact Bool.false_ne_true h
  rw [isC5_iff]
  refine ⟨⟨ne h1, ?_, ?_, (ne h5).symm, ne h2, ?_, ?_, ne h3, ?_, ne h4⟩, h1, h2, h3, h4, h5⟩ <;> intro q <;>
    subst q
  · exact hT _ _ _ ⟨h3, h4, h5⟩
  · exact hT _ _ _ ⟨h1, h2, h3⟩
  · exact hT _ _ _ ⟨h4, h5, h1⟩
  · exact hT _ _ _ ⟨h2, h3, h4⟩
  · exact hT _ _ _ ⟨h5, h1, h2⟩

/-- Without triangles and five-cycles, an edge never sees two pairs of colour 2. -/
theorem col_no122 (hG : Simple N adj) (hT : TriangleFree N adj) (h5 : C5Free N adj) {x y z : Fin N}
    (h1 : col adj x y = 1) (h2 : col adj x z = 2) (h3 : col adj y z = 2) : False := by
  rcases col_two h2 with e | ⟨u, u1, u2⟩
  · rw [← e, col_symm hG, h1] at h3; omega
  · rcases col_two h3 with e | ⟨w, w1, w2⟩
    · rw [← e, h1] at h2; omega
    · have := walk_isC5 hG hT (a := x) (b := u) (c := z) (d := w) (e := y) u1
        (by rw [hG.2]; exact u2) w2 (by rw [hG.2]; exact w1) (by rw [hG.2]; exact col_one h1)
      rw [h5] at this; exact Bool.false_ne_true this

end Colour

/-- The combined row, summed over all five-tuples, is nonnegative; also a lower bound by any
one root triple. -/
theorem row_total {T : Tables} {kap : Nat} {blocks : List Blk} {one : Blk}
    (hB : ∀ B, B ∈ blocks → blkOk T kap B = true) (hr0 : restOk T blocks = true) (h1 : oneOk T one = true)
    {N : Nat} {C : Fin N → Fin N → Nat} (hC : ∀ x y, C x y ≤ 2) (H : Costly (List.finRange N) C kap)
    (v : Fin N) :
    (lsum (List.finRange N) fun x => lsum (List.finRange N) fun y => (hr T (c3 (C v v) (C v v) (C v v))
      (c3 (C x v) (C x v) (C x v)) (c3 (C y v) (C y v) (C y v)) (Nat.mod (C x y) 2) : Int) - OFF)
    ≤ S5 (List.finRange N) (toI (hrow T C)) - ((N ^ 5 : Nat) : Int) * (2 * OFF) := by
  let l := List.finRange N
  let R : Fin N → Fin N → Fin N → Int := fun a b c => lsum l fun x => lsum l fun y =>
    (hr T (c3 (C a b) (C a c) (C b c)) (c3 (C x a) (C x b) (C x c)) (c3 (C y a) (C y b) (C y c))
      (Nat.mod (C x y) 2) : Int) - OFF
  let O : Fin N → Fin N → Fin N → Int := fun a b c => lsum l fun x => lsum l fun y =>
    (ho T (c3 (C a b) (C a c) (C b c)) (c3 (C a x) (C a y) (C x y)) : Int) - OFF
  have hR : ∀ a b c, 0 ≤ R a b c := fun a b c => rooted_nonneg hB hr0 hC H a b c
  have e : S5 l (toI (hrow T C)) = (lsum l fun a => lsum l fun b => lsum l fun c => R a b c)
      + ((lsum l fun a => lsum l fun b => lsum l fun c => O a b c) + ((N ^ 5 : Nat) : Int) * (2 * OFF)) := by
    have k := S5_const l (2 * (OFF : Int))
    rw [List.length_finRange] at k
    rw [← k]
    have k2 := S5_add l (fun a b c x y => (hr T (c3 (C a b) (C a c) (C b c)) (c3 (C x a) (C x b) (C x c))
      (c3 (C y a) (C y b) (C y c)) (Nat.mod (C x y) 2) : Int) - OFF) (fun a b c x y =>
      ((ho T (c3 (C a b) (C a c) (C b c)) (c3 (C a x) (C a y) (C x y)) : Int) - OFF) + 2 * OFF)
    rw [S5_add l (fun a b c x y =>
      ((ho T (c3 (C a b) (C a c) (C b c)) (c3 (C a x) (C a y) (C x y)) : Int) - OFF))] at k2
    refine Eq.trans ?_ k2
    congr 1
    funext a b c x y
    simp only [toI, hrow, Nat.add_eq, Int.natCast_add]
    omega
  have hO : 0 ≤ lsum l fun a => lsum l fun b => lsum l fun c => O a b c :=
    lsum_nonneg _ _ fun a => one_nonneg h1 hC a
  have m := List.mem_finRange v
  have p1 : R v v v ≤ lsum l fun c => R v v c := lsum_ge_mem l (fun c => R v v c) (fun c => hR v v c) v m
  have p2 : (lsum l fun c => R v v c) ≤ lsum l fun b => lsum l fun c => R v b c := lsum_ge_mem l (fun b => lsum l fun c => R v b c) (fun b => lsum_nonneg _ _ fun c => hR v b c) v m
  have p3 : (lsum l fun b => lsum l fun c => R v b c) ≤ lsum l fun a => lsum l fun b => lsum l fun c => R a b c :=
    lsum_ge_mem l (fun a => lsum l fun b => lsum l fun c => R a b c)
    (fun a => lsum_nonneg _ _ fun b => lsum_nonneg _ _ fun c => hR a b c) v m
  have q : R v v v ≤ S5 l (toI (hrow T C)) - ((N ^ 5 : Nat) : Int) * (2 * OFF) := by
    rw [e]; omega
  exact q
--END
end Erdos23E2E
