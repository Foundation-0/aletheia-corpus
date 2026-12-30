import Init
set_option autoImplicit false
open Std Lean.Grind

/-!
# K-10 · Landau Tier-1: rational-knot concave segments and kernel-checked moment caps

For `P(θ) = Σ_{k ≤ N} a_k cos kθ ≥ 0` with `a_k ≥ 0`, `r = a₁/a₀ = x²`, Landau's
`S = Σ_{k ≥ 1} a_k` is bounded below by every dual line `S ≥ (1 - M₁) a₁ - M₀ a₀` coming
from a nonnegative measure with cosine moments `M_k ≤ 1` (`k ≥ 2`). The eight META-01
measures are Fejér-smoothed atomic measures (atoms `X/2^50`, weights `w/C`, bandwidth `d`).

* **Caps (kernel).** `h_k Σ w S_k(X) ≤ C h₀ 2^{50k}` for every `2 ≤ k ≤ d` (up to `d = 540`),
  with the integer recurrence `S_{k+2} = 2X S_{k+1} - 2^{100} S_k` (`scheb_eq` identifies it
  with `2^{50k} T_k(X/2^50)`).
* **Envelope (kernel + algebra).** Nine concave quadratics `P₂x² + P₁x + P₀` (`P₂ ≤ 0`) are
  nonnegative at both rational endpoints of consecutive `x`-segments covering `[1, √2]`;
  the homogeneous Lagrange identity (`seg_good`) extends this to the whole segment.
* **Conclusion.** `10^11 S ≥ 3448812211044 a₀ (x - 1)²`, i.e. `S/Δ ≥ 34.48812211044`
  where `Δ = (√a₁ - √a₀)²`, in every ordered commutative ring, given the pairing
  inequalities `∫ P dμ ≥ 0` (the only analytic input, stated as hypotheses).
-/
namespace CoreCertV2.Landau

/-! ## Chebyshev bridge -/
section Cheb
variable {R : Type} [CommRing R]

/-- Chebyshev polynomials `T₀ = 1, T₁ = x, T_{k+2} = 2x T_{k+1} - T_k`. -/
def cheb (x : R) : Nat → R
  | 0 => 1
  | 1 => x
  | k + 2 => 2 * x * cheb x (k + 1) - cheb x k

/-- Scaled recurrence `S₀ = 1, S₁ = X, S_{k+2} = 2X S_{k+1} - s² S_k`. -/
def scheb (X s : R) : Nat → R
  | 0 => 1
  | 1 => X
  | k + 2 => 2 * X * scheb X s (k + 1) - s ^ 2 * scheb X s k

/-- **Bridge.** `S_k(s x) = s^k T_k(x)`: with `s = 2^50` the kernel's integer recurrence is
`2^{50k} T_k(X / 2^50)`. -/
theorem scheb_eq (x s : R) : ∀ k, scheb (s * x) s k = s ^ k * cheb x k
  | 0 => by simp only [scheb, cheb, Semiring.pow_zero]; grind
  | 1 => by
    have e : s ^ 1 = s := by rw [Semiring.pow_succ, Semiring.pow_zero]; grind
    simp only [scheb, cheb, e]
  | k + 2 => by
    have e1 : s ^ (k + 1) = s ^ k * s := Semiring.pow_succ s k
    have e2 : s ^ (k + 2) = s ^ k * s * s := by rw [← e1]; exact Semiring.pow_succ s (k + 1)
    simp only [scheb, cheb]
    rw [scheb_eq x s (k + 1), scheb_eq x s k, e1, e2]
    grind
end Cheb

/-! ## Kernel-evaluated integer data -/
def two50 : Int := 1125899906842624
def two100 : Int := 1267650600228229401496703205376

theorem two50_sq : two50 * two50 = two100 := by decide

/-- `[a, b, …]` continued by `S_{k+2} = 2X S_{k+1} - 2^{100} S_k` (length `n + 1`). -/
def chebW (X : Int) : Nat → Int → Int → List Int
  | 0, a, _ => [a]
  | n + 1, a, b => a :: chebW X n b (2 * X * b - two100 * a)

def addV : List Int → List Int → List Int
  | a :: p, b :: q => (a + b) :: addV p q
  | [], q => q
  | a :: p, [] => a :: p

/-- `[Σ w S₀(X), …, Σ w S_d(X)]` over the atoms `(X, w)`. -/
def momList (d : Nat) : List (Int × Int) → List Int
  | [] => []
  | (X, w) :: rest => addV (chebW X d w (w * X)) (momList d rest)

/-- Fejér-type multipliers `u_j = ((j+1)(d+1-j))²`, `h_k = Σ_j u_j u_{j+k}`. -/
def uF (d j : Nat) : Nat := ((j + 1) * (d + 1 - j)) ^ 2
def hF (d k : Nat) : Nat := ((List.range (d + 1 - k)).map fun j => uF d j * uF d (j + k)).sum

/-- Cap numerators `h_k Σ w S_k(X)` and denominators `C h₀ 2^{50k}` for `k = 2..d`. -/
def capNs (d : Nat) (atoms : List (Int × Int)) : List Int :=
  (((momList d atoms).zip (List.range (d + 1))).map fun p => (hF d p.2 : Int) * p.1).drop 2
def capCs (d : Nat) (C : Int) : List Int :=
  ((List.range (d + 1)).map fun k => C * (hF d 0 : Int) * ((2 ^ (50 * k) : Nat) : Int)).drop 2

def capOK : List Int → List Int → Bool
  | n :: ns, c :: cs => decide (n ≤ c) && decide (0 < c) && capOK ns cs
  | [], [] => true
  | _, _ => false

/-! ## Semantics of the integer recurrence -/
section Spec
attribute [local instance] Semiring.natCast Ring.intCast

theorem chebW_spec (X w : Int) : ∀ (n j : Nat),
    chebW X n (w * scheb X two50 j) (w * scheb X two50 (j + 1)) =
      (List.range (n + 1)).map fun i => w * scheb X two50 (j + i)
  | 0, _ => rfl
  | n + 1, j => by
    have step : 2 * X * (w * scheb X two50 (j + 1)) - two100 * (w * scheb X two50 j) =
        w * scheb X two50 (j + 1 + 1) := by
      show _ = w * (2 * X * scheb X two50 (j + 1) - two50 ^ 2 * scheb X two50 j)
      rw [← two50_sq]; grind
    show w * scheb X two50 j :: chebW X n (w * scheb X two50 (j + 1))
        (2 * X * (w * scheb X two50 (j + 1)) - two100 * (w * scheb X two50 j)) = _
    rw [step, chebW_spec X w n (j + 1), List.range_succ_eq_map (n := n + 1), List.map_cons,
      List.map_map, List.cons.injEq]
    refine ⟨rfl, ?_⟩
    apply List.map_congr_left
    intro i _
    show w * scheb X two50 (j + 1 + i) = w * scheb X two50 (j + (i + 1))
    rw [show j + 1 + i = j + (i + 1) by omega]
end Spec

/-! ## Caps imply `M_k ≤ 1`; the dual line -/
section Line
variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]
attribute [local instance] Semiring.natCast Ring.intCast

theorem intCast_le {a b : Int} (h : a ≤ b) : (a : R) ≤ (b : R) := by
  have := OrderedRing.nonneg_intCast_of_nonneg (R := R) (b - a) (by omega)
  rw [Ring.intCast_sub] at this
  grind

/-- Scaled moments: `c_k M_k = n_k` for every listed `k`. -/
def Scaled : List Int → List Int → List R → Prop
  | c :: cs, n :: ns, M :: Ms => (c : R) * M = (n : R) ∧ Scaled cs ns Ms
  | [], [], [] => True
  | _, _, _ => False

theorem caps_le_one : ∀ (ns cs : List Int) (Ms : List R), capOK ns cs = true →
    Scaled cs ns Ms → ∀ M ∈ Ms, M ≤ 1
  | n :: ns, c :: cs, M :: Ms, h, ⟨hM, hs⟩, M', hM' => by
    simp only [capOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hnc, hc⟩, hrest⟩ := h
    rcases List.mem_cons.mp hM' with rfl | hm
    · have hcR := OrderedRing.pos_intCast_of_pos (R := R) c hc
      have hle := intCast_le (R := R) hnc
      apply LinearOrder.le_of_not_lt
      intro hlt
      have hp := OrderedRing.mul_pos hcR (OrderedAdd.sub_pos_iff.mpr hlt)
      grind
    · exact caps_le_one ns cs Ms hrest hs M' hm
  | [], [], [], _, _, M', hM' => by simp at hM'
  | [], [], _ :: _, _, hs, _, _ => by simp [Scaled] at hs
  | [], _ :: _, _, h, _, _, _ => by simp [capOK] at h
  | _ :: _, [], _, h, _, _, _ => by simp [capOK] at h
  | _ :: _, _ :: _, [], _, hs, _, _ => by simp [Scaled] at hs

def dot : List R → List R → R
  | a :: as, M :: Ms => a * M + dot as Ms
  | _, _ => 0
def lsum : List R → R
  | [] => 0
  | a :: as => a + lsum as

theorem lsum_nonneg : ∀ as : List R, (∀ a ∈ as, 0 ≤ a) → 0 ≤ lsum as
  | [], _ => by simp only [lsum]; exact Std.le_refl _
  | a :: as, h => by
    have h1 := h a (by simp)
    have h2 := lsum_nonneg as (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [lsum]; grind

/-- Pairing against caps `M_k ≤ 1` costs at most the coefficient sum (absent `M_k` are `0`). -/
theorem dot_le : ∀ (as Ms : List R), (∀ a ∈ as, 0 ≤ a) → (∀ M ∈ Ms, M ≤ 1) → dot as Ms ≤ lsum as
  | a :: as, M :: Ms, ha, hM => by
    have h1 := ha a (by simp)
    have h2 := hM M (by simp)
    have ih := dot_le as Ms (fun b hb => ha b (List.mem_cons_of_mem _ hb))
      (fun N hN => hM N (List.mem_cons_of_mem _ hN))
    have hp := OrderedRing.mul_nonneg h1 (OrderedAdd.sub_nonneg_iff.mpr h2)
    simp only [dot, lsum]; grind
  | [], _, _, _ => by show (0 : R) ≤ 0; exact Std.le_refl _
  | a :: as, [], ha, _ => by
    have := lsum_nonneg (a :: as) ha
    show (0 : R) ≤ lsum (a :: as); exact this

/-- A dual line from one smoothed atomic measure. -/
structure LineCert where
  d : Nat
  C : Int
  atoms : List (Int × Int)

def LineCert.sw (ℓ : LineCert) : Int := (ℓ.atoms.map fun p => p.2).sum
def LineCert.swx (ℓ : LineCert) : Int := (ℓ.atoms.map fun p => p.2 * p.1).sum
def LineCert.h0 (ℓ : LineCert) : Int := (hF ℓ.d 0 : Int)
def LineCert.h1 (ℓ : LineCert) : Int := (hF ℓ.d 1 : Int)
/-- `α = 1 - M₁ = A / D`, `β = -M₀ = B / D`. -/
def LineCert.D (ℓ : LineCert) : Int := ℓ.C * ℓ.h0 * two50
def LineCert.A (ℓ : LineCert) : Int := ℓ.D - ℓ.h1 * ℓ.swx
def LineCert.B (ℓ : LineCert) : Int := -(ℓ.h0 * two50 * ℓ.sw)

/-- **The analytic hypothesis.** `μ` has total mass `M₀ = Σw / C`, first moment
`M₁ = h₁ Σ w X / (C h₀ 2^50)`, higher moments `M_k = h_k Σ w S_k(X) / (C h₀ 2^{50k})`
(`k ≤ d`, zero beyond), and `∫ P dμ ≥ 0`. -/
def Pairing (ℓ : LineCert) (a0 a1 : R) (as : List R) : Prop :=
  ∃ M0 M1 : R, ∃ Ms : List R,
    (ℓ.C : R) * M0 = (ℓ.sw : R) ∧ (ℓ.D : R) * M1 = (ℓ.h1 * ℓ.swx : Int) ∧
    Scaled (capCs ℓ.d ℓ.C) (capNs ℓ.d ℓ.atoms) Ms ∧ 0 ≤ a0 * M0 + a1 * M1 + dot as Ms

/-- **Dual line.** Kernel caps + pairing give `D S ≥ A a₁ + B a₀` with `S = a₁ + Σ_{k≥2} a_k`. -/
theorem line_bound (ℓ : LineCert) (hcap : capOK (capNs ℓ.d ℓ.atoms) (capCs ℓ.d ℓ.C) = true)
    (hD : 0 < ℓ.D) (a0 a1 : R) (as : List R) (has : ∀ a ∈ as, 0 ≤ a)
    (hp : Pairing ℓ a0 a1 as) :
    (ℓ.A : R) * a1 + (ℓ.B : R) * a0 ≤ (ℓ.D : R) * (a1 + lsum as) := by
  obtain ⟨M0, M1, Ms, h0, h1, hs, hpair⟩ := hp
  have hcapM := caps_le_one _ _ Ms hcap hs
  have hdot := dot_le as Ms has hcapM
  have hDR := OrderedRing.pos_intCast_of_pos (R := R) _ hD
  have key : 0 ≤ (ℓ.D : R) * (a0 * M0 + a1 * M1 + lsum as) :=
    OrderedRing.mul_nonneg (Std.le_of_lt hDR) (by grind)
  have eD : (ℓ.D : R) = (ℓ.C : R) * ((ℓ.h0 * two50 : Int) : R) := by
    simp only [LineCert.D, Ring.intCast_mul]; grind
  have eA : (ℓ.A : R) = (ℓ.D : R) - ((ℓ.h1 * ℓ.swx : Int) : R) := by
    simp only [LineCert.A, Ring.intCast_sub]
  have eB : (ℓ.B : R) = -(((ℓ.h0 * two50 : Int) : R) * (ℓ.sw : R)) := by
    simp only [LineCert.B, Ring.intCast_neg, Ring.intCast_mul]
  have e0 : (ℓ.D : R) * (a0 * M0) = a0 * (((ℓ.h0 * two50 : Int) : R) * (ℓ.sw : R)) := by
    rw [eD, ← h0]; grind
  have e1 : (ℓ.D : R) * (a1 * M1) = a1 * ((ℓ.h1 * ℓ.swx : Int) : R) := by
    rw [← h1]; grind
  rw [eA, eB]
  grind

/-! ## Concave segments with rational endpoints -/
def LN : Int := 3448812211044
def LD : Int := 100000000000

/-- A segment `[nu/mu, nv/mv]` carrying the line `(A, B, D)`. -/
structure Seg where
  A : Int
  B : Int
  D : Int
  nu : Int
  mu : Int
  nv : Int
  mv : Int

/-- `Q(x) = D·LD·(α x² + β) - D·LN·(x-1)² = P₂ x² + P₁ x + P₀`. -/
def Seg.P2 (s : Seg) : Int := s.A * LD - LN * s.D
def Seg.P1 (s : Seg) : Int := 2 * LN * s.D
def Seg.P0 (s : Seg) : Int := s.B * LD - LN * s.D

def Seg.ok (s : Seg) : Bool :=
  decide (s.P2 ≤ 0) && decide (0 < s.D) && decide (0 < s.mu) && decide (0 < s.mv) &&
  decide (s.nu * s.mv < s.nv * s.mu) &&
  decide (0 ≤ s.P2 * s.nu * s.nu + s.P1 * s.nu * s.mu + s.P0 * s.mu * s.mu) &&
  decide (0 ≤ s.P2 * s.nv * s.nv + s.P1 * s.nv * s.mv + s.P0 * s.mv * s.mv)

/-- **Homogeneous concave-segment lemma.** With `s = mu x - nu ≥ 0`, `t = nv - mv x ≥ 0`,
`δ = nv mu - nu mv`: `mu mv δ Q(x) = mv t Q̂(nu,mu) + mu s Q̂(nv,mv) - δ P₂ s t ≥ 0`. -/
theorem seg_quad (P2 P1 P0 nu mu nv mv x : R) (h2 : P2 ≤ 0) (hmu : 0 < mu) (hmv : 0 < mv)
    (hδ : nu * mv < nv * mu) (hu : 0 ≤ P2 * nu * nu + P1 * nu * mu + P0 * mu * mu)
    (hv : 0 ≤ P2 * nv * nv + P1 * nv * mv + P0 * mv * mv)
    (hlo : nu ≤ mu * x) (hhi : mv * x ≤ nv) : 0 ≤ P2 * x ^ 2 + P1 * x + P0 := by
  have hs : 0 ≤ mu * x - nu := OrderedAdd.sub_nonneg_iff.mpr hlo
  have ht : 0 ≤ nv - mv * x := OrderedAdd.sub_nonneg_iff.mpr hhi
  have hd : 0 < nv * mu - nu * mv := OrderedAdd.sub_pos_iff.mpr hδ
  have id : mu * mv * (nv * mu - nu * mv) * (P2 * x ^ 2 + P1 * x + P0) =
      mv * (nv - mv * x) * (P2 * nu * nu + P1 * nu * mu + P0 * mu * mu) +
      mu * (mu * x - nu) * (P2 * nv * nv + P1 * nv * mv + P0 * mv * mv) +
      (nv * mu - nu * mv) * (-P2) * ((mu * x - nu) * (nv - mv * x)) := by grind
  have t1 := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (Std.le_of_lt hmv) ht) hu
  have t2 := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (Std.le_of_lt hmu) hs) hv
  have t3 := OrderedRing.mul_nonneg
    (OrderedRing.mul_nonneg (Std.le_of_lt hd) (show 0 ≤ -P2 by grind)) (OrderedRing.mul_nonneg hs ht)
  have hc : 0 < mu * mv * (nv * mu - nu * mv) := OrderedRing.mul_pos (OrderedRing.mul_pos hmu hmv) hd
  apply LinearOrder.le_of_not_lt
  intro hneg
  have hq := OrderedRing.mul_pos hc (show 0 < -(P2 * x ^ 2 + P1 * x + P0) by grind)
  grind

theorem seg_good (s : Seg) (hs : s.ok = true) (x : R)
    (hlo : (s.nu : R) ≤ (s.mu : R) * x) (hhi : (s.mv : R) * x ≤ (s.nv : R)) :
    (LN : R) * (s.D : R) * (x - 1) ^ 2 ≤ (LD : R) * ((s.A : R) * x ^ 2 + (s.B : R)) := by
  simp only [Seg.ok, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨h2, -⟩, hmu⟩, hmv⟩, hδ⟩, hu⟩, hv⟩ := hs
  have cast2 : ∀ a b : Int, ((a * b : Int) : R) = (a : R) * (b : R) := Ring.intCast_mul
  have q := seg_quad (s.P2 : R) (s.P1 : R) (s.P0 : R) (s.nu : R) (s.mu : R) (s.nv : R) (s.mv : R) x
    (by have := intCast_le (R := R) h2; rw [Ring.intCast_zero] at this; exact this)
    (by have := OrderedRing.pos_intCast_of_pos (R := R) _ hmu; exact this)
    (by have := OrderedRing.pos_intCast_of_pos (R := R) _ hmv; exact this)
    (by have := OrderedRing.pos_intCast_of_pos (R := R) _
          (show 0 < s.nv * s.mu - s.nu * s.mv by omega)
        rw [Ring.intCast_sub, cast2, cast2] at this; grind)
    (by have := intCast_le (R := R) hu; simp only [Ring.intCast_zero, Ring.intCast_add, cast2] at this; exact this)
    (by have := intCast_le (R := R) hv; simp only [Ring.intCast_zero, Ring.intCast_add, cast2] at this; exact this)
    hlo hhi
  simp only [Seg.P2, Seg.P1, Seg.P0, Ring.intCast_sub, cast2] at q
  have e2 : ((2 : Int) : R) = 2 := Ring.intCast_ofNat 2
  rw [e2] at q
  grind

/-- The last knot of a segment chain. -/
def lastHi : Seg → List Seg → Int × Int
  | s, [] => (s.nv, s.mv)
  | _, t :: r => lastHi t r

def chainOK : Seg → List Seg → Bool
  | s, [] => s.ok
  | s, t :: r => s.ok && decide (s.nv = t.nu) && decide (s.mv = t.mu) && chainOK t r

/-- **Cover.** A chained list of good segments covers `[nu₀/mu₀, last knot]`. -/
theorem cover (x : R) : ∀ (s : Seg) (rest : List Seg), chainOK s rest = true →
    (s.nu : R) ≤ (s.mu : R) * x → ((lastHi s rest).2 : R) * x ≤ ((lastHi s rest).1 : R) →
    ∃ t ∈ s :: rest, (LN : R) * (t.D : R) * (x - 1) ^ 2 ≤ (LD : R) * ((t.A : R) * x ^ 2 + (t.B : R))
  | s, [], h, hlo, hhi => ⟨s, by simp, seg_good s h x hlo hhi⟩
  | s, t :: r, h, hlo, hhi => by
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hs, e1⟩, e2⟩, hr⟩ := h
    by_cases hx : (s.mv : R) * x ≤ (s.nv : R)
    · exact ⟨s, by simp, seg_good s hs x hlo hx⟩
    · have hlt := LinearOrder.lt_of_not_le hx
      have hlo' : (t.nu : R) ≤ (t.mu : R) * x := by rw [← e1, ← e2]; exact Std.le_of_lt hlt
      obtain ⟨u, hu, g⟩ := cover x t r hr hlo' hhi
      exact ⟨u, List.mem_cons_of_mem _ hu, g⟩
end Line

/-- All caps of one line, plus `D > 0`, as one kernel-evaluated Boolean. -/
def lineOK (ℓ : LineCert) : Bool := capOK (capNs ℓ.d ℓ.atoms) (capCs ℓ.d ℓ.C) && decide (0 < ℓ.D)

