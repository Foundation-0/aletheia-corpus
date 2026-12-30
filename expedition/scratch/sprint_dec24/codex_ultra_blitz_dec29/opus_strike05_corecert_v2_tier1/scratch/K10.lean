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

/-! ## META-01 dual data (atoms `(X, w)`: `x = X / 2^50`, mass `w / C`) -/
def line1 : LineCert := ⟨40, 1125899906842648, [(-1125899906842624, 497871313388099), (-957545051179782, 784638543849397), (-700272951901522, 1606636136445644), (-700228246187060, 889167381304665), (-1091138461850488, 429096735571986), (-1091238260296916, 493532315484329), (-957696424846548, 105857320658183)]⟩
def line2 : LineCert := ⟨40, 1125899906842664, [(-1118117412005511, 2275422032452643), (-1059711563355177, 1951041685197899), (-1059550869128573, 113185190640181), (-664735362477458, 1279122646853734), (-302738551469895, 2632633312797218), (-882389478808218, 311271406044922), (-302790053647648, 433859309663500), (-1118026026628205, 84516083250309), (-882575785778185, 1273463984535922), (-664895651285490, 326724560809356)]⟩
def line4 : LineCert := ⟨160, 1125899906842999, [(-1125899906842624, 163668193111229), (-565794751215808, 505990848268977), (-963546645003910, 1775159089081), (-1006861811024008, 12413405125292), (-1124760510006594, 756476942810955), (-1048435799890707, 458805518515004), (-974215770608006, 797009776843036), (-458035003521390, 420996885379277), (-1118424806491165, 670820252830592), (-761067513462527, 640833212370134), (-336432563097797, 321896238000290), (-1098870555083134, 705218646555893), (-763413261231179, 191765214849695), (-915250042748068, 363585669029225), (-1015090283313363, 378593862656423), (-839177535193060, 555443762990838), (-170715589028598, 1336899810773690), (-661954641766848, 180115326912949), (-1110215652551808, 561299906448109), (-664220596909381, 366856626157095), (-907775508116874, 463857909768029), (-1039292221700883, 353387951699555), (-1089614580479253, 110125795799155), (-457336092686045, 141035928360993), (-564423769217315, 18644842073033), (-170789662802182, 846595456956318), (-336220601841230, 283884641790750), (-845030067225568, 222215019966936), (-1081851810470175, 59372883502824), (-1121839926768164, 124622072497014)]⟩
def line5 : LineCert := ⟨540, 1125899906852177, [(-897333819030103, 112318488563666), (-1061778371097282, 262526812034115), (-945208810964084, 127159776043434), (-324236053547630, 153474711528547), (-824354989244901, 22335414140954), (-1061530327953726, 33043063497042), (-698147877931815, 263242110757521), (-697504104156708, 158386656858385), (-873177086893731, 50653082721616), (-763202546410172, 151427905530813), (-914093213708825, 165691239582496), (-588100549893461, 181102095209141), (-955516092512682, 57864409581631), (-922851499305951, 214511933033123), (-1125773735951698, 230112595730358), (-853076376841967, 64757659343870), (-1036652065160921, 18520898474229), (-849948751592732, 172574868917109), (-1122940506699928, 141293171858411), (-1007876323771384, 226079900897082), (-1070463513408771, 163737234086626), (-467827781401350, 141350065769067), (-966588089277905, 140977279271533), (-970543125351911, 119413373445428), (-1102379299402324, 467676432994633), (-356609085941569, 82765994297829), (-429043086074123, 170824833106315), (-262270343233140, 92617822979970), (-755760900285460, 200716766891850), (-1119993856119469, 230402143226962), (-711377195714371, 10123691911390), (-1123799493051056, 100635098026131), (-1035342055103384, 138857427144414), (-1042196077337084, 227438653393668), (-466472770109934, 36753406576468), (-559753640290452, 19661667597985), (-1023067736640862, 96103362867397), (-1117008268124305, 275002675590964), (-1117468211981874, 51824319180084), (-1023686270213587, 147668154720944), (-1108689858989743, 47290446142499), (-1112810070930903, 51352441458160), (-646734092269704, 173582142846333), (-983126554305969, 101715926029085), (-1070553120650258, 234353481848162), (-559289756041880, 196755038348584), (-646394657292247, 248079290014093), (-1124853789573869, 248623525269784), (-261757558632180, 230529493745863), (-948324659660889, 107565763214653), (-1125127949415923, 122848450930507), (-399846951962958, 133782713952190), (-860223542640313, 175960035585453), (-176614421405194, 331270775450087), (-355285844379276, 114213992176539), (-997113927049361, 54579218133828), (-141971246285494, 1607051590999149), (-712049337551558, 66673815599574), (-876675118400176, 167546570173525), (-398550096919877, 53763935127934), (-980259963028875, 69182886195276), (-899593088707284, 100102328286402), (-927181868354416, 35778864273100), (-1122172012057608, 170759518891254), (-504161058435779, 251225073671415), (-825181751634776, 8602537030429), (-430711085936111, 7614396265856), (-1119229053419607, 81564651873248), (-176787290428461, 5225835290638), (-1112595607601224, 205968224308723), (-141870906947120, 84541556182598), (-995445927187373, 115229169167271), (-809872256350718, 230212511874346), (-1125846919468518, 86679665200582), (-1108556010457924, 285485020243789), (-756992056278615, 97848774297666), (-1009239158982840, 38118603160837), (-1043125727013441, 116332084477145), (-809092937905173, 118752334723797)]⟩
def line6 : LineCert := ⟨540, 1125899906861773, [(-951420323788207, 174848423416442), (-833069944928880, 11468288363063), (-687446138541651, 434911866969761), (-968570421033952, 118757979407854), (-1072775582773482, 329186155726572), (-886570943653860, 48092330137506), (-707407811606517, 97494771224031), (-910760653085875, 140493519633203), (-430374432833804, 115323287912583), (-995282773094506, 79181773434249), (-1033731212303447, 130863870871088), (-309246440304062, 117591107039645), (-1103369407689003, 254248461204843), (-339714260531771, 109852944622204), (-865411013288192, 37451618034048), (-386690215208413, 44335300410562), (-1072684042204162, 58706158874196), (-748348060160433, 198017067665162), (-577894087743581, 56182770767769), (-1125550882289032, 107045156599393), (-820100175309845, 101091099190134), (-259151138556404, 201733311452133), (-258344162189075, 115188710310526), (-985024988481090, 131315288388467), (-505510704802957, 53587186397673), (-384060605183007, 86905897104970), (-1035399212165435, 147568497230546), (-773543929167480, 224210717664834), (-1122821063540975, 254516806213656), (-1119741019744273, 61586432383383), (-1109915174265382, 242491115113353), (-706120498530222, 2948352657049), (-1117912332632230, 292232333572222), (-1124818916753577, 72768760712384), (-337127953182627, 43830023059038), (-1046523606513754, 42717520971836), (-1013110392563903, 155980746653522), (-950360776715020, 132234262256408), (-173933994230082, 110224574431197), (-911883709172949, 112369807547311), (-461107776344560, 55561470729409), (-1024104638482228, 135250797555061), (-633057610941313, 418117692633733), (-763492590315893, 57136215348974), (-1125666333870122, 151725627302836), (-1063818897311755, 266837725999219), (-1011797172326103, 80313403514689), (-462775776206548, 93807439275305), (-927217287206693, 246487474510006), (-1125899906842624, 152405023759070), (-503842704940969, 196405213430709), (-139160334798802, 1128245033014303), (-866311394091082, 313875875928268), (-554170280411646, 228267499412698), (-578574300320305, 67908574615879), (-760919153650164, 99392984761518), (-173789753819428, 205865014558240), (-1103322345310828, 210840183946152), (-428049709829088, 128167369518179), (-1124557261015808, 268996963062877), (-884777241541387, 218917532357713), (-1122532654277267, 94485168996855), (-1025753219123509, 21823712967619), (-967073169569526, 117495347544805), (-1063543508027255, 68496587769529), (-996702580601519, 222189545878346), (-1118464493686386, 37695880653124), (-1114501683656880, 169463360213106), (-1109800561796093, 165167506257414), (-688125334831094, 3966456762019), (-819438500783108, 226944227970647), (-139092807130783, 574030361346046), (-1120444765987186, 156820068324716), (-746949390839536, 6614794247954), (-1114863925081690, 58679021360457), (-370946145467770, 99729773218369), (-928259289702471, 12127390815891), (-1045363603258092, 237598281120398), (-832106019735870, 100314871554103)]⟩
def line7 : LineCert := ⟨540, 1125899907099547, [(-1125899906842624, 76657787240166), (-819116416905989, 293335635770013), (-974459391583983, 85114673558782), (-782665716645908, 119375644876045), (-1119965314348054, 337202314219360), (-244718436969804, 7049546172642), (-1013973030933189, 143706370073532), (-528482587677392, 142598025789660), (-757030722121162, 93140090425358), (-644674406158716, 166526333956967), (-954495580430622, 50354543008484), (-936322336643422, 64880546728283), (-128834061262124, 925102122715403), (-860223542640313, 272091651434048), (-998934493303055, 91867497106589), (-950243641640487, 267249973212595), (-1024944019200673, 24547518628782), (-1023276019338685, 73210818486359), (-818245705708791, 54775748984884), (-128892713482589, 782769282855863), (-1071392758600467, 103292142347061), (-162897230725894, 202293938716623), (-990658979832176, 197656689538145), (-726956979550365, 39340478380234), (-393273731125143, 135422684578341), (-1116908980392141, 218793317115649), (-1079667195340640, 112886150929359), (-903216023778967, 189762750713972), (-917384538728076, 252652614752009), (-1125823631680226, 215346833841811), (-1071205983632865, 220703146628062), (-728089467200361, 167348173563030), (-781607295333229, 45664024118927), (-1056214067150187, 47725119038499), (-463826917342202, 57541838273588), (-509507753628671, 113614585194858), (-800341353147925, 72291502724495), (-426661275925622, 77986500013346), (-1122550176176930, 205589301930337), (-297386893615642, 14537475805411), (-510232904595288, 112508566347161), (-978336369096790, 77036649137795), (-1112879039940260, 261952986029193), (-298016813132995, 162879429751420), (-1124387368070734, 209682395632924), (-1054546067288199, 254340300537440), (-1011376765533056, 130019654131444), (-427559752264459, 121613296521576), (-462962073515704, 97705712229961), (-1107068178833942, 457373843026681), (-349156664750644, 191005720567015), (-589903509430435, 428529724820440), (-1125307433204479, 232292811670371), (-1125013615533591, 1006891003645), (-918488436507662, 19418042187784), (-162786771275044, 96326370673053), (-1079583296043906, 280133066365412), (-645357513974396, 281668688789015), (-868489606061852, 105166922162246), (-798868245886092, 50181699375702), (-1047589803054534, 152095233318867), (-703443070632368, 136307245913811), (-985024988481090, 29509185374299), (-1036965421245541, 99051543689117), (-1001645353774630, 85682967039559), (-673041318483943, 45116308600440), (-1123003279760353, 89364634969700), (-1120254380795723, 39365740153504), (-702101208419812, 142930698670972), (-904089143411674, 133457116676698), (-965593333473694, 123301194417225), (-869169175614461, 45135202194438), (-756314458947410, 152658958289199), (-1123799493051056, 89141378191416), (-245251997428795, 296306731143911), (-962594804276673, 75109172058406), (-1034515812987907, 251814466579148), (-1112825378679668, 149077861500356), (-347488664888656, 71376868157303)]⟩
def line8 : LineCert := ⟨540, 1125899906848408, [(-124529902433080, 1181550680117945), (-692842949704452, 212379264268498), (-1125718412900384, 397133687276932), (-691980561810367, 133445021503154), (-1074075606116228, 90446373150664), (-823536824091230, 304865402588465), (-1017395573167130, 111172968464476), (-767345463792763, 280675429069405), (-749663965797370, 94017403251988), (-838095475783631, 130804734162345), (-960585481235948, 242928170147707), (-716635562014886, 40683475779210), (-930896773109409, 216132971628428), (-512702865343472, 177503993537730), (-1117774817303343, 115263984500191), (-976406967758704, 53864984001164), (-1122812913571243, 46345017517), (-433038425708701, 174753383871469), (-1049678777462052, 191519109564126), (-747995965935382, 74443811732718), (-917769219082036, 290903225833312), (-1108873812517284, 77396636193699), (-1037744030242789, 14144490960022), (-1124611149007467, 64763398815573), (-1114338808930748, 282920887150231), (-1117966098610731, 85098549827124), (-1125826328315824, 590614993964), (-241549306709909, 106793372771639), (-1125899906842624, 30931429321793), (-790320136924267, 58180799217805), (-571804170093139, 124491868888693), (-1028200906211065, 270709588333395), (-1082000065645163, 83751093465125), (-876016288837755, 206439666364059), (-646942144590033, 64793606325221), (-402189841489319, 150904447484928), (-1039377968334091, 72792868473437), (-241251882410921, 217369850158547), (-572138861004936, 307357483048306), (-315200214957841, 202081518914489), (-1027015690670147, 19157986068094), (-1081918727593514, 302328431900387), (-1005222194503941, 30809404496495), (-365270842625926, 3575176209615), (-1114453326932504, 100356357584685), (-313971298347422, 79651296340912), (-1073937921284835, 246082987624080), (-883825207617517, 91287378232804), (-929975914184124, 13279652648787), (-647746440954848, 38172259819701), (-433636375111641, 29688703790456), (-1006454104222871, 187014756426116), (-485916872313405, 32278481160094), (-364048487213108, 168562295681914), (-485246542639607, 149241366342949), (-157261385026252, 317135310050056), (-1014832875745974, 92395453511616), (-884402671161959, 113703581745882), (-626748997085928, 423611193297119), (-1050514682375045, 174579668026130), (-1122967356167864, 299280506221785), (-1124724452567763, 263180556369529), (-876607602710457, 9521765866701), (-1058071526169475, 179490890025522), (-1108828701287856, 414489169911780), (-124465058233197, 515044219833728), (-943333052718744, 25060934821969), (-944182310459066, 131320002123738), (-715304082174498, 128463207314457), (-838714147523180, 79102676592964), (-994308995483363, 193523172647507), (-791531386230218, 108680673698583), (-1120660386001813, 308401877727410), (-975432339501323, 302285560415087), (-1120899290823767, 74603950191861), (-1057395685789121, 48004042993672)]⟩
def line9 : LineCert := ⟨40, 1125899906845993, [(-794018413641243, 3409233116825035), (-794370935482915, 265185852867974), (-284582317337222, 580188832802849), (-284680097728384, 1922845426186575), (128606893611608, 326522893305516), (-964664129641969, 1231542645007715), (-1071146365650824, 1432566354747141), (-1122061128766328, 944129350135450), (-964261670195455, 3528860745690785), (-1122217116584261, 2767307718266686), (128631015321961, 3258035727662272), (-1070763792876112, 1840325546746531), (-551879945322799, 2453959392368820), (-552061264170057, 822275247946656)]⟩
def measureLines : List LineCert := [line1, line2, line4, line5, line6, line7, line8, line9]
/-- Rational `x`-knots `n / m` (96-bit denominators) at the switch points. -/
def knots : List (Int × Int) := [(1, 1), (11304625620804295640123160911, 9903520314283042199192993792), (50691895440534401608096306063, 39614081257132168796771975168), (51985064502347379997014363391, 39614081257132168796771975168), (104402360365562068847949495951, 79228162514264337593543950336), (104433115740975653061955457293, 79228162514264337593543950336), (52219978710328385774405018201, 39614081257132168796771975168), (13055829018893387805819864629, 9903520314283042199192993792), (26376028168604438103673811789, 19807040628566084398385987584), (112045541949572279837463876455, 79228162514264337593543950336)]

/-- Moment caps `M_k ≤ 1`, `2 ≤ k ≤ 40`, and `D > 0` for line 1. -/
theorem line1_ok : lineOK line1 = true := by decide +kernel
/-- Moment caps `M_k ≤ 1`, `2 ≤ k ≤ 40`, and `D > 0` for line 2. -/
theorem line2_ok : lineOK line2 = true := by decide +kernel
/-- Moment caps `M_k ≤ 1`, `2 ≤ k ≤ 160`, and `D > 0` for line 4. -/
theorem line4_ok : lineOK line4 = true := by decide +kernel
/-- Moment caps `M_k ≤ 1`, `2 ≤ k ≤ 540`, and `D > 0` for line 5. -/
theorem line5_ok : lineOK line5 = true := by decide +kernel
/-- Moment caps `M_k ≤ 1`, `2 ≤ k ≤ 540`, and `D > 0` for line 6. -/
theorem line6_ok : lineOK line6 = true := by decide +kernel
/-- Moment caps `M_k ≤ 1`, `2 ≤ k ≤ 540`, and `D > 0` for line 7. -/
theorem line7_ok : lineOK line7 = true := by decide +kernel
/-- Moment caps `M_k ≤ 1`, `2 ≤ k ≤ 540`, and `D > 0` for line 8. -/
theorem line8_ok : lineOK line8 = true := by decide +kernel
/-- Moment caps `M_k ≤ 1`, `2 ≤ k ≤ 40`, and `D > 0` for line 9. -/
theorem line9_ok : lineOK line9 = true := by decide +kernel

theorem lines_ok : ∀ ℓ ∈ measureLines, lineOK ℓ = true := by
  intro ℓ hℓ
  simp only [measureLines, List.mem_cons, List.not_mem_nil, or_false] at hℓ
  rcases hℓ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact line1_ok
  · exact line2_ok
  · exact line4_ok
  · exact line5_ok
  · exact line6_ok
  · exact line7_ok
  · exact line8_ok
  · exact line9_ok

/-! ## Assembly -/
def lineABD : Option LineCert → Int × Int × Int
  | none => (1, 0, 1)
  | some ℓ => (ℓ.A, ℓ.B, ℓ.D)

def mkSegs : List (Option LineCert) → List (Int × Int) → List Seg
  | o :: os, (nu, mu) :: (nv, mv) :: ks =>
    ⟨(lineABD o).1, (lineABD o).2.1, (lineABD o).2.2, nu, mu, nv, mv⟩ :: mkSegs os ((nv, mv) :: ks)
  | _, _ => []

theorem mem_mkSegs : ∀ (os : List (Option LineCert)) (ks : List (Int × Int)) (t : Seg),
    t ∈ mkSegs os ks → ∃ o ∈ os, t.A = (lineABD o).1 ∧ t.B = (lineABD o).2.1 ∧ t.D = (lineABD o).2.2
  | o :: os, (nu, mu) :: (nv, mv) :: ks, t, h => by
    simp only [mkSegs, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨o, List.mem_cons_self .., rfl, rfl, rfl⟩
    · obtain ⟨o', ho', e⟩ := mem_mkSegs os ((nv, mv) :: ks) t h
      exact ⟨o', List.mem_cons_of_mem _ ho', e⟩
  | [], _, t, h => by simp [mkSegs] at h
  | _ :: _, [], t, h => by simp [mkSegs] at h
  | _ :: _, [_], t, h => by simp [mkSegs] at h

def chainOK' : List Seg → Bool
  | [] => false
  | s :: r => chainOK s r
def firstLo : List Seg → Int × Int
  | [] => (0, 0)
  | s :: _ => (s.nu, s.mu)
def lastHi' : List Seg → Int × Int
  | [] => (0, 0)
  | s :: r => lastHi s r

def active : List (Option LineCert) := none :: measureLines.map some
def landauSegs : List Seg := mkSegs active knots

theorem segs_ok : chainOK' landauSegs = true := by decide +kernel
theorem segs_lo : firstLo landauSegs = (1, 1) := by decide +kernel
theorem segs_hi : 2 * (lastHi' landauSegs).2 * (lastHi' landauSegs).2 ≤
    (lastHi' landauSegs).1 * (lastHi' landauSegs).1 ∧ 0 ≤ (lastHi' landauSegs).1 ∧
    0 < (lastHi' landauSegs).2 := by decide +kernel

section Main
variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]
attribute [local instance] Semiring.natCast Ring.intCast

theorem cover' (segs : List Seg) (h : chainOK' segs = true) (x : R)
    (hlo : ((firstLo segs).1 : R) ≤ ((firstLo segs).2 : R) * x)
    (hhi : ((lastHi' segs).2 : R) * x ≤ ((lastHi' segs).1 : R)) :
    ∃ t ∈ segs, (LN : R) * (t.D : R) * (x - 1) ^ 2 ≤ (LD : R) * ((t.A : R) * x ^ 2 + (t.B : R)) := by
  match segs, h, hlo, hhi with
  | s :: r, h, hlo, hhi => exact cover x s r h hlo hhi

theorem line_of_active (o : Option LineCert) (ho : o ∈ active) (a0 a1 : R) (as : List R)
    (has : ∀ a ∈ as, 0 ≤ a) (pair : ∀ ℓ ∈ measureLines, Pairing ℓ a0 a1 as) :
    ((lineABD o).1 : R) * a1 + ((lineABD o).2.1 : R) * a0 ≤ ((lineABD o).2.2 : R) * (a1 + lsum as) ∧
      0 < (lineABD o).2.2 := by
  rcases List.mem_cons.mp ho with rfl | hm
  · have := lsum_nonneg as has
    refine ⟨?_, by decide⟩
    show ((1 : Int) : R) * a1 + ((0 : Int) : R) * a0 ≤ ((1 : Int) : R) * (a1 + lsum as)
    rw [Ring.intCast_one, Ring.intCast_zero]; grind
  · obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.mp hm
    have hok := lines_ok ℓ hℓ
    simp only [lineOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact ⟨line_bound ℓ hok.1 hok.2 a0 a1 as has (pair ℓ hℓ), hok.2⟩

/-- **K-10 Landau Tier-1 theorem.** Let `P = Σ_{k ≤ N} a_k cos kθ ≥ 0` with `a_k ≥ 0`,
`a₁ = x² a₀` and `1 ≤ x ≤ √2`. If `P` pairs nonnegatively with each of the eight META-01
smoothed measures (whose moment caps are kernel-checked here), then
`10^11 (a₁ + Σ_{k≥2} a_k) ≥ 3448812211044 a₀ (x - 1)²`, i.e. `S ≥ 34.48812211044 Δ`. -/
theorem landau_tier1 (a0 a1 x : R) (as : List R) (ha0 : 0 ≤ a0) (has : ∀ a ∈ as, 0 ≤ a)
    (hx1 : 1 ≤ x) (hx2 : x * x ≤ 2) (hr : a1 = x * x * a0)
    (pair : ∀ ℓ ∈ measureLines, Pairing ℓ a0 a1 as) :
    (LN : R) * a0 * (x - 1) ^ 2 ≤ (LD : R) * (a1 + lsum as) := by
  subst hr
  have hlo : ((firstLo landauSegs).1 : R) ≤ ((firstLo landauSegs).2 : R) * x := by
    rw [segs_lo]; simp only [Ring.intCast_one]; grind
  have hhi : ((lastHi' landauSegs).2 : R) * x ≤ ((lastHi' landauSegs).1 : R) := by
    obtain ⟨h2, hn, hm⟩ := segs_hi
    generalize (lastHi' landauSegs).1 = n at h2 hn hm ⊢
    generalize (lastHi' landauSegs).2 = m at h2 hn hm ⊢
    have h2R := intCast_le (R := R) h2
    simp only [Ring.intCast_mul] at h2R
    have hnR : (0 : R) ≤ (n : R) := by
      have := intCast_le (R := R) hn; rw [Ring.intCast_zero] at this; exact this
    have hmR := OrderedRing.pos_intCast_of_pos (R := R) m hm
    have e2 : ((2 : Int) : R) = 2 := Ring.intCast_ofNat 2
    rw [e2] at h2R
    apply LinearOrder.le_of_not_lt
    intro hlt
    have p1 := OrderedRing.mul_pos (OrderedAdd.sub_pos_iff.mpr hlt) (show 0 < (m : R) * x + (n : R) by
      have := OrderedRing.mul_pos hmR (show (0 : R) < x by grind); grind)
    have p2 := OrderedRing.mul_le_mul_of_nonneg_left hx2
      (Std.le_of_lt (OrderedRing.mul_pos hmR hmR))
    grind
  obtain ⟨t, ht, ht'⟩ := cover' landauSegs segs_ok x hlo hhi
  obtain ⟨o, ho, eA, eB, eD⟩ := mem_mkSegs active knots t ht
  obtain ⟨hline, hD⟩ := line_of_active o ho a0 a1 as has pair
  rw [← eA, ← eB, ← eD] at hline
  rw [← eD] at hD
  have hDR := OrderedRing.pos_intCast_of_pos (R := R) _ hD
  have hLD : (0 : R) < (LD : R) := OrderedRing.pos_intCast_of_pos (R := R) _ (by decide)
  have m1 := OrderedRing.mul_le_mul_of_nonneg_left ht' ha0
  have m2 := OrderedRing.mul_le_mul_of_nonneg_left hline (Std.le_of_lt hLD)
  have e : (LD : R) * ((t.A : R) * (x * x * a0) + (t.B : R) * a0) =
      a0 * ((LD : R) * ((t.A : R) * x ^ 2 + (t.B : R))) := by grind
  rw [e] at m2
  have chain := Std.le_trans m1 m2
  clear m1 m2 e ht' hline pair
  apply LinearOrder.le_of_not_lt
  intro hlt
  have p := OrderedRing.mul_pos hDR (OrderedAdd.sub_pos_iff.mpr hlt)
  grind
end Main

end CoreCertV2.Landau
