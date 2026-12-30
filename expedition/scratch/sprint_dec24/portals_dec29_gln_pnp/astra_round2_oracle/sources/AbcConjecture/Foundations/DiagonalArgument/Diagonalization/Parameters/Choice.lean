module

public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.Parameters.Defs
public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.Parameters.BinaryLogarithms

@[expose] public section

namespace AbcFoundations.Diagonal
open Log

structure Logs where
  (ν ζ μ τ Γ Ω A₁ A₂ α₀ p R w₀ wb w₃ s₁ s₂ : ℕ)

structure Lin (k : Cst) (k4 : CstBox) (P : Num) (g : Logs) : Prop where
  A₁ : k.a * P.I₁ = g.A₁
  A₂ : k.a * P.I₂ = g.A₂
  Γ : g.Γ = 464 * g.ζ
  I₁ : P.I₁ = g.Γ + 2 * g.ζ
  α₀ : g.α₀ = 12 * g.A₁ + 11 * g.ζ
  I₂ : P.I₂ = g.Γ + 2 * g.α₀
  l₂ : P.l₂ = 1021 * (g.A₂ + P.I₂)
  τ : g.τ = g.A₂ + P.l₂ + g.ζ
  l : P.l = 1040 * g.τ + k4.C₂ * (2 * g.τ)
  T₂ : P.T₂ = g.A₁ + P.I₂ + g.A₂ + (P.l + 1) + g.ζ
  Λ : P.Λ = P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + g.A₂ + P.I₂ + 2 * g.ζ
  w₀ : g.w₀ = g.wb + g.A₂ + P.I₂
  p : g.p = g.w₀ + (g.A₁ + P.I₂ + g.A₂ + (P.l + 1)) + P.l₂ + g.A₁
  R : g.R = g.w₀ + (g.A₁ + (463 * g.ζ + 2 * g.α₀) + g.A₂ + (P.l + 1)) + P.l₂ + g.A₁
  Ω : g.Ω = g.p + (P.l + 1)
  T' : P.T' = g.Ω + g.Γ + g.A₁ + g.ζ
  s₁ : g.s₁ = g.Γ + g.p + (g.Ω + g.Γ + g.ζ + (P.l + 1))
  s₂ : g.s₂ = g.wb + 2 * g.A₁ + P.I₂ + 2 * (P.l + 1) + P.T + g.Γ
  b : P.b = 10 * g.ζ
  kb₁ : P.kb₁ = g.ζ
  kb₂ : P.kb₂ = 4 * P.α k + g.ζ
  q₁ : P.q₁ = g.μ
  d : P.d = 2 * P.l₂
  w : P.w = 3 * P.T
  bb : P.bb = P.kt

structure Scales (k : Cst) (k4 : CstBox) (P : Num) (g : Logs) : Prop where
  order : 10000 ≤ g.ν ∧ 10000 * g.ν ≤ g.ζ ∧ P.I₁ ≤ g.A₁ ∧ P.I₂ ≤ g.A₂ ∧ 10 * P.l ≤ g.μ ∧
    g.Ω = 10 * P.kk
  kt : 100 * g.μ ≤ P.kt ∧ 100 * P.kt ≤ P.kk
  consts : 1000 + k.a + k.e + k.K + k.n₀ + k.cp + k4.x + k4.C + k4.C₂ + k4.C₃ + k4.n₀ + k4.β + k4.K +
    k4.C₃ * (2 * g.τ) ≤ g.μ
  ζ : k4.C₃ * g.ν ≤ g.ζ
  τ : 2 * g.τ ≤ k4.e' * g.ζ
  w₃ : g.w₃ + g.τ + 2 * P.kk = g.Ω + 4 * g.ζ

structure PowerOfTwoParameters (P : Num) (g : Logs) : Prop where
  μ : Up g.μ g.ν
  z : Is2 P.z g.ζ
  lam : Is2 P.lam g.ζ
  kk : Is2 P.kk g.τ
  H : Is2 (P.H + 1) P.b
  π : Is2 P.π g.p
  q : Is2 P.q (22 * g.ζ)
  IsPowerOfTwoFirst : Is2 P.Rm g.R
  Rt : Is2 P.Rt g.R
  qa : Is2 P.qa g.R
  xc : Is2 P.xc (g.p + 1032 * g.τ)
  y : Is2 P.y (g.Γ + g.Ω)
  γ₁ : Is2 P.γ₁ g.Γ
  k₀ : Is2 P.k₀ (g.A₁ + g.Γ + g.p + g.ζ)
  σ₁ : Is2 P.σ₁ g.s₁
  Co : Is2 P.Co (2 * g.A₁ + 2 * g.ζ)
  Co' : Is2 P.Co' (4 * g.A₁ + 3 * g.ζ)
  no : Is2 P.no (12 * g.A₁ + 10 * g.ζ)
  Hb₁ : Is2 P.Hb₁ (g.Ω + P.T + g.A₁ + g.Γ + g.ζ)
  γ₂ : Is2 P.γ₂ P.I₂
  W₀ : Is2 P.W₀ g.w₀
  Wb : Is2 P.Wb g.wb
  W₃ : Is2 P.W₃ g.w₃
  σ₂ : Is2 P.σ₂ g.s₂
  σ₃ : Is2 P.σ₃ (2 * g.A₁ + g.Γ + 2 * (P.l + 1) + P.I₂ + g.ζ)
  IsPowerOfTwoSecond : Is2 P.Ci (3 * g.A₂ + 2 * P.I₂ + 3 * g.ζ)
  Ci' : Is2 P.Ci' (6 * g.A₂ + 4 * P.I₂ + 5 * g.ζ)
  ni : Is2 P.ni (18 * g.A₂ + 12 * P.I₂ + 16 * g.ζ)
  Hb₂ : Is2 P.Hb₂ (g.Ω + P.T + g.A₂ + P.I₂ + 2 * g.ζ)
  cap₀ : Is2 P.cap₀ (2 * g.A₁ + 2 * (P.l + 1) + P.I₂ + 2 * g.ζ)
  cap₁ : Is2 P.cap₁ (2 * g.A₁ + 2 * (P.l + 1) + 2 * P.I₂ + g.A₂ + 2 * g.ζ)
  x₂ : Is2 P.x₂ (g.w₀ + 5 * g.τ + g.ζ)
  D₁ : Is2 P.D₁ (25 * (g.A₂ + P.I₂))
  D : Is2 P.D P.d
  v₀ : Is2 P.v₀ g.Ω
  v : Is2 P.v (g.Ω + 5 * g.ζ)
  C₀ : Is2 P.C₀ (23 * g.ζ)
  C₀' : Is2 P.C₀' (24 * g.ζ)
  n : Is2 P.n (73 * g.ζ)
  kt : Is2 P.kt (74 * g.ζ)
  Δ : Is2 P.Δ (g.Ω + P.T)
  m₃ : Is2 P.m₃ (g.Ω + P.T + 9 * g.ζ)
  g' : Is2 P.g (g.Ω + P.T + 11 * g.ζ)
  s : Is2 P.s (g.Ω + P.T + 11 * g.ζ)
  h₀ : Is2 P.h₀ (g.Ω + 22 * g.ζ)
  c₁ : Is2 P.c₁ (g.Ω + P.T + 23 * g.ζ)
  m₁ : Is2 P.m₁ (g.Ω + P.T + g.Γ + 2 * g.ζ)
  c : Is2 P.c (g.Ω + P.T + g.Γ + 13 * g.ζ)
  c₂ : Is2 P.c₂ (g.Ω + P.T + g.Γ + 14 * g.ζ)
  sS : Is2 P.sS (g.Ω + 167 * g.ζ)

structure Choice (k : Cst) (k4 : CstBox) (P : Num) (g : Logs) : Prop where
  lin : Lin k k4 P g
  sc : Scales k k4 P g
  pw : PowerOfTwoParameters P g
  h : P.h = P.h₀ * 2 ^ P.T + 1
  K : 1 ≤ k.K

structure Flat (P : Num) (g : Logs) : Prop where
  Γ : g.Γ = 464 * g.ζ
  I₁ : P.I₁ = 466 * g.ζ
  α₀ : g.α₀ = 12 * g.A₁ + 11 * g.ζ
  l₂ : P.l₂ = 1021 * g.A₂ + 1021 * P.I₂
  T₂ : P.T₂ = g.A₁ + g.A₂ + P.I₂ + P.l + g.ζ + 1
  Λ : P.Λ = 2 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 3 * g.ζ + 2
  w₀ : g.w₀ = g.wb + g.A₂ + P.I₂
  p : g.p = g.wb + 2 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + P.l + 1
  R : g.R = g.wb + 26 * g.A₁ + 1023 * g.A₂ + 1022 * P.I₂ + P.l + 485 * g.ζ + 1
  Ω : g.Ω = g.wb + 2 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 2
  T' : P.T' = g.wb + 3 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 465 * g.ζ + 2
  T : P.T = g.wb + 3 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 3 * P.l + 465 * g.ζ + 3
  s₁ : g.s₁ = 2 * g.wb + 4 * g.A₁ + 2046 * g.A₂ + 2046 * P.I₂ + 4 * P.l + 929 * g.ζ + 4
  s₂ : g.s₂ = 2 * g.wb + 5 * g.A₁ + 1023 * g.A₂ + 1024 * P.I₂ + 5 * P.l + 929 * g.ζ + 5
  b : P.b = 10 * g.ζ
  kb₁ : P.kb₁ = g.ζ
  q₁ : P.q₁ = g.μ
  d : P.d = 2042 * g.A₂ + 2042 * P.I₂
  bb : P.bb = P.kt
  order : 10000 ≤ g.ν ∧ 10000 * g.ν ≤ g.ζ ∧ 466 * g.ζ ≤ g.A₁ ∧ P.I₂ = 24 * g.A₁ + 486 * g.ζ ∧ P.I₂ ≤ g.A₂ ∧
    g.τ = 1022 * g.A₂ + 1021 * P.I₂ + g.ζ ∧ 1040 * g.τ ≤ P.l ∧ 10 * P.l ≤ g.μ ∧ 10000 * g.μ ≤ P.kk ∧
    g.wb + 2 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 2 = 10 * P.kk

theorem Choice.flat {k : Cst} {k4 : CstBox} {P : Num} {g : Logs} (h : Choice k k4 P g) : Flat P g := by
  have l := h.lin
  have Γ := l.Γ
  have I₁ : P.I₁ = 466 * g.ζ := by rw [l.I₁, Γ]; ring
  have I₂ : P.I₂ = 24 * g.A₁ + 486 * g.ζ := by rw [l.I₂, l.α₀, Γ]; ring
  have l₂ : P.l₂ = 1021 * g.A₂ + 1021 * P.I₂ := by rw [l.l₂]; ring
  have Ω : g.Ω = g.wb + 2 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 2 := by rw [l.Ω, l.p, l.w₀, l₂]; ring
  have T' : P.T' = g.wb + 3 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 465 * g.ζ + 2 := by rw [l.T', Ω, Γ]; ring
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := h.sc.order
  obtain ⟨t1, t2⟩ := h.sc.kt
  refine ⟨Γ, I₁, l.α₀, l₂, ?_, ?_, l.w₀, ?_, ?_, Ω, T', ?_, ?_, ?_, l.b, l.kb₁, l.q₁, ?_, l.bb, o1, o2, I₁ ▸ o3, I₂, o4,
    ?_, l.l ▸ Nat.le_add_right .., o5, by omega, Ω ▸ o6⟩
  · rw [l.T₂]; ring
  · rw [l.Λ, l.T₂, l₂]; ring
  · rw [l.p, l.w₀, l₂]; ring
  · rw [l.R, l.w₀, l₂, l.α₀]; ring
  · rw [Num.T, T']; ring
  · rw [l.s₁, Ω, l.p, l.w₀, l₂, Γ]; ring
  · rw [l.s₂, Num.T, T', Γ]; ring
  · rw [l.d, l₂]; ring
  · rw [l.τ, l₂]; ring

macro "par_lin " h:ident : tactic => `(tactic|
  (have lin := Choice.lin $h
   have fl := Choice.flat $h
   try simp only [max_add, add_max, mul_max, max_le_iff, max_lt_iff, lin.A₁, lin.A₂, lin.w] at *
   try simp only [fl.Γ, fl.I₁, fl.α₀, fl.l₂, fl.T₂, fl.Λ, fl.w₀, fl.p, fl.R, fl.Ω, fl.T', fl.T, fl.s₁, fl.s₂, fl.b,
     fl.kb₁, fl.q₁, fl.d, fl.bb] at *
   have order := fl.order
   repeat' apply And.intro
   all_goals omega))
macro "par_le " h:ident : tactic => `(tactic|
  ((with_reducible first | apply le_of | apply lt_of); (· log_up); (· log_lo); (· clear * - $h; par_lin $h)))
macro "par_up " h:ident : tactic => `(tactic| (apply Up.mono; (· log_up); (· clear * - $h; par_lin $h)))
macro "par_lo " h:ident : tactic => `(tactic| (apply Lo.mono; (· log_lo); (· clear * - $h; par_lin $h)))

end AbcFoundations.Diagonal
