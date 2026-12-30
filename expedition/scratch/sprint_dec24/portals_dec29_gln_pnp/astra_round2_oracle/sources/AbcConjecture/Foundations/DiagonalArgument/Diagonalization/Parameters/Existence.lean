module

public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.Parameters.Choice

@[expose] public section

namespace AbcFoundations.Diagonal
open Log

private theorem exists_scale (c : ℕ) : ∃ ν, 10000 ≤ ν ∧ c * ν ≤ 2 ^ ν := by
  obtain ⟨b₀, hb⟩ := @eventually_linear_pow_le_two_pow Val.nil c 1
  have := hb (b₀ + 10000) (Nat.le_add_right ..)
  rw [pow_one] at this
  exact ⟨b₀ + 10000, Nat.le_add_left .., (Nat.le_add_right ..).trans this⟩

private def expI₂ (a : ℕ) : ℕ := 464 + 2 * (12 * (a * 466) + 11)
private def expτ (a : ℕ) : ℕ := a * expI₂ a + 1021 * (a * expI₂ a + expI₂ a) + 1

private def numOf (k : Cst) (g : Logs) (I₁ I₂ l l₂ T₂ T' : ℕ) : Num :=
  let T := T' + (l + 1)
  { T', l, T₂, l₂, I₁, I₂
    H := 2 ^ (10 * g.ζ) - 1, b := 10 * g.ζ, π := 2 ^ g.p, q := 2 ^ (22 * g.ζ)
    Rm := 2 ^ g.R, Rt := 2 ^ g.R, qa := 2 ^ g.R, k₀ := 2 ^ (g.A₁ + g.Γ + g.p + g.ζ), W₀ := 2 ^ g.w₀
    y := 2 ^ (g.Γ + g.Ω), Co := 2 ^ (2 * g.A₁ + 2 * g.ζ), Co' := 2 ^ (4 * g.A₁ + 3 * g.ζ)
    no := 2 ^ (12 * g.A₁ + 10 * g.ζ), γ₁ := 2 ^ g.Γ, kb₁ := g.ζ, σ₁ := 2 ^ g.s₁, q₁ := g.μ
    Ci := 2 ^ (3 * g.A₂ + 2 * I₂ + 3 * g.ζ), Ci' := 2 ^ (6 * g.A₂ + 4 * I₂ + 5 * g.ζ)
    ni := 2 ^ (18 * g.A₂ + 12 * I₂ + 16 * g.ζ), γ₂ := 2 ^ I₂
    kb₂ := 4 * (0 + k.K * 2 ^ (12 * g.A₁ + 10 * g.ζ)) + g.ζ
    σ₂ := 2 ^ g.s₂, σ₃ := 2 ^ (2 * g.A₁ + g.Γ + 2 * (l + 1) + I₂ + g.ζ)
    D₁ := 2 ^ (25 * (g.A₂ + I₂)), D := 2 ^ (2 * l₂), d := 2 * l₂, D_pos := Nat.two_pow_pos _
    s := 2 ^ (g.Ω + T + 11 * g.ζ), Δ := 2 ^ (g.Ω + T), h₀ := 2 ^ (g.Ω + 22 * g.ζ)
    h := 2 ^ (g.Ω + 22 * g.ζ) * 2 ^ T + 1
    Hb₁ := 2 ^ (g.Ω + T + g.A₁ + g.Γ + g.ζ), Hb₂ := 2 ^ (g.Ω + T + g.A₂ + I₂ + 2 * g.ζ)
    cap₀ := 2 ^ (2 * g.A₁ + 2 * (l + 1) + I₂ + 2 * g.ζ), cap₁ := 2 ^ (2 * g.A₁ + 2 * (l + 1) + 2 * I₂ + g.A₂ + 2 * g.ζ)
    Λ := T₂ + l₂ + g.A₁ + (l + 1) + g.A₂ + I₂ + 2 * g.ζ
    Wb := 2 ^ g.wb, x₂ := 2 ^ (g.w₀ + 5 * g.τ + g.ζ), kk := 2 ^ g.τ, W₃ := 2 ^ g.w₃
    v₀ := 2 ^ g.Ω, v := 2 ^ (g.Ω + 5 * g.ζ), lam := 2 ^ g.ζ, z := 2 ^ g.ζ, kt := 2 ^ (74 * g.ζ)
    C₀ := 2 ^ (23 * g.ζ), C₀' := 2 ^ (24 * g.ζ), n := 2 ^ (73 * g.ζ), xc := 2 ^ (g.p + 1032 * g.τ)
    c₁ := 2 ^ (g.Ω + T + 23 * g.ζ), c := 2 ^ (g.Ω + T + g.Γ + 13 * g.ζ), c₂ := 2 ^ (g.Ω + T + g.Γ + 14 * g.ζ)
    g := 2 ^ (g.Ω + T + 11 * g.ζ), m₁ := 2 ^ (g.Ω + T + g.Γ + 2 * g.ζ), m₃ := 2 ^ (g.Ω + T + 9 * g.ζ)
    bb := 2 ^ (74 * g.ζ), w := 3 * T, sS := 2 ^ (g.Ω + 167 * g.ζ) }

private theorem pw_numOf_of_up (k : Cst) {g : Logs} (hμ : Up g.μ g.ν) (I₁ I₂ l l₂ T₂ T' : ℕ) :
    PowerOfTwoParameters (numOf k g I₁ I₂ l l₂ T₂ T') g := by
  constructor
  case μ => exact hμ
  case H => exact Nat.sub_add_cancel Nat.one_le_two_pow
  all_goals rfl

theorem exists_choice (k : Cst) (h1 : 1 ≤ k.a) (h3 : 1 ≤ k.K) : ∃ e', 8 ≤ e' ∧ ∀ k4 : CstBox, k4.e' = e' →
    ∃ P g, Choice k k4 P g := by
  refine ⟨2 * expτ k.a + 8, Nat.le_add_left .., fun k4 he => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = 1000 + k.a + k.e + k.K + k.n₀ + k.cp + k4.x + k4.C + k4.C₂ + k4.C₃ + k4.n₀ + k4.β + k4.K :=
    ⟨_, rfl⟩
  obtain ⟨ν, ν0, hν⟩ := exists_scale ((10400 + 20 * k4.C₂ + 2 * k4.C₃) * expτ k.a * (10000 + k4.C₃) + S)
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = (10000 + k4.C₃) * ν := ⟨_, rfl⟩
  have ζ0 : 10000 * ν + k4.C₃ * ν = ζ := by rw [hζ, add_mul]
  obtain ⟨A₁, hA₁⟩ : ∃ A₁, k.a * (464 * ζ + 2 * ζ) = A₁ := ⟨_, rfl⟩
  obtain ⟨I₂, hI₂⟩ : ∃ I₂, I₂ = 464 * ζ + 2 * (12 * A₁ + 11 * ζ) := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A₂, k.a * I₂ = A₂ := ⟨_, rfl⟩
  obtain ⟨l₂, hl₂⟩ : ∃ l₂, l₂ = 1021 * (A₂ + I₂) := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = A₂ + l₂ + ζ := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = 1040 * τ + k4.C₂ * (2 * τ) := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = 10 * l + (S + k4.C₃ * (2 * τ)) := ⟨_, rfl⟩
  have a1 : 464 * ζ + 2 * ζ ≤ A₁ := hA₁ ▸ Nat.le_mul_of_pos_left _ h1
  have a2 : I₂ ≤ A₂ := hA₂ ▸ Nat.le_mul_of_pos_left _ h1
  have eτ : τ = expτ k.a * ζ := by rw [hτ, hl₂, ← hA₂, hI₂, ← hA₁, expτ, expI₂]; ring
  have μν : Up μ ν := by
    refine le_trans ?_ hν
    calc μ = (10400 + 20 * k4.C₂ + 2 * k4.C₃) * expτ k.a * (10000 + k4.C₃) * ν + S := by rw [hμ, hl, eτ, hζ]; ring
      _ ≤ _ := by rw [add_mul _ S]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by omega)) _
  have kt : 100 * μ ≤ 2 ^ (74 * ζ) := le_of ((Up.lit _ : Up 100 100).mul μν) (.two_pow _) (by omega)
  have kk : 100 * 2 ^ (74 * ζ) ≤ 2 ^ τ := le_of ((Up.lit _ : Up 100 100).mul (.two_pow _)) (.two_pow _) (by omega)
  obtain ⟨wb, hwb⟩ : ∃ wb, wb + A₂ + I₂ + (A₁ + I₂ + A₂ + (l + 1)) + l₂ + A₁ + (l + 1) = 10 * 2 ^ τ :=
    ⟨10 * 2 ^ τ - (A₂ + I₂ + (A₁ + I₂ + A₂ + (l + 1)) + l₂ + A₁ + (l + 1)), by omega⟩
  obtain ⟨w₃, hw₃⟩ : ∃ w₃, w₃ + τ + 2 * 2 ^ τ = 10 * 2 ^ τ + 4 * ζ := ⟨8 * 2 ^ τ + 4 * ζ - τ, by omega⟩
  let p := wb + A₂ + I₂ + (A₁ + I₂ + A₂ + (l + 1)) + l₂ + A₁
  let T' := p + (l + 1) + 464 * ζ + A₁ + ζ
  let g : Logs :=
    { ν, ζ, μ, τ, A₁, A₂, p, wb, w₃, Γ := 464 * ζ, Ω := p + (l + 1), α₀ := 12 * A₁ + 11 * ζ, w₀ := wb + A₂ + I₂
      R := wb + A₂ + I₂ + (A₁ + (463 * ζ + 2 * (12 * A₁ + 11 * ζ)) + A₂ + (l + 1)) + l₂ + A₁
      s₁ := 464 * ζ + p + (p + (l + 1) + 464 * ζ + ζ + (l + 1))
      s₂ := wb + 2 * A₁ + I₂ + 2 * (l + 1) + (T' + (l + 1)) + 464 * ζ }
  refine ⟨numOf k g (464 * ζ + 2 * ζ) I₂ l l₂ (A₁ + I₂ + A₂ + (l + 1) + ζ) T', g, ?_, ?_, pw_numOf_of_up k μν .., rfl, h3⟩
  · constructor
    case A₁ => exact hA₁
    case A₂ => exact hA₂
    case I₂ => exact hI₂
    case l₂ => exact hl₂
    case τ => exact hτ
    case l => exact hl
    all_goals rfl
  · refine ⟨⟨ν0, (Nat.le_add_right ..).trans ζ0.le, a1, a2, (Nat.le_add_right ..).trans hμ.ge, hwb⟩, ⟨kt, kk⟩,
      hS ▸ (Nat.le_add_left ..).trans hμ.ge, (Nat.le_add_left ..).trans ζ0.le, ?_,
      hw₃.trans (congrArg (· + 4 * ζ) hwb.symm)⟩
    change 2 * τ ≤ k4.e' * ζ
    rw [he, eτ, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right ..)

end AbcFoundations.Diagonal
