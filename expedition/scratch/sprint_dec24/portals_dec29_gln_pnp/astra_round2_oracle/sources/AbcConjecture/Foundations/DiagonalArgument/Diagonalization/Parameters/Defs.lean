module

public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.SplittingLevel
public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.InnerSplitting
public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.Conclusion
public import AbcConjecture.Foundations.DiagonalArgument.Boxes.ThinConsistency

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

structure Cst where
  (a e K n₀ cp : ℕ)
structure CstBox where
  (e' x C C₂ C₃ n₀ β K : ℕ)

structure Num where
  (T' l H π b q Rm Rt qa k₀ W₀ T₂ l₂ y : ℕ)
  (I₁ Co Co' no γ₁ kb₁ σ₁ q₁ I₂ Ci Ci' ni γ₂ kb₂ σ₂ σ₃ : ℕ)
  (D₁ D s Δ h h₀ Hb₁ Hb₂ cap₀ cap₁ Λ Wb x₂ d kk W₃ : ℕ)
  (v₀ v lam z kt C₀ C₀' n xc c₁ c c₂ g m₁ m₃ bb w sS : ℕ)
  D_pos : 0 < D

namespace Num
variable (k : Cst) (k4 : CstBox) (P : Num)
abbrev T := P.T' + (P.l + 1)
abbrev CellWindowIndex := Fin P.W₀ × Bits (P.T₂ + P.l₂)
abbrev Ls₁ := WindowListIndex (k.a * P.I₁ + 1) (k.a * P.I₁ + 1) P.γ₁ P.kb₁ (P.l + 1) (0 + k.a + 1)
abbrev Sl₁ := Slo (k.a * P.I₁ + 1) (k.a * P.I₁ + 1)
abbrev Wn₁ := P.Ls₁ k ⊕ P.Sl₁ k × Bits (P.l + 1)
abbrev α := 0 + k.K * P.no
abbrev Wn₂ := WindowListIndex (k.a * P.I₂ + 1) (k.a * P.I₂ + 1) P.γ₂ P.kb₂ P.l₂ (P.α k + k.a + 1) ⊕
  Slo (k.a * P.I₂ + 1) (k.a * P.I₂ + 1) × Bits P.l₂
abbrev lay (ε : Bits P.T' × Bits (P.l + 1) ≃+ Bits P.T)
    (ψ : (Bits P.T × Fin (P.H + 1) × Fin P.π → Fin P.b → F) → Bits P.T × Fin (P.H + 1) × Fin P.π →
      Bits P.T × (Fin (P.H + 1) × Fin P.π ⊕ Fin P.Rm))
    (cn : Fin (P.H + 1) × Fin P.π ⊕ Fin P.Rt × Bool ⊕ Fin P.qa ↪ Bits P.T) : CellLayout :=
  ⟨P.T', P.l, P.T, P.H, P.π, P.b, P.Rm, P.Rt, P.qa, P.k₀, ε, P.CellWindowIndex, P.Ls₁ k, P.Sl₁ k, ψ, cn⟩
def i₁ := 1 + k.e * P.I₁
def k₁ := k.e * P.I₂ + 1
def iD := P.i₁ k + (P.H + 1) * P.k₁ k
def Fr : Frame := ⟨fun j => if j = 0 then P.h else if j < P.i₁ k then P.Hb₁ else if j < P.iD k then P.Hb₂ else P.h,
  P.D, P.s, P.Δ, P.D_pos⟩
def n₁ := (0 + 3) ^ 2 * P.y * 2 ^ P.T'
def y₂ := (k.a * P.I₁ + 2) * 2 ^ (k.a * P.I₁ + 1) * P.γ₁ * (k.K * 2 ^ (P.l + 1) * lg (2 ^ (P.l + 1)) * P.q₁ ^ 50)
def mw₁ := (k.a * P.I₁ + 2) * 2 ^ (k.a * P.I₁ + 1) * P.γ₁ *
  ((0 + k.a + 1) * 2 ^ (P.l + 1) + 2 * (k.K * 2 ^ (P.l + 1) * lg (2 ^ (P.l + 1))))
def n₂ := (P.α k + 3) ^ 2 * P.y₂ k * 2 ^ P.T₂
def nR₂ := 2 ^ (k.a * P.I₂) * P.n₂ k
def mw₂ := (k.a * P.I₂ + 2) * 2 ^ (k.a * P.I₂ + 1) * P.γ₂ *
  ((P.α k + k.a + 1) * 2 ^ P.l₂ + 2 * (k.K * 2 ^ P.l₂ * lg (2 ^ P.l₂)))
def q₂ := 10 ^ 5 + 4 * 2 ^ (k.a * P.I₂ + 1) * P.γ₂ + P.kb₂ + (P.α k + k.a + 1) * (P.l₂ + (k.a * P.I₂ + 1))
def cap (b : Bool) := cond b P.cap₁ P.cap₀
def xw := 2 ^ (P.T₂ + P.l₂) * card (P.Wn₁ k)
def sz (b : Bool) := 2 * P.cap b * 2 ^ (k.a * P.I₂ + 1) * (P.q₂ k + 3 * P.Λ) ^ 1020 + P.nR₂ k +
  10 ^ 6 * (P.cap b * card (P.Wn₂ k) + P.xw k + 1) * (P.Λ + P.l₂ + 1) ^ 3
def J₃ := P.W₀ * P.cap₀ + P.Wb * P.cap₁
def sv := card P.CellWindowIndex * card (P.Sl₁ k) * 2 ^ (P.l + 1)
def p₁ : BoxParameters := ⟨0, 0, P.sv k, 0, P.sv k⟩
def p₂ : BoxParameters := ⟨k.e * P.I₂, 0, 10 ^ 6 * (P.W₀ * (P.sz k false + P.cap₀ * card (P.Wn₂ k) + P.nR₂ k + (k.e * P.I₂ + 1) * P.T) +
    P.Wb * (P.sz k true + P.cap₁ * card (P.Wn₂ k) + P.nR₂ k + P.xw k) + (k.e * P.I₂ + 1) * P.T ^ 2) + 2 * P.x₂ * P.T ^ 4,
  P.x₂ * P.T ^ 2, P.W₀ * (P.nR₂ k + P.cap₀ * card (P.Wn₂ k) + 3 * P.T) +
    P.Wb * (P.nR₂ k + P.xw k + P.cap₁ * card (P.Wn₂ k) + 3 * P.T)⟩
def p₃ : BoxParameters := ⟨1, P.J₃ * P.kk, 10 * (P.J₃ * P.kk + 1), 0, P.J₃ * P.kk + 1⟩
def pre : BoxParameters := P.p₁ k + (P.p₂ k + P.p₃)
def ThreeBoxBound := Nat.log 2 P.T + 1
def xb (u : ℕ) : BoxParameters := thickCheckParams k4.C₂ k4.K P.ThreeBoxBound P.v u + ⟨0, 0, 0, P.v / u * (P.T + P.T + P.T) ^ 11, 0⟩
def u₂ := P.nR₂ k + P.xw k
def cb : BoxParameters := ⟨P.lam, P.z ^ 2 * P.lam * k4.K * P.v, P.z ^ 2 * P.lam * k4.K * P.v * (P.kt + 1) ^ 2, 0,
  P.z ^ 2 * P.lam * P.v⟩
def bx : BoxParameters := P.xb k4 (2 ^ (P.l + 1)) + (P.xb k4 (P.u₂ k) + P.cb k4)
def p : BoxParameters := P.bx k k4 + ⟨0, (P.pre k).S + (P.pre k).cm, (P.pre k).s + (P.pre k).S, (P.pre k).α, 0⟩
def r := P.iD k + 1 + (P.H + 1) * (P.p k k4).ep
abbrev SimulatingNetMenu (φ : (Fin (8 * P.n + 8) → F) → SignType × ℤ) : Val :=
  (Val.tabs (P.iD k + 1) ((P.H + 1) * (P.p k k4).ep) φ).sum (Val.tabs 0 (P.iD k + 1) (binaryWeightTable P.d))
end Num

structure Par (k : Cst) (k4 : CstBox) (P : Num) : Prop where
  o1 : 1 ≤ P.I₁
  o2 : 0 + 3 ≤ 2 ^ P.I₁
  o3 : 1 ≤ P.Co
  o4 : k.K * P.Co ≤ P.Co'
  o5 : k.n₀ * (P.Co + P.Co') ^ 3 ≤ P.no
  o6 : P.no ∣ 2 ^ (P.l + 1)
  o7 : k.K * P.no ≤ 2 ^ (P.l + 1)
  o8 : k.K * (P.Co + P.Co') * P.no ≤ P.D₁
  o9 : 1 ≤ P.γ₁
  o10 : P.γ₁ ≤ 2 ^ P.I₁
  o11 : 6561 + k.a * P.I₁ < 2 ^ P.kb₁
  o12 : 2 ^ (k.a * P.I₁ + 1) * P.γ₁ ≤ 2 ^ (P.l + 1)
  o13 : 6561 + k.a * P.I₁ + P.kb₁ ≤ P.q₁
  o14 : 0 + k.a + 1000 ≤ P.q₁
  o15 : P.l + 1 ≤ P.q₁
  o16 : 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.qa) ≤ P.y
  o17 : (0 + 3) ^ 2 * P.y * 2 ^ (k.a * P.I₁) ≤ 2 ^ P.T'
  o18 : 2 ^ (k.a * P.I₁) * P.σ₁ ≤ P.n₁
  o19 : P.c₁ + 1 * (2 ^ (k.a * P.I₁) * P.n₁) * (4 * (k.K * 2 ^ (P.l + 1) * lg (2 ^ (P.l + 1))) + 3) + P.s ≤ P.Hb₁
  o20 : (gadgetUseSizes k.K P.Co P.Co' (P.l + 1)).Fits P.Hb₁ (1 * (2 ^ (k.a * P.I₁) * P.n₁)) P.σ₁
  o21 : 2 * (k.a * (P.I₁ + 2) * P.n₁ + P.γ₁ * (2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.qa) * 2 ^ P.T')) ≤
    2 ^ P.T * ((P.H + 1) * card P.CellWindowIndex) * (2 ^ (k.a * P.I₁ + 1) * P.γ₁)
  y1 : 1 ≤ P.y
  D0 : 0 < P.D₁
  D1 : P.D₁ ≤ P.D
  hH : P.h ≤ P.Hb₁
  HH : P.Hb₁ ≤ P.Hb₂
  l1 : 0 < P.q
  l2 : P.q * (P.H + 1) * 2 ^ (P.T / 2 + 3) ≤ (P.H + 1) * P.π
  l3 : (P.H + 1) * P.π + P.Rt * 2 + P.qa ≤ 2 ^ P.T
  l4 : k.cp * (Nat.log 2 P.q + 1) * (P.H + 1) * ((P.H + 1) * P.π) ≤ P.q * P.Rm
  l5 : P.Rm ≤ (P.H + 1) * P.π
  l6 : P.H + 1 ≤ 2 ^ P.b
  l7 : P.b ≤ P.T
  T0 : 10 ^ 8 ≤ P.T
  b1 : 2 ^ (k.a * P.I₁) * P.n₁ ≤ P.k₀ * 2 ^ P.T
  b2 : k.a * P.n₁ ≤ 2 ^ P.I₁ * (P.Rt * 2 ^ P.T)
  b3 : card (P.Sl₁ k) ≤ 2 ^ P.T
  b4 : (P.k₀ + k.e * P.I₁ + P.Rt + P.qa + (P.H + 1) * (P.π + card P.CellWindowIndex *
      (2 ^ (k.a * P.I₁ + 1) + card (P.Ls₁ k) + card (P.Sl₁ k)) + 1)) * (10 ^ 5 + 4 * 2 ^ (k.a * P.I₁ + 1) * P.γ₁ + P.kb₁ +
      (0 + k.a + 1) * (P.l + 1 + (k.a * P.I₁ + 1)) + 10 * P.T) ^ 1030 ≤ P.xc
  b5 : P.xc ≤ 2 ^ P.T
  i1 : 1 ≤ P.I₂
  i2 : P.α k + 3 ≤ 2 ^ P.I₂
  i3 : 1 ≤ P.Ci
  i4 : k.K * P.Ci ≤ P.Ci'
  i5 : k.n₀ * (P.Ci + P.Ci') ^ 3 ≤ P.ni
  i6 : P.ni ∣ 2 ^ P.l₂
  i7 : k.K * P.ni ≤ 2 ^ P.l₂
  i8 : k.K * (P.Ci + P.Ci') * P.ni ≤ P.D₁
  i9 : 1 ≤ P.γ₂
  i10 : P.γ₂ ≤ 2 ^ P.I₂
  i11 : 6561 + 2 * (k.e * P.I₁) * (4 * 4 ^ P.α k) + k.a * P.I₂ < 2 ^ P.kb₂
  i12 : 1 ≤ P.y₂ k
  i13 : card (P.Wn₁ k) ≤ P.y₂ k
  i14 : (P.α k + 3) ^ 2 * P.y₂ k * 2 ^ (k.a * P.I₂) ≤ 2 ^ P.T₂
  i15 : 2 ^ (k.a * P.I₂) * P.σ₃ ≤ P.n₂ k
  i16 : P.c₂ + P.W₀ * 2 ^ P.T * P.nR₂ k * (4 * (k.K * 2 ^ P.l₂ * lg (2 ^ P.l₂)) + 3) + P.s ≤ P.Hb₂
  i17 : (gadgetUseSizes k.K P.Ci P.Ci' P.l₂).Fits P.Hb₂ (P.W₀ * 2 ^ P.T * P.nR₂ k) P.σ₂
  i18 : 2 * (k.a * (P.I₂ + 2) * P.n₂ k + P.γ₂ * (card (P.Wn₁ k) * 2 ^ P.T₂)) ≤ P.cap₀ * (2 ^ (k.a * P.I₂ + 1) * P.γ₂)
  i19 : 16 * k.a * 2 ^ (k.a * P.I₂) * P.n₂ k ≤ P.cap₁ * 2 ^ (k.a * P.I₂ + 1)
  i20 : ∀ b, 2 * (P.cap b * (2 ^ (k.a * P.I₂ + 1) + card (P.Wn₂ k)) + P.xw k + 1) ≤ 2 ^ P.Λ
  i21 : P.nR₂ k < 2 ^ P.Λ
  i22 : P.q₂ k ≤ 2 ^ P.Λ
  i23 : 2 * (k.e * P.I₂) * P.σ₂ ≤ P.σ₃ * (P.Wb * 2 ^ P.T)
  i24 : (P.W₀ + P.Wb + 1) * P.T ^ 5 ≤ P.x₂
  i25 : P.x₂ ≤ 2 ^ P.T
  i26 : P.W₀ * P.nR₂ k ≤ 2 ^ P.T
  i27 : P.c + P.sv k * 2 ^ P.T ≤ P.c₂
  d1 : P.D₁ * P.mw₂ k + P.mw₂ k < 2 ^ P.d
  d2 : 2 ^ P.d ≤ P.D
  d3 : card (P.Wn₂ k) + (P.iD k + 1) * (P.d + 1) + 3 ≤ P.kk
  d4 : 2 * P.J₃ ≤ P.W₃ * 2 ^ (2 * P.kk)
  d5 : P.c + (P.sv k + (P.p₂ k).S) * 2 ^ P.T + 2 * (P.J₃ * P.kk + 1) * 2 ^ P.T + P.s ≤ P.Hb₂
  x1 : 1 ≤ P.C₀
  x2 : 32 * (k4.x + 1 + 1) * (P.C₀ + k4.β) ≤ P.C₀'
  x3 : k4.n₀ * (P.C₀ + P.C₀') ^ 3 ≤ P.n
  x4 : P.Δ ≤ P.v₀ * 2 ^ P.T
  x5 : 0 < P.n
  x6 : P.n ≤ P.T
  x7 : 256 * k4.C * P.h ≤ P.C₀ * P.v₀ * 2 ^ P.T
  x8 : 512 * k4.C ^ 2 ≤ P.C₀
  x9 : 256 * k4.C ^ 2 * (k4.x + 2) * (P.C₀ + k4.β) ≤ P.C₀'
  x10 : (P.C₀ + P.C₀' + k4.β) * P.n ≤ P.D
  x11 : (P.T + P.T + P.T) ^ k4.C₂ ≤ 2 ^ (P.l + 1)
  x12 : (card P.CellWindowIndex * card (P.Sl₁ k) + (P.π + (P.Rm + (P.Rt * 2 + P.qa)))) * 2 ^ (P.l + 1) ≤ P.v
  x13 : 2 ^ (3 * P.T / 4 + k4.C₂) * 2 ^ (P.l + 1) ≤ P.v
  x14 : k4.C₂ * P.v₀ ≤ P.v
  x15 : k4.C₂ * P.v ≤ 2 ^ P.T
  x16 : (P.T + P.T + P.T) ^ k4.C₂ ≤ P.u₂ k
  x17 : (P.W₀ + P.Wb) * P.u₂ k ≤ P.v
  x18 : 2 ^ (3 * P.T / 4 + k4.C₂) * P.u₂ k ≤ P.v
  x19 : P.kk ≤ P.T
  x20 : P.kk ^ 2 ≤ P.z ^ k4.e'
  x21 : k4.C₃ ≤ P.z
  x22 : (Nat.log 2 P.T + 2) ^ k4.C₃ ≤ P.lam
  x23 : k4.C₃ * (P.n + (Nat.log 2 P.T + 2) ^ 2) ≤ P.kt
  x24 : P.W₃ * 2 ^ (2 * P.kk) * (P.kk + 1) ≤ P.v
  x25 : 2 ^ (P.T / 2 + 2 * P.kk + P.kt) * P.T ^ k4.C₃ ≤ P.v
  x26 : k4.C₃ * P.v₀ ≤ P.v
  x27 : P.z ^ 2 * P.lam * P.v ≤ 2 ^ P.T
  x28 : 2 ≤ P.kk
  fin : ∀ ε ψ cn φ, (∀ v, |(φ v).2| ≤ (P.D : ℤ)) → EndP (P.lay k ε ψ cn) (P.SimulatingNetMenu k k4 φ) (P.Fr k) (P.p k k4) P.y (k.e * P.I₁)
    (P.k₁ k) (P.r k k4) P.h P.h₀ P.xc (k.cp * P.q ^ 2) P.c₁ P.c ((P.pre k).S + (P.pre k).cm) (P.mw₁ k) P.g P.m₁ P.m₃
    P.bb P.w P.sS

end
end AbcFoundations.Diagonal
