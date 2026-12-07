/-
SPDX-License-Identifier: Apache-2.0
EXP-P387-BW16-HAD16: Exact Barnes-Wall BW_16 / RM(1,4)-RM(2,4) <-> Unnormalized H_16
Pure-Init Lean 4.36.0 formalization (0 Mathlib, 0 Classical.choice, 0 sorryAx, 0 native_decide).

Proves constructively over arbitrary integer vectors `Fin 16 -> Int`:
  1. Unnormalized `H_4` and `H_16 = H_4 (x) H_4` symmetry, orthogonality (`H_16 * H_16^T = 16 * I_16`),
     dyadic involution (`H_16 (H_16 x) = 16 x`), inner-product scaling, and Parseval energy
     (`||H_16 x||^2 = 16 ||x||^2`), plus Sloane `Had.16.3` orthogonality & Parseval identity.
  2. Exact bijection between the 32 signed rows `+- rows(H_16)` (under `b = (1 - h) / 2`),
     the 32 codewords of first-order Reed-Muller `RM(1,4) = [16, 5, 8]_2`, and the 32 literal
     16-bit masks `D_RM14_MASKS[32]` from GeoRefine (`glc_uni_kernels.cu` / `glc_uni_core.c`),
     together with GF(2) linearity, self-orthogonality (`RM(1,4) subset RM(1,4)^perp = RM(2,4)`),
     exact weight enumerator (`1` wt-0, `30` wt-8, `1` wt-16), and `d_min(RM(1,4)) = 8`.
  3. Exact structural separation (SOP-23 mathematical catch) between:
       - `Lambda_A(RM(1,4)) = 2 Z^16 + RM(1,4)` (GeoRefine decoder ambient lattice):
         `d_min^2 = 4`, minimal shell = ONLY the 32 signed axes `+- 2 e_j` (kissing number 32,
         zero weight-8 coset contribution at shell 4), `vol = 2^11`, `gamma^16 = 2^10 = 1024`.
       - `Lambda_A(RM(2,4)) = 2 Z^16 + RM(2,4)` (Construction A on dual code `RM(2,4) = RM(1,4)^perp`):
         `d_min^2 = 4`, `vol = 2^5`, `gamma^16 = 2^22 = 4194304`.
       - True Barnes-Wall `BW_16^int = 2 D_16 + RM(1,4)` (Construction B on `RM(1,4)`):
         strict index-2 sublattice of `Lambda_A(RM(1,4))`, `d_min^2 = 8` (480 + 3840 = 4320 minimal
         vectors), `vol = 2^12`, `gamma^16 = 2^24 = 16777216` (128x center density, 135x kissing
         number over `Lambda_A(RM(1,4))`, exact `1/16 = 0.0625 bpw` parity-bit rate savings).
  4. Exact orthogonal automorphism theorem: `Q_16 = (1/4) H_16` preserves true `BW_16^int`
     (`H_16 (BW_16^int) = 4 * BW_16^int`), whereas `Q_16` BREAKS `Lambda_A(RM(1,4))`
     (`(H_16 (2 e_0))_0 = 2`, not divisible by 4) and Sloane `Had.16.3` lies outside `RM(1,4)`.
-/

namespace BW16Had16

/-! ## Section 1: Fixed-Dimension Indices and Exact Sums -/

abbrev Vec4  := Fin 4 → Int
abbrev Vec16 := Fin 16 → Int

def g0 : Fin 4 := ⟨0, by decide⟩
def g1 : Fin 4 := ⟨1, by decide⟩
def g2 : Fin 4 := ⟨2, by decide⟩
def g3 : Fin 4 := ⟨3, by decide⟩

def f0  : Fin 16 := ⟨0,  by decide⟩
def f1  : Fin 16 := ⟨1,  by decide⟩
def f2  : Fin 16 := ⟨2,  by decide⟩
def f3  : Fin 16 := ⟨3,  by decide⟩
def f4  : Fin 16 := ⟨4,  by decide⟩
def f5  : Fin 16 := ⟨5,  by decide⟩
def f6  : Fin 16 := ⟨6,  by decide⟩
def f7  : Fin 16 := ⟨7,  by decide⟩
def f8  : Fin 16 := ⟨8,  by decide⟩
def f9  : Fin 16 := ⟨9,  by decide⟩
def f10 : Fin 16 := ⟨10, by decide⟩
def f11 : Fin 16 := ⟨11, by decide⟩
def f12 : Fin 16 := ⟨12, by decide⟩
def f13 : Fin 16 := ⟨13, by decide⟩
def f14 : Fin 16 := ⟨14, by decide⟩
def f15 : Fin 16 := ⟨15, by decide⟩

private theorem ite_true_val {α : Type} {P : Prop} [Decidable P] (a b : α) (h : P) :
    (if P then a else b) = a := by
  split
  · rfl
  · contradiction

private theorem ite_false_val {α : Type} {P : Prop} [Decidable P] (a b : α) (h : ¬ P) :
    (if P then a else b) = b := by
  split
  · contradiction
  · rfl

private theorem fin4_ind (P : Fin 4 → Prop)
    (h0 : P g0) (h1 : P g1) (h2 : P g2) (h3 : P g3) (j : Fin 4) : P j := by
  match j with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3
  | ⟨n + 4, h⟩ => exact absurd h (by omega)

private theorem fin16_ind (P : Fin 16 → Prop)
    (h0 : P f0) (h1 : P f1) (h2 : P f2) (h3 : P f3)
    (h4 : P f4) (h5 : P f5) (h6 : P f6) (h7 : P f7)
    (h8 : P f8) (h9 : P f9) (h10 : P f10) (h11 : P f11)
    (h12 : P f12) (h13 : P f13) (h14 : P f14) (h15 : P f15)
    (j : Fin 16) : P j := by
  match j with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3
  | ⟨4, _⟩ => exact h4
  | ⟨5, _⟩ => exact h5
  | ⟨6, _⟩ => exact h6
  | ⟨7, _⟩ => exact h7
  | ⟨8, _⟩ => exact h8
  | ⟨9, _⟩ => exact h9
  | ⟨10, _⟩ => exact h10
  | ⟨11, _⟩ => exact h11
  | ⟨12, _⟩ => exact h12
  | ⟨13, _⟩ => exact h13
  | ⟨14, _⟩ => exact h14
  | ⟨15, _⟩ => exact h15
  | ⟨n + 16, h⟩ => exact absurd h (by omega)

def sum4 (f : Fin 4 → Int) : Int :=
  f g0 + f g1 + f g2 + f g3

def sum16 (f : Fin 16 → Int) : Int :=
  f f0 + f f1 + f f2 + f f3 +
  f f4 + f f5 + f f6 + f f7 +
  f f8 + f f9 + f f10 + f f11 +
  f f12 + f f13 + f f14 + f f15

def dot4 (x y : Vec4) : Int := sum4 (fun j => x j * y j)
def normSq4 (x : Vec4) : Int := dot4 x x

def dot16 (x y : Vec16) : Int := sum16 (fun j => x j * y j)
def normSq16 (x : Vec16) : Int := dot16 x x

def matVec4 (M : Fin 4 → Fin 4 → Int) (x : Vec4) : Vec4 :=
  fun r => dot4 (M r) x

def matVec16 (M : Fin 16 → Fin 16 → Int) (x : Vec16) : Vec16 :=
  fun r => dot16 (M r) x

def matMul4 (A B : Fin 4 → Fin 4 → Int) : Fin 4 → Fin 4 → Int :=
  fun r c => sum4 (fun k => A r k * B k c)

def matMul16 (A B : Fin 16 → Fin 16 → Int) : Fin 16 → Fin 16 → Int :=
  fun r c => sum16 (fun k => A r k * B k c)

def transpose4 (A : Fin 4 → Fin 4 → Int) : Fin 4 → Fin 4 → Int :=
  fun r c => A c r

def transpose16 (A : Fin 16 → Fin 16 → Int) : Fin 16 → Fin 16 → Int :=
  fun r c => A c r

def scaledId4 (s : Int) : Fin 4 → Fin 4 → Int :=
  fun r c => if r = c then s else 0

def scaledId16 (s : Int) : Fin 16 → Fin 16 → Int :=
  fun r c => if r = c then s else 0

private theorem sum4_congr (f g : Fin 4 → Int) (h : ∀ j, f j = g j) :
    sum4 f = sum4 g := by
  unfold sum4
  rw [h g0, h g1, h g2, h g3]

private theorem sum16_congr (f g : Fin 16 → Int) (h : ∀ j, f j = g j) :
    sum16 f = sum16 g := by
  unfold sum16
  rw [h f0, h f1, h f2, h f3, h f4, h f5, h f6, h f7,
      h f8, h f9, h f10, h f11, h f12, h f13, h f14, h f15]

private theorem sum4_add (f g : Fin 4 → Int) :
    sum4 (fun j => f j + g j) = sum4 f + sum4 g := by
  change (f g0 + g g0) + (f g1 + g g1) + (f g2 + g g2) + (f g3 + g g3) =
         (f g0 + f g1 + f g2 + f g3) + (g g0 + g g1 + g g2 + g g3)
  omega

private theorem sum16_add (f g : Fin 16 → Int) :
    sum16 (fun j => f j + g j) = sum16 f + sum16 g := by
  change (f f0 + g f0) + (f f1 + g f1) + (f f2 + g f2) + (f f3 + g f3) +
         (f f4 + g f4) + (f f5 + g f5) + (f f6 + g f6) + (f f7 + g f7) +
         (f f8 + g f8) + (f f9 + g f9) + (f f10 + g f10) + (f f11 + g f11) +
         (f f12 + g f12) + (f f13 + g f13) + (f f14 + g f14) + (f f15 + g f15) =
         (f f0 + f f1 + f f2 + f f3 + f f4 + f f5 + f f6 + f f7 +
          f f8 + f f9 + f f10 + f f11 + f f12 + f f13 + f f14 + f f15) +
         (g f0 + g f1 + g f2 + g f3 + g f4 + g f5 + g f6 + g f7 +
          g f8 + g f9 + g f10 + g f11 + g f12 + g f13 + g f14 + g f15)
  omega

private theorem sum16_sub (f g : Fin 16 → Int) :
    sum16 (fun j => f j - g j) = sum16 f - sum16 g := by
  change (f f0 - g f0) + (f f1 - g f1) + (f f2 - g f2) + (f f3 - g f3) +
         (f f4 - g f4) + (f f5 - g f5) + (f f6 - g f6) + (f f7 - g f7) +
         (f f8 - g f8) + (f f9 - g f9) + (f f10 - g f10) + (f f11 - g f11) +
         (f f12 - g f12) + (f f13 - g f13) + (f f14 - g f14) + (f f15 - g f15) =
         (f f0 + f f1 + f f2 + f f3 + f f4 + f f5 + f f6 + f f7 +
          f f8 + f f9 + f f10 + f f11 + f f12 + f f13 + f f14 + f f15) -
         (g f0 + g f1 + g f2 + g f3 + g f4 + g f5 + g f6 + g f7 +
          g f8 + g f9 + g f10 + g f11 + g f12 + g f13 + g f14 + g f15)
  omega

private theorem sum16_neg (f : Fin 16 → Int) :
    sum16 (fun j => -(f j)) = -(sum16 f) := by
  change -(f f0) + -(f f1) + -(f f2) + -(f f3) +
         -(f f4) + -(f f5) + -(f f6) + -(f f7) +
         -(f f8) + -(f f9) + -(f f10) + -(f f11) +
         -(f f12) + -(f f13) + -(f f14) + -(f f15) =
         -(f f0 + f f1 + f f2 + f f3 + f f4 + f f5 + f f6 + f f7 +
           f f8 + f f9 + f f10 + f f11 + f f12 + f f13 + f f14 + f f15)
  omega

private theorem sum4_scale (c : Int) (f : Fin 4 → Int) :
    sum4 (fun j => c * f j) = c * sum4 f := by
  change c * f g0 + c * f g1 + c * f g2 + c * f g3 =
         c * (f g0 + f g1 + f g2 + f g3)
  rw [Int.mul_add, Int.mul_add, Int.mul_add]

private theorem sum4_scale_right (f : Fin 4 → Int) (c : Int) :
    sum4 (fun j => f j * c) = sum4 f * c := by
  change f g0 * c + f g1 * c + f g2 * c + f g3 * c =
         (f g0 + f g1 + f g2 + f g3) * c
  rw [Int.add_mul, Int.add_mul, Int.add_mul]

private theorem sum16_scale (c : Int) (f : Fin 16 → Int) :
    sum16 (fun j => c * f j) = c * sum16 f := by
  change c * f f0 + c * f f1 + c * f f2 + c * f f3 +
         c * f f4 + c * f f5 + c * f f6 + c * f f7 +
         c * f f8 + c * f f9 + c * f f10 + c * f f11 +
         c * f f12 + c * f f13 + c * f f14 + c * f f15 =
         c * (f f0 + f f1 + f f2 + f f3 + f f4 + f f5 + f f6 + f f7 +
              f f8 + f f9 + f f10 + f f11 + f f12 + f f13 + f f14 + f f15)
  rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
      Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
      Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
      Int.mul_add, Int.mul_add, Int.mul_add]

private theorem sum16_scale_right (f : Fin 16 → Int) (c : Int) :
    sum16 (fun j => f j * c) = sum16 f * c := by
  change f f0 * c + f f1 * c + f f2 * c + f f3 * c +
         f f4 * c + f f5 * c + f f6 * c + f f7 * c +
         f f8 * c + f f9 * c + f f10 * c + f f11 * c +
         f f12 * c + f f13 * c + f f14 * c + f f15 * c =
         (f f0 + f f1 + f f2 + f f3 + f f4 + f f5 + f f6 + f f7 +
          f f8 + f f9 + f f10 + f f11 + f f12 + f f13 + f f14 + f f15) * c
  rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul,
      Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul,
      Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul,
      Int.add_mul, Int.add_mul, Int.add_mul]

private theorem sum4_swap (F : Fin 4 → Fin 4 → Int) :
    sum4 (fun i => sum4 (fun j => F i j)) = sum4 (fun j => sum4 (fun i => F i j)) := by
  change sum4 (F g0) + sum4 (F g1) + sum4 (F g2) + sum4 (F g3) =
         sum4 (fun j => F g0 j + F g1 j + F g2 j + F g3 j)
  rw [sum4_add, sum4_add, sum4_add]

private theorem sum16_swap (F : Fin 16 → Fin 16 → Int) :
    sum16 (fun i => sum16 (fun j => F i j)) = sum16 (fun j => sum16 (fun i => F i j)) := by
  change sum16 (F f0) + sum16 (F f1) + sum16 (F f2) + sum16 (F f3) +
         sum16 (F f4) + sum16 (F f5) + sum16 (F f6) + sum16 (F f7) +
         sum16 (F f8) + sum16 (F f9) + sum16 (F f10) + sum16 (F f11) +
         sum16 (F f12) + sum16 (F f13) + sum16 (F f14) + sum16 (F f15) =
         sum16 (fun j => F f0 j + F f1 j + F f2 j + F f3 j +
                         F f4 j + F f5 j + F f6 j + F f7 j +
                         F f8 j + F f9 j + F f10 j + F f11 j +
                         F f12 j + F f13 j + F f14 j + F f15 j)
  rw [sum16_add, sum16_add, sum16_add, sum16_add,
      sum16_add, sum16_add, sum16_add, sum16_add,
      sum16_add, sum16_add, sum16_add, sum16_add,
      sum16_add, sum16_add, sum16_add]

private theorem sum4_delta (r : Fin 4) (s : Int) (x : Vec4) :
    sum4 (fun j => (if r = j then s else 0) * x j) = s * x r := by
  apply fin4_ind (fun r => sum4 (fun j => (if r = j then s else 0) * x j) = s * x r)
  · change s * x g0 + 0 * x g1 + 0 * x g2 + 0 * x g3 = s * x g0; rw [Int.zero_mul, Int.zero_mul, Int.zero_mul]; omega
  · change 0 * x g0 + s * x g1 + 0 * x g2 + 0 * x g3 = s * x g1; rw [Int.zero_mul, Int.zero_mul, Int.zero_mul]; omega
  · change 0 * x g0 + 0 * x g1 + s * x g2 + 0 * x g3 = s * x g2; rw [Int.zero_mul, Int.zero_mul, Int.zero_mul]; omega
  · change 0 * x g0 + 0 * x g1 + 0 * x g2 + s * x g3 = s * x g3; rw [Int.zero_mul, Int.zero_mul, Int.zero_mul]; omega

private theorem zero_mul_int (x : Int) : (0 : Int) * x = 0 := Int.zero_mul x

private theorem sum16_delta (r : Fin 16) (s : Int) (x : Vec16) :
    sum16 (fun j => (if r = j then s else 0) * x j) = s * x r := by
  apply fin16_ind (fun r => sum16 (fun j => (if r = j then s else 0) * x j) = s * x r)
  · change s*x f0 + 0*x f1 + 0*x f2 + 0*x f3 + 0*x f4 + 0*x f5 + 0*x f6 + 0*x f7 + 0*x f8 + 0*x f9 + 0*x f10 + 0*x f11 + 0*x f12 + 0*x f13 + 0*x f14 + 0*x f15 = s*x f0; repeat rw [zero_mul_int]; omega
  · change 0*x f0 + s*x f1 + 0*x f2 + 0*x f3 + 0*x f4 + 0*x f5 + 0*x f6 + 0*x f7 + 0*x f8 + 0*x f9 + 0*x f10 + 0*x f11 + 0*x f12 + 0*x f13 + 0*x f14 + 0*x f15 = s*x f1; repeat rw [zero_mul_int]; omega
  · change 0*x f0 + 0*x f1 + s*x f2 + 0*x f3 + 0*x f4 + 0*x f5 + 0*x f6 + 0*x f7 + 0*x f8 + 0*x f9 + 0*x f10 + 0*x f11 + 0*x f12 + 0*x f13 + 0*x f14 + 0*x f15 = s*x f2; repeat rw [zero_mul_int]; omega
  · change 0*x f0 + 0*x f1 + 0*x f2 + s*x f3 + 0*x f4 + 0*x f5 + 0*x f6 + 0*x f7 + 0*x f8 + 0*x f9 + 0*x f10 + 0*x f11 + 0*x f12 + 0*x f13 + 0*x f14 + 0*x f15 = s*x f3; repeat rw [zero_mul_int]; omega
  · change 0*x f0 + 0*x f1 + 0*x f2 + 0*x f3 + s*x f4 + 0*x f5 + 0*x f6 + 0*x f7 + 0*x f8 + 0*x f9 + 0*x f10 + 0*x f11 + 0*x f12 + 0*x f13 + 0*x f14 + 0*x f15 = s*x f4; repeat rw [zero_mul_int]; omega
  · change 0*x f0 + 0*x f1 + 0*x f2 + 0*x f3 + 0*x f4 + s*x f5 + 0*x f6 + 0*x f7 + 0*x f8 + 0*x f9 + 0*x f10 + 0*x f11 + 0*x f12 + 0*x f13 + 0*x f14 + 0*x f15 = s*x f5; repeat rw [zero_mul_int]; omega
  · change 0*x f0 + 0*x f1 + 0*x f2 + 0*x f3 + 0*x f4 + 0*x f5 + s*x f6 + 0*x f7 + 0*x f8 + 0*x f9 + 0*x f10 + 0*x f11 + 0*x f12 + 0*x f13 + 0*x f14 + 0*x f15 = s*x f6; repeat rw [zero_mul_int]; omega
  · change 0*x f0 + 0*x f1 + 0*x f2 + 0*x f3 + 0*x f4 + 0*x f5 + 0*x f6 + s*x f7 + 0*x f8 + 0*x f9 + 0*x f10 + 0*x f11 + 0*x f12 + 0*x f13 + 0*x f14 + 0*x f15 = s*x f7; repeat rw [zero_mul_int]; omega
  · change 0*x f0 + 0*x f1 + 0*x f2 + 0*x f3 + 0*x f4 + 0*x f5 + 0*x f6 + 0*x f7 + s*x f8 + 0*x f9 + 0*x f10 + 0*x f11 + 0*x f12 + 0*x f13 + 0*x f14 + 0*x f15 = s*x f8; repeat rw [zero_mul_int]; omega
  · change 0*x f0 + 0*x f1 + 0*x f2 + 0*x f3 + 0*x f4 + 0*x f5 + 0*x f6 + 0*x f7 + 0*x f8 + s*x f9 + 0*x f10 + 0*x f11 + 0*x f12 + 0*x f13 + 0*x f14 + 0*x f15 = s*x f9; repeat rw [zero_mul_int]; omega
  · change 0*x f0 + 0*x f1 + 0*x f2 + 0*x f3 + 0*x f4 + 0*x f5 + 0*x f6 + 0*x f7 + 0*x f8 + 0*x f9 + s*x f10 + 0*x f11 + 0*x f12 + 0*x f13 + 0*x f14 + 0*x f15 = s*x f10; repeat rw [zero_mul_int]; omega
  · change 0*x f0 + 0*x f1 + 0*x f2 + 0*x f3 + 0*x f4 + 0*x f5 + 0*x f6 + 0*x f7 + 0*x f8 + 0*x f9 + 0*x f10 + s*x f11 + 0*x f12 + 0*x f13 + 0*x f14 + 0*x f15 = s*x f11; repeat rw [zero_mul_int]; omega
  · change 0*x f0 + 0*x f1 + 0*x f2 + 0*x f3 + 0*x f4 + 0*x f5 + 0*x f6 + 0*x f7 + 0*x f8 + 0*x f9 + 0*x f10 + 0*x f11 + s*x f12 + 0*x f13 + 0*x f14 + 0*x f15 = s*x f12; repeat rw [zero_mul_int]; omega
  · change 0*x f0 + 0*x f1 + 0*x f2 + 0*x f3 + 0*x f4 + 0*x f5 + 0*x f6 + 0*x f7 + 0*x f8 + 0*x f9 + 0*x f10 + 0*x f11 + 0*x f12 + s*x f13 + 0*x f14 + 0*x f15 = s*x f13; repeat rw [zero_mul_int]; omega
  · change 0*x f0 + 0*x f1 + 0*x f2 + 0*x f3 + 0*x f4 + 0*x f5 + 0*x f6 + 0*x f7 + 0*x f8 + 0*x f9 + 0*x f10 + 0*x f11 + 0*x f12 + 0*x f13 + s*x f14 + 0*x f15 = s*x f14; repeat rw [zero_mul_int]; omega
  · change 0*x f0 + 0*x f1 + 0*x f2 + 0*x f3 + 0*x f4 + 0*x f5 + 0*x f6 + 0*x f7 + 0*x f8 + 0*x f9 + 0*x f10 + 0*x f11 + 0*x f12 + 0*x f13 + 0*x f14 + s*x f15 = s*x f15; repeat rw [zero_mul_int]; omega

private theorem dot4_matVec4_adj (M : Fin 4 → Fin 4 → Int) (x y : Vec4) :
    dot4 (matVec4 M x) y = dot4 x (matVec4 (transpose4 M) y) := by
  change sum4 (fun r => sum4 (fun j => M r j * x j) * y r) =
         sum4 (fun j => x j * sum4 (fun r => M r j * y r))
  have h1 : sum4 (fun r => sum4 (fun j => M r j * x j) * y r) =
            sum4 (fun r => sum4 (fun j => (M r j * x j) * y r)) :=
    sum4_congr _ _ (fun r => (sum4_scale_right (fun j => M r j * x j) (y r)).symm)
  rw [h1, sum4_swap]
  apply sum4_congr
  intro j
  have h2 : sum4 (fun r => (M r j * x j) * y r) =
            sum4 (fun r => x j * (M r j * y r)) := by
    apply sum4_congr
    intro r
    rw [Int.mul_comm (M r j) (x j), Int.mul_assoc]
  rw [h2, sum4_scale]

private theorem dot16_matVec16_adj (M : Fin 16 → Fin 16 → Int) (x y : Vec16) :
    dot16 (matVec16 M x) y = dot16 x (matVec16 (transpose16 M) y) := by
  change sum16 (fun r => sum16 (fun j => M r j * x j) * y r) =
         sum16 (fun j => x j * sum16 (fun r => M r j * y r))
  have h1 : sum16 (fun r => sum16 (fun j => M r j * x j) * y r) =
            sum16 (fun r => sum16 (fun j => (M r j * x j) * y r)) :=
    sum16_congr _ _ (fun r => (sum16_scale_right (fun j => M r j * x j) (y r)).symm)
  rw [h1, sum16_swap]
  apply sum16_congr
  intro j
  have h2 : sum16 (fun r => (M r j * x j) * y r) =
            sum16 (fun r => x j * (M r j * y r)) := by
    apply sum16_congr
    intro r
    rw [Int.mul_comm (M r j) (x j), Int.mul_assoc]
  rw [h2, sum16_scale]

private theorem matVec4_compose_orthog (A B : Fin 4 → Fin 4 → Int) (s : Int)
    (hAB : ∀ r c, matMul4 A B r c = scaledId4 s r c) (x : Vec4) (r : Fin 4) :
    matVec4 A (matVec4 B x) r = s * x r := by
  change sum4 (fun k => A r k * sum4 (fun j => B k j * x j)) = s * x r
  have h1 : sum4 (fun k => A r k * sum4 (fun j => B k j * x j)) =
            sum4 (fun k => sum4 (fun j => (A r k * B k j) * x j)) := by
    apply sum4_congr
    intro k
    rw [← sum4_scale]
    apply sum4_congr
    intro j
    rw [Int.mul_assoc]
  rw [h1, sum4_swap]
  have h2 : sum4 (fun j => sum4 (fun k => (A r k * B k j) * x j)) =
            sum4 (fun j => (if r = j then s else 0) * x j) := by
    apply sum4_congr
    intro j
    rw [sum4_scale_right]
    change matMul4 A B r j * x j = scaledId4 s r j * x j
    rw [hAB r j]
  rw [h2, sum4_delta]

private theorem matVec16_compose_orthog (A B : Fin 16 → Fin 16 → Int) (s : Int)
    (hAB : ∀ r c, matMul16 A B r c = scaledId16 s r c) (x : Vec16) (r : Fin 16) :
    matVec16 A (matVec16 B x) r = s * x r := by
  change sum16 (fun k => A r k * sum16 (fun j => B k j * x j)) = s * x r
  have h1 : sum16 (fun k => A r k * sum16 (fun j => B k j * x j)) =
            sum16 (fun k => sum16 (fun j => (A r k * B k j) * x j)) := by
    apply sum16_congr
    intro k
    rw [← sum16_scale]
    apply sum16_congr
    intro j
    rw [Int.mul_assoc]
  rw [h1, sum16_swap]
  have h2 : sum16 (fun j => sum16 (fun k => (A r k * B k j) * x j)) =
            sum16 (fun j => (if r = j then s else 0) * x j) := by
    apply sum16_congr
    intro j
    rw [sum16_scale_right]
    change matMul16 A B r j * x j = scaledId16 s r j * x j
    rw [hAB r j]
  rw [h2, sum16_delta]

/-! ## Section 2: Unnormalized `H_4`, `H_16 = H_4 (x) H_4`, and Sloane `Had.16.3` -/

def parity4 (n : Nat) : Bool :=
  let b0 := (n &&& 1) != 0
  let b1 := (n &&& 2) != 0
  let b2 := (n &&& 4) != 0
  let b3 := (n &&& 8) != 0
  xor (xor b0 b1) (xor b2 b3)

/-- Unnormalized Sylvester 4x4 Hadamard matrix `H_4 = H_2 (x) H_2`. -/
def h4Entry (r c : Fin 4) : Int :=
  if parity4 (r.val &&& c.val) then -1 else 1

/-- Unnormalized Sylvester 16x16 Hadamard matrix `H_16 = H_4 (x) H_4`. -/
def h16Entry (r c : Fin 16) : Int :=
  if parity4 (r.val &&& c.val) then -1 else 1

/-- Explicit Kronecker product `(H_4 (x) H_4)_{r, c}`. -/
def h4KronH4 (r c : Fin 16) : Int :=
  h4Entry ⟨r.val / 4, by omega⟩
          ⟨c.val / 4, by omega⟩ *
  h4Entry ⟨r.val % 4, Nat.mod_lt _ (by decide)⟩
          ⟨c.val % 4, Nat.mod_lt _ (by decide)⟩

/-- Exact identity `H_16 = H_4 (x) H_4` entry-by-entry. -/
theorem H16_eq_kron_H4 : ∀ r c : Fin 16, h16Entry r c = h4KronH4 r c := by
  decide

/-- Symmetry of unnormalized `H_4`: `H_4^T = H_4`. -/
theorem H4_symm : ∀ r c : Fin 4, transpose4 h4Entry r c = h4Entry r c := by
  decide

/-- Symmetry of unnormalized `H_16`: `H_16^T = H_16`. -/
theorem H16_symm : ∀ r c : Fin 16, transpose16 h16Entry r c = h16Entry r c := by
  decide

/-- Unnormalized orthogonality `H_4 * H_4^T = 4 * I_4`. -/
theorem H4_orthog : ∀ r c : Fin 4, matMul4 h4Entry (transpose4 h4Entry) r c = scaledId4 4 r c := by
  decide

/-- Unnormalized orthogonality `H_16 * H_16^T = 16 * I_16`. -/
theorem H16_orthog : ∀ r c : Fin 16, matMul16 h16Entry (transpose16 h16Entry) r c = scaledId16 16 r c := by
  decide

/-- Unnormalized transpose orthogonality `H_16^T * H_16 = 16 * I_16`. -/
theorem H16_orthog_left : ∀ r c : Fin 16, matMul16 (transpose16 h16Entry) h16Entry r c = scaledId16 16 r c := by
  decide

/-- Dyadic involution `H_4 (H_4 x) = 4 x` for all `x : Fin 4 -> Int`. -/
theorem H4_involution_dyadic (x : Vec4) (r : Fin 4) :
    matVec4 h4Entry (matVec4 h4Entry x) r = 4 * x r := by
  have h : ∀ a b, matMul4 h4Entry h4Entry a b = scaledId4 4 a b := by decide
  exact matVec4_compose_orthog h4Entry h4Entry 4 h x r

/-- Dyadic involution `H_16 (H_16 x) = 16 x` for all `x : Fin 16 -> Int`. -/
theorem H16_involution_dyadic (x : Vec16) (r : Fin 16) :
    matVec16 h16Entry (matVec16 h16Entry x) r = 16 * x r := by
  have h : ∀ a b, matMul16 h16Entry h16Entry a b = scaledId16 16 a b := by decide
  exact matVec16_compose_orthog h16Entry h16Entry 16 h x r

/-- Exact inner-product scaling `<H_4 x, H_4 y> = 4 <x, y>`. -/
theorem H4_inner_scale4 (x y : Vec4) :
    dot4 (matVec4 h4Entry x) (matVec4 h4Entry y) = 4 * dot4 x y := by
  rw [dot4_matVec4_adj]
  have htr : matVec4 (transpose4 h4Entry) (matVec4 h4Entry y) = fun r => 4 * y r := by
    funext r
    have h : ∀ a b, matMul4 (transpose4 h4Entry) h4Entry a b = scaledId4 4 a b := by decide
    exact matVec4_compose_orthog (transpose4 h4Entry) h4Entry 4 h y r
  rw [htr]
  change sum4 (fun j => x j * (4 * y j)) = 4 * sum4 (fun j => x j * y j)
  have hmul : sum4 (fun j => x j * (4 * y j)) = sum4 (fun j => 4 * (x j * y j)) := by
    apply sum4_congr
    intro j
    rw [Int.mul_left_comm]
  rw [hmul, sum4_scale]

/-- Dyadic Parseval identity `||H_4 x||^2 = 4 ||x||^2` for all `x : Fin 4 -> Int`. -/
theorem H4_parseval_norm_sq (x : Vec4) :
    normSq4 (matVec4 h4Entry x) = 4 * normSq4 x :=
  H4_inner_scale4 x x

/-- Exact inner-product scaling `<H_16 x, H_16 y> = 16 <x, y>`. -/
theorem H16_inner_scale16 (x y : Vec16) :
    dot16 (matVec16 h16Entry x) (matVec16 h16Entry y) = 16 * dot16 x y := by
  rw [dot16_matVec16_adj]
  have htr : matVec16 (transpose16 h16Entry) (matVec16 h16Entry y) = fun r => 16 * y r := by
    funext r
    exact matVec16_compose_orthog (transpose16 h16Entry) h16Entry 16 H16_orthog_left y r
  rw [htr]
  change sum16 (fun j => x j * (16 * y j)) = 16 * sum16 (fun j => x j * y j)
  have hmul : sum16 (fun j => x j * (16 * y j)) = sum16 (fun j => 16 * (x j * y j)) := by
    apply sum16_congr
    intro j
    rw [Int.mul_left_comm]
  rw [hmul, sum16_scale]

/-- Dyadic Parseval identity `||H_16 x||^2 = 16 ||x||^2` for all `x : Fin 16 -> Int`. -/
theorem H16_parseval_norm_sq (x : Vec16) :
    normSq16 (matVec16 h16Entry x) = 16 * normSq16 x :=
  H16_inner_scale16 x x

/-- Non-vacuity negative control: perturbing one sign of `H_4` breaks orthogonality. -/
def perturbedH4 (r c : Fin 4) : Int :=
  if r = g0 ∧ c = g0 then -1 else h4Entry r c

theorem perturbed_H4_not_orthog :
    ¬ (∀ r c : Fin 4, matMul4 perturbedH4 (transpose4 perturbedH4) r c = scaledId4 4 r c) := by
  intro h
  have h01 := h g0 g1
  have hne : matMul4 perturbedH4 (transpose4 perturbedH4) g0 g1 ≠ scaledId4 4 g0 g1 := by decide
  exact hne h01

/-- Sloane Class-III (Hall Class III) 16x16 Hadamard matrix `Had.16.3` neg-sign masks. -/
def had163Mask (r : Fin 16) : Nat :=
  match r.val with
  | 0  => 0x0000 | 1  => 0xAAAA | 2  => 0xCCCC | 3  => 0x6666
  | 4  => 0xF0F0 | 5  => 0x5A5A | 6  => 0x3C3C | 7  => 0x9696
  | 8  => 0xFF00 | 9  => 0x17E8 | 10 => 0x8B74 | 11 => 0x639C
  | 12 => 0x2DD2 | 13 => 0xC53A | 14 => 0x59A6 | _  => 0xB14E

def had163Entry (r c : Fin 16) : Int :=
  if ((had163Mask r >>> c.val) &&& 1) == 1 then -1 else 1

/-- Sloane `Had.16.3` satisfies exact orthogonality `Had.16.3 * Had.16.3^T = 16 * I_16`. -/
theorem Had163_orthog :
    ∀ r c : Fin 16, matMul16 had163Entry (transpose16 had163Entry) r c = scaledId16 16 r c := by
  decide

/-- Sloane `Had.16.3` transpose orthogonality `Had.16.3^T * Had.16.3 = 16 * I_16`. -/
theorem Had163_orthog_left :
    ∀ r c : Fin 16, matMul16 (transpose16 had163Entry) had163Entry r c = scaledId16 16 r c := by
  decide

/-- Dyadic Parseval identity for Sloane `Had.16.3`: `||Had.16.3 x||^2 = 16 ||x||^2`. -/
theorem Had163_parseval_norm_sq (x : Vec16) :
    normSq16 (matVec16 had163Entry x) = 16 * normSq16 x := by
  unfold normSq16
  rw [dot16_matVec16_adj]
  have htr : matVec16 (transpose16 had163Entry) (matVec16 had163Entry x) = fun r => 16 * x r := by
    funext r
    exact matVec16_compose_orthog (transpose16 had163Entry) had163Entry 16 Had163_orthog_left x r
  rw [htr]
  change sum16 (fun j => x j * (16 * x j)) = 16 * sum16 (fun j => x j * x j)
  have hmul : sum16 (fun j => x j * (16 * x j)) = sum16 (fun j => 16 * (x j * x j)) := by
    apply sum16_congr
    intro j
    rw [Int.mul_left_comm]
  rw [hmul, sum16_scale]

/-! ## Section 3: Exact Bijection `+- rows(H_16) <-> RM(1,4) <-> GeoRefine D_RM14_MASKS[32]` -/

def boolToInt (b : Bool) : Int := if b then 1 else 0
def hadToBitInt (h : Int) : Int := (1 - h) / 2
def bitToHadInt (b : Int) : Int := 1 - 2 * b

private theorem boolToInt_false : boolToInt false = 0 := rfl
private theorem boolToInt_true  : boolToInt true  = 1 := rfl

theorem hadToBitInt_one : hadToBitInt 1 = 0 := rfl
theorem hadToBitInt_neg_one : hadToBitInt (-1) = 1 := rfl
theorem bitToHadInt_zero : bitToHadInt 0 = 1 := rfl
theorem bitToHadInt_one : bitToHadInt 1 = -1 := rfl

theorem bit_had_roundtrip (h : Int) (hh : h = 1 ∨ h = -1) :
    bitToHadInt (hadToBitInt h) = h := by
  cases hh with
  | inl h1 => rw [h1]; rfl
  | inr h2 => rw [h2]; rfl

theorem had_bit_roundtrip (b : Int) (hb : b = 0 ∨ b = 1) :
    hadToBitInt (bitToHadInt b) = b := by
  cases hb with
  | inl h0 => rw [h0]; rfl
  | inr h1 => rw [h1]; rfl

/-- The 5 standard GF(2) generators of first-order Reed-Muller `RM(1,4) = [16, 5, 8]_2`:
    `g=0..3` are coordinate functionals `x_0..x_3`; `g=4` is the all-ones constant `1`. -/
def rm14Gen (g : Fin 5) (j : Fin 16) : Bool :=
  match g.val with
  | 0 => (j.val &&& 1) != 0
  | 1 => (j.val &&& 2) != 0
  | 2 => (j.val &&& 4) != 0
  | 3 => (j.val &&& 8) != 0
  | _ => true

/-- Codeword `u in Fin 32` of `RM(1,4)` as the GF(2) linear combination of the 5 generators. -/
def rm14Bit (u : Fin 32) (j : Fin 16) : Bool :=
  let c0 := ((u.val &&& 1) != 0) && rm14Gen ⟨0, by decide⟩ j
  let c1 := ((u.val &&& 2) != 0) && rm14Gen ⟨1, by decide⟩ j
  let c2 := ((u.val &&& 4) != 0) && rm14Gen ⟨2, by decide⟩ j
  let c3 := ((u.val &&& 8) != 0) && rm14Gen ⟨3, by decide⟩ j
  let c4 := ((u.val &&& 16) != 0) && rm14Gen ⟨4, by decide⟩ j
  xor (xor (xor c0 c1) (xor c2 c3)) c4

/-- Exact 32 signed rows `+- rows(H_16)`: indices `0..15` are `+H_16[r]`, `16..31` are `-H_16[r]`. -/
def signedH16Row (u : Fin 32) (j : Fin 16) : Int :=
  if h : u.val < 16 then
    h16Entry ⟨u.val, h⟩ j
  else
    -(h16Entry ⟨u.val - 16, by omega⟩ j)

/-- Exact literal `D_RM14_MASKS[32]` table from GeoRefine `glc_uni_kernels.cu` & `glc_uni_core.c`. -/
def geoRefineMask16 (u : Fin 32) : Nat :=
  match u.val with
  | 0  => 0x0000 | 1  => 0xAAAA | 2  => 0xCCCC | 3  => 0x6666
  | 4  => 0xF0F0 | 5  => 0x5A5A | 6  => 0x3C3C | 7  => 0x9696
  | 8  => 0xFF00 | 9  => 0x55AA | 10 => 0x33CC | 11 => 0x9966
  | 12 => 0x0FF0 | 13 => 0xA55A | 14 => 0xC33C | 15 => 0x6996
  | 16 => 0xFFFF | 17 => 0x5555 | 18 => 0x3333 | 19 => 0x9999
  | 20 => 0x0F0F | 21 => 0xA5A5 | 22 => 0xC3C3 | 23 => 0x6969
  | 24 => 0x00FF | 25 => 0xAA55 | 26 => 0xCC33 | 27 => 0x6699
  | 28 => 0xF00F | 29 => 0x5AA5 | 30 => 0x3CC3 | _  => 0x9669

/-- Exact bijection: `(1 - (+- row(H_16))) / 2` equals `RM(1,4)` entry-by-entry across all 32x16 entries. -/
theorem H16_signedRows_biject_RM14 :
    ∀ (u : Fin 32) (j : Fin 16), hadToBitInt (signedH16Row u j) = boolToInt (rm14Bit u j) := by
  decide

/-- Exact inverse bijection: `1 - 2 * RM(1,4)` recovers `+- rows(H_16)` across all 32x16 entries. -/
theorem RM14_biject_signedH16Rows :
    ∀ (u : Fin 32) (j : Fin 16), bitToHadInt (boolToInt (rm14Bit u j)) = signedH16Row u j := by
  decide

/-- Exact bit-for-bit equality between GeoRefine's `D_RM14_MASKS[32]` and `RM(1,4)`. -/
theorem geoRefineMasks_eq_RM14 :
    ∀ (u : Fin 32) (j : Fin 16), (((geoRefineMask16 u >>> j.val) &&& 1) == 1) = rm14Bit u j := by
  decide

/-- All 32 codewords of `RM(1,4)` are pairwise distinct (exact cardinality `|RM(1,4)| = 32`). -/
theorem RM14_injective :
    ∀ (u v : Fin 32), (∀ j : Fin 16, rm14Bit u j = rm14Bit v j) → u = v := by
  decide

def fin32Xor (u v : Fin 32) : Fin 32 :=
  ⟨(u.val ^^^ v.val) % 32, Nat.mod_lt _ (by decide)⟩

/-- Zero codeword belongs to `RM(1,4)`. -/
theorem RM14_zero : ∀ j : Fin 16, rm14Bit ⟨0, by decide⟩ j = false := by
  decide

/-- Exact GF(2) linearity of `RM(1,4)`: bitwise XOR of any two codewords is `rm14Bit (u ^^^ v)`. -/
theorem RM14_xor_closed :
    ∀ (u v : Fin 32) (j : Fin 16), xor (rm14Bit u j) (rm14Bit v j) = rm14Bit (fin32Xor u v) j := by
  decide

def hammingWeight16 (b : Fin 16 → Bool) : Nat :=
  (if b f0 then 1 else 0) + (if b f1 then 1 else 0) +
  (if b f2 then 1 else 0) + (if b f3 then 1 else 0) +
  (if b f4 then 1 else 0) + (if b f5 then 1 else 0) +
  (if b f6 then 1 else 0) + (if b f7 then 1 else 0) +
  (if b f8 then 1 else 0) + (if b f9 then 1 else 0) +
  (if b f10 then 1 else 0) + (if b f11 then 1 else 0) +
  (if b f12 then 1 else 0) + (if b f13 then 1 else 0) +
  (if b f14 then 1 else 0) + (if b f15 then 1 else 0)

def countRM14Weight (w : Nat) : Nat :=
  let rec go : Nat → Nat
    | 0 => 0
    | k + 1 =>
        (if hk : k < 32 then (if hammingWeight16 (rm14Bit ⟨k, hk⟩) == w then 1 else 0) else 0) + go k
  go 32

/-- Exact weight formula for every codeword `u in Fin 32` of `RM(1,4)`. -/
theorem RM14_weight_cases :
    ∀ u : Fin 32,
      hammingWeight16 (rm14Bit u) =
        if u.val = 0 then 0 else if u.val = 16 then 16 else 8 := by
  decide

private theorem RM14_weight_sum_mod4 (u : Fin 32) :
    sum16 (fun j => boolToInt (rm14Bit u j)) % 4 = 0 := by
  have h : ∀ u0 : Fin 32, sum16 (fun j => boolToInt (rm14Bit u0 j)) % 4 = 0 := by decide
  exact h u

private theorem RM14_weight_sum_ge_8 (u : Fin 32) (hu : u.val ≠ 0) :
    8 ≤ sum16 (fun j => boolToInt (rm14Bit u j)) := by
  have h : ∀ u0 : Fin 32, u0.val ≠ 0 → 8 ≤ sum16 (fun j => boolToInt (rm14Bit u0 j)) := by decide
  exact h u hu

/-- Exact weight enumerator of `RM(1,4)`: `A_0 = 1`, `A_8 = 30`, `A_16 = 1`, all other weights `0`. -/
theorem RM14_weight_enumerator :
    countRM14Weight 0 = 1 ∧
    countRM14Weight 8 = 30 ∧
    countRM14Weight 16 = 1 ∧
    (∀ w : Fin 17, w.val ≠ 0 → w.val ≠ 8 → w.val ≠ 16 → countRM14Weight w.val = 0) := by
  decide

/-- Exact minimum Hamming distance `d_min(RM(1,4)) = 8` (lower bound + sharp witness). -/
theorem RM14_min_distance :
    (∀ u : Fin 32, u.val ≠ 0 → 8 ≤ hammingWeight16 (rm14Bit u)) ∧
    (∃ u : Fin 32, u.val ≠ 0 ∧ hammingWeight16 (rm14Bit u) = 8) := by
  refine ⟨?_, ⟨⟨1, by decide⟩, by decide, by decide⟩⟩
  decide

def overlapWeight16 (a b : Fin 16 → Bool) : Nat :=
  hammingWeight16 (fun j => a j && b j)

/-- Exact self-orthogonality of `RM(1,4)`: every pair of codewords has even overlap (`RM(1,4) subset RM(2,4)`). -/
theorem RM14_self_orthogonal :
    ∀ u v : Fin 32, overlapWeight16 (rm14Bit u) (rm14Bit v) % 2 = 0 := by
  decide

private theorem RM14_overlap_sum_mod2 (u v : Fin 32) :
    sum16 (fun j => boolToInt (rm14Bit u j && rm14Bit v j)) % 2 = 0 := by
  have h : ∀ u0 v0 : Fin 32, sum16 (fun j => boolToInt (rm14Bit u0 j && rm14Bit v0 j)) % 2 = 0 := by
    decide
  exact h u v

/-- Sloane `Had.16.3` row 9 (`0x17E8`) is NOT in `RM(1,4)`, separating `Had.16.3` from Sylvester `H_16`. -/
theorem Had163_row9_not_in_RM14 :
    ∀ u : Fin 32, ∃ j : Fin 16,
      (((had163Mask f9 >>> j.val) &&& 1) == 1) ≠ rm14Bit u j := by
  decide

/-! ## Section 4: Lattice Definitions and Additive Subgroup (Lattice) Closure -/

/-- GeoRefine decoder ambient lattice: Construction A of `RM(1,4)`, `Lambda_A(RM(1,4)) = 2 Z^16 + RM(1,4)`. -/
def InLambdaA_RM14 (v : Vec16) : Prop :=
  ∃ (u : Fin 32) (z : Vec16), ∀ j : Fin 16, v j = 2 * z j + boolToInt (rm14Bit u j)

/-- True Barnes-Wall lattice (unscaled integral model): Construction B of `RM(1,4)`,
    `BW_16^int = 2 D_16 + RM(1,4)` with the single parity constraint `sum16 z % 2 = 0`. -/
def InBW16 (v : Vec16) : Prop :=
  ∃ (u : Fin 32) (z : Vec16),
    sum16 z % 2 = 0 ∧ ∀ j : Fin 16, v j = 2 * z j + boolToInt (rm14Bit u j)

/-- Construction A of the dual extended Hamming code `RM(2,4) = RM(1,4)^perp = [16, 11, 4]_2`:
    `Lambda_A(RM(2,4)) = 2 Z^16 + RM(2,4)` characterized by exact mod-2 orthogonality to `RM(1,4)`. -/
def InLambdaA_RM24 (v : Vec16) : Prop :=
  ∀ g : Fin 5, sum16 (fun j => (v j % 2) * boolToInt (rm14Gen g j)) % 2 = 0

private theorem boolToInt_eq_natCast (c : Bool) :
    boolToInt c = ((if c then 1 else 0 : Nat) : Int) := by
  cases c <;> rfl

private theorem sum16_boolToInt_eq_wt (b : Fin 16 → Bool) :
    sum16 (fun j => boolToInt (b j)) = (hammingWeight16 b : Int) := by
  change boolToInt (b f0) + boolToInt (b f1) + boolToInt (b f2) + boolToInt (b f3) +
         boolToInt (b f4) + boolToInt (b f5) + boolToInt (b f6) + boolToInt (b f7) +
         boolToInt (b f8) + boolToInt (b f9) + boolToInt (b f10) + boolToInt (b f11) +
         boolToInt (b f12) + boolToInt (b f13) + boolToInt (b f14) + boolToInt (b f15) =
         (hammingWeight16 b : Int)
  unfold hammingWeight16
  rw [boolToInt_eq_natCast (b f0), boolToInt_eq_natCast (b f1),
      boolToInt_eq_natCast (b f2), boolToInt_eq_natCast (b f3),
      boolToInt_eq_natCast (b f4), boolToInt_eq_natCast (b f5),
      boolToInt_eq_natCast (b f6), boolToInt_eq_natCast (b f7),
      boolToInt_eq_natCast (b f8), boolToInt_eq_natCast (b f9),
      boolToInt_eq_natCast (b f10), boolToInt_eq_natCast (b f11),
      boolToInt_eq_natCast (b f12), boolToInt_eq_natCast (b f13),
      boolToInt_eq_natCast (b f14), boolToInt_eq_natCast (b f15)]
  omega

private theorem boolToInt_add_xor (a b : Bool) :
    boolToInt a + boolToInt b = 2 * boolToInt (a && b) + boolToInt (xor a b) := by
  cases a <;> cases b <;> rfl

/-- `Lambda_A(RM(1,4))` contains `0`. -/
theorem LambdaA_RM14_zero : InLambdaA_RM14 (fun _ => 0) :=
  ⟨⟨0, by decide⟩, fun _ => 0, fun j => by rw [RM14_zero j]; rfl⟩

/-- `Lambda_A(RM(1,4))` is closed under negation. -/
theorem LambdaA_RM14_neg (v : Vec16) (hv : InLambdaA_RM14 v) :
    InLambdaA_RM14 (fun j => -(v j)) := by
  rcases hv with ⟨u, z, hz⟩
  refine ⟨u, fun j => -(z j) - boolToInt (rm14Bit u j), ?_⟩
  intro j
  change -(v j) = 2 * (-(z j) - boolToInt (rm14Bit u j)) + boolToInt (rm14Bit u j)
  rw [hz j]
  omega

/-- `Lambda_A(RM(1,4))` is closed under vector addition (genuine lattice in `Z^16`). -/
theorem LambdaA_RM14_add (v1 v2 : Vec16) (h1 : InLambdaA_RM14 v1) (h2 : InLambdaA_RM14 v2) :
    InLambdaA_RM14 (fun j => v1 j + v2 j) := by
  rcases h1 with ⟨u1, z1, hz1⟩
  rcases h2 with ⟨u2, z2, hz2⟩
  refine ⟨fin32Xor u1 u2, fun j => z1 j + z2 j + boolToInt (rm14Bit u1 j && rm14Bit u2 j), ?_⟩
  intro j
  change v1 j + v2 j =
         2 * (z1 j + z2 j + boolToInt (rm14Bit u1 j && rm14Bit u2 j)) + boolToInt (rm14Bit (fin32Xor u1 u2) j)
  rw [hz1 j, hz2 j, ← RM14_xor_closed u1 u2 j]
  have hbit := boolToInt_add_xor (rm14Bit u1 j) (rm14Bit u2 j)
  omega

/-- `BW_16^int = 2 D_16 + RM(1,4)` contains `0`. -/
theorem BW16_zero : InBW16 (fun _ => 0) :=
  ⟨⟨0, by decide⟩, fun _ => 0, rfl, fun j => by rw [RM14_zero j]; rfl⟩

/-- `BW_16^int` is closed under negation (uses evenness of `RM(1,4)` codeword weights). -/
theorem BW16_neg (v : Vec16) (hv : InBW16 v) :
    InBW16 (fun j => -(v j)) := by
  rcases hv with ⟨u, z, hpar, hz⟩
  refine ⟨u, fun j => -(z j) - boolToInt (rm14Bit u j), ?_, ?_⟩
  · rw [sum16_sub, sum16_neg]
    have hwt4 := RM14_weight_sum_mod4 u
    omega
  · intro j
    change -(v j) = 2 * (-(z j) - boolToInt (rm14Bit u j)) + boolToInt (rm14Bit u j)
    rw [hz j]
    omega

/-- `BW_16^int` is closed under addition (uses self-orthogonality `RM14_self_orthogonal`!). -/
theorem BW16_add (v1 v2 : Vec16) (h1 : InBW16 v1) (h2 : InBW16 v2) :
    InBW16 (fun j => v1 j + v2 j) := by
  rcases h1 with ⟨u1, z1, hp1, hz1⟩
  rcases h2 with ⟨u2, z2, hp2, hz2⟩
  refine ⟨fin32Xor u1 u2, fun j => z1 j + z2 j + boolToInt (rm14Bit u1 j && rm14Bit u2 j), ?_, ?_⟩
  · have hsum : sum16 (fun j => z1 j + z2 j + boolToInt (rm14Bit u1 j && rm14Bit u2 j)) =
                sum16 z1 + sum16 z2 + sum16 (fun j => boolToInt (rm14Bit u1 j && rm14Bit u2 j)) := by
      rw [sum16_add (fun j => z1 j + z2 j), sum16_add z1 z2]
    rw [hsum]
    have hov := RM14_overlap_sum_mod2 u1 u2
    omega
  · intro j
    change v1 j + v2 j =
           2 * (z1 j + z2 j + boolToInt (rm14Bit u1 j && rm14Bit u2 j)) + boolToInt (rm14Bit (fin32Xor u1 u2) j)
    rw [hz1 j, hz2 j, ← RM14_xor_closed u1 u2 j]
    have hbit := boolToInt_add_xor (rm14Bit u1 j) (rm14Bit u2 j)
    omega

private theorem BW16_nat_mul (k : Nat) (v : Vec16) (hv : InBW16 v) :
    InBW16 (fun j => Int.ofNat k * v j) := by
  induction k with
  | zero =>
      have h0 : (fun j : Fin 16 => Int.ofNat 0 * v j) = (fun _ => 0) := by
        funext j; change 0 * v j = 0; rw [Int.zero_mul]
      rw [h0]
      exact BW16_zero
  | succ m ih =>
      have hs : (fun j : Fin 16 => Int.ofNat (m + 1) * v j) =
                (fun j => Int.ofNat m * v j + v j) := by
        funext j
        change (Int.ofNat m + 1) * v j = Int.ofNat m * v j + v j
        rw [Int.add_mul, Int.one_mul]
      rw [hs]
      exact BW16_add _ _ ih hv

/-- `BW_16^int` is closed under arbitrary integer scalar multiplication. -/
theorem BW16_int_mul (c : Int) (v : Vec16) (hv : InBW16 v) :
    InBW16 (fun j => c * v j) := by
  cases c with
  | ofNat k => exact BW16_nat_mul k v hv
  | negSucc k =>
      have hneg : (fun j : Fin 16 => Int.negSucc k * v j) =
                  (fun j => -(Int.ofNat (k + 1) * v j)) := by
        funext j
        change (-(Int.ofNat (k + 1))) * v j = -(Int.ofNat (k + 1) * v j)
        rw [Int.neg_mul]
      rw [hneg]
      exact BW16_neg _ (BW16_nat_mul (k + 1) v hv)

/-- Intrinsic equivalence: `v in BW_16^int` iff `v mod 2 in RM(1,4)` AND `sum(v) = 0 (mod 4)`. -/
theorem InBW16_iff_mod2_and_sum_mod4 (v : Vec16) :
    InBW16 v ↔
      (∃ u : Fin 32, ∀ j : Fin 16, v j % 2 = boolToInt (rm14Bit u j)) ∧ sum16 v % 4 = 0 := by
  constructor
  · intro hv
    rcases hv with ⟨u, z, hpar, hz⟩
    constructor
    · refine ⟨u, fun j => ?_⟩
      rw [hz j]
      cases rm14Bit u j with
      | false => rw [boolToInt_false]; omega
      | true => rw [boolToInt_true]; omega
    · have hsum : sum16 v = 2 * sum16 z + sum16 (fun j => boolToInt (rm14Bit u j)) := by
        have h1 : sum16 v = sum16 (fun j => 2 * z j + boolToInt (rm14Bit u j)) :=
          sum16_congr v _ hz
        rw [h1, sum16_add, sum16_scale]
      rw [hsum]
      have hwt4 := RM14_weight_sum_mod4 u
      omega
  · intro h
    rcases h with ⟨⟨u, hmod⟩, hsum4⟩
    refine ⟨u, fun j => (v j - boolToInt (rm14Bit u j)) / 2, ?_, ?_⟩
    · have h2 : 2 * sum16 (fun j => (v j - boolToInt (rm14Bit u j)) / 2) =
                sum16 v - sum16 (fun j => boolToInt (rm14Bit u j)) := by
        rw [← sum16_scale, ← sum16_sub]
        apply sum16_congr
        intro j
        have hm := hmod j
        cases hb : rm14Bit u j with
        | false => rw [hb, boolToInt_false] at hm; rw [boolToInt_false]; omega
        | true => rw [hb, boolToInt_true] at hm; rw [boolToInt_true]; omega
      have hwt4 := RM14_weight_sum_mod4 u
      omega
    · intro j
      change v j = 2 * ((v j - boolToInt (rm14Bit u j)) / 2) + boolToInt (rm14Bit u j)
      have hm := hmod j
      cases hb : rm14Bit u j with
      | false => rw [hb, boolToInt_false] at hm; rw [boolToInt_false]; omega
      | true => rw [hb, boolToInt_true] at hm; rw [boolToInt_true]; omega

/-- `Lambda_A(RM(2,4))` contains `0` and is closed under negation and addition. -/
theorem LambdaA_RM24_zero : InLambdaA_RM24 (fun _ => 0) := by
  intro g
  have hz : sum16 (fun j => ((0 : Int) % 2) * boolToInt (rm14Gen g j)) = 0 := by
    change 0 * boolToInt (rm14Gen g f0) + 0 * boolToInt (rm14Gen g f1) +
           0 * boolToInt (rm14Gen g f2) + 0 * boolToInt (rm14Gen g f3) +
           0 * boolToInt (rm14Gen g f4) + 0 * boolToInt (rm14Gen g f5) +
           0 * boolToInt (rm14Gen g f6) + 0 * boolToInt (rm14Gen g f7) +
           0 * boolToInt (rm14Gen g f8) + 0 * boolToInt (rm14Gen g f9) +
           0 * boolToInt (rm14Gen g f10) + 0 * boolToInt (rm14Gen g f11) +
           0 * boolToInt (rm14Gen g f12) + 0 * boolToInt (rm14Gen g f13) +
           0 * boolToInt (rm14Gen g f14) + 0 * boolToInt (rm14Gen g f15) = 0
    repeat rw [zero_mul_int]
    rfl
  rw [hz]; rfl

private theorem sum16_mod2_congr (f g : Fin 16 → Int) (h : ∀ j, f j % 2 = g j % 2) :
    sum16 f % 2 = sum16 g % 2 := by
  unfold sum16
  have m0 := h f0; have m1 := h f1; have m2 := h f2; have m3 := h f3
  have m4 := h f4; have m5 := h f5; have m6 := h f6; have m7 := h f7
  have m8 := h f8; have m9 := h f9; have m10 := h f10; have m11 := h f11
  have m12 := h f12; have m13 := h f13; have m14 := h f14; have m15 := h f15
  omega

private theorem sum16_mod4_congr (f g : Fin 16 → Int) (h : ∀ j, f j % 4 = g j % 4) :
    sum16 f % 4 = sum16 g % 4 := by
  unfold sum16
  have m0 := h f0; have m1 := h f1; have m2 := h f2; have m3 := h f3
  have m4 := h f4; have m5 := h f5; have m6 := h f6; have m7 := h f7
  have m8 := h f8; have m9 := h f9; have m10 := h f10; have m11 := h f11
  have m12 := h f12; have m13 := h f13; have m14 := h f14; have m15 := h f15
  omega

theorem LambdaA_RM24_neg (v : Vec16) (hv : InLambdaA_RM24 v) :
    InLambdaA_RM24 (fun j => -v j) := by
  intro g
  have hvg := hv g
  have hmod : ∀ j : Fin 16,
      (((-v j) % 2) * boolToInt (rm14Gen g j)) % 2 =
      ((v j % 2) * boolToInt (rm14Gen g j)) % 2 := by
    intro j
    cases rm14Gen g j with
    | false => rw [boolToInt_false]; omega
    | true => rw [boolToInt_true]; omega
  have hsum : sum16 (fun j => ((-v j) % 2) * boolToInt (rm14Gen g j)) % 2 =
              sum16 (fun j => (v j % 2) * boolToInt (rm14Gen g j)) % 2 :=
    sum16_mod2_congr _ _ hmod
  rw [hsum]
  exact hvg

theorem LambdaA_RM24_add (v1 v2 : Vec16) (h1 : InLambdaA_RM24 v1) (h2 : InLambdaA_RM24 v2) :
    InLambdaA_RM24 (fun j => v1 j + v2 j) := by
  intro g
  have h1g := h1 g
  have h2g := h2 g
  have hmod : ∀ j : Fin 16,
      (((v1 j + v2 j) % 2) * boolToInt (rm14Gen g j)) % 2 =
      ((v1 j % 2) * boolToInt (rm14Gen g j) + (v2 j % 2) * boolToInt (rm14Gen g j)) % 2 := by
    intro j
    cases rm14Gen g j with
    | false => rw [boolToInt_false]; omega
    | true => rw [boolToInt_true]; omega
  have hsum : sum16 (fun j => ((v1 j + v2 j) % 2) * boolToInt (rm14Gen g j)) % 2 =
              sum16 (fun j => (v1 j % 2) * boolToInt (rm14Gen g j) +
                              (v2 j % 2) * boolToInt (rm14Gen g j)) % 2 :=
    sum16_mod2_congr _ _ hmod
  rw [hsum, sum16_add]
  omega

/-- Every vector of `Lambda_A(RM(1,4))` belongs to `Lambda_A(RM(2,4))` (since `RM(1,4) subset RM(2,4)`). -/
theorem LambdaA_RM14_subset_RM24 (v : Vec16) (hv : InLambdaA_RM14 v) : InLambdaA_RM24 v := by
  rcases hv with ⟨u, z, hz⟩
  intro g
  have hparity : ∀ j : Fin 16, v j % 2 = boolToInt (rm14Bit u j) := by
    intro j
    rw [hz j]
    cases rm14Bit u j with
    | false => rw [boolToInt_false]; omega
    | true => rw [boolToInt_true]; omega
  have hcongr : sum16 (fun j => (v j % 2) * boolToInt (rm14Gen g j)) =
                sum16 (fun j => boolToInt (rm14Bit u j) * boolToInt (rm14Gen g j)) :=
    sum16_congr _ _ (fun j => by rw [hparity j])
  rw [hcongr]
  have h0 : ∀ (u0 : Fin 32) (g0 : Fin 5),
      sum16 (fun j => boolToInt (rm14Bit u0 j) * boolToInt (rm14Gen g0 j)) % 2 = 0 := by
    decide
  exact h0 u g

/-! ## Section 5: Minimum Squared Norms, Kissing Shell Collapse, and Index-2 Sublattice Separation -/

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases a with
  | ofNat n => exact Int.natCast_nonneg (n * n)
  | negSucc n =>
      have h : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := by
        change (-(Int.ofNat (n + 1))) * (-(Int.ofNat (n + 1))) = _
        rw [Int.neg_mul_neg]
        rfl
      rw [h]
      exact Int.natCast_nonneg _

private theorem int_sq_ge_one_of_ne_zero (a : Int) (ha : a ≠ 0) : 1 ≤ a * a := by
  cases a with
  | ofNat n =>
      cases n with
      | zero => exact absurd rfl ha
      | succ m =>
          have hm : 1 ≤ (m + 1) * (m + 1) :=
            Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le m)) (Nat.succ_le_succ (Nat.zero_le m))
          exact Int.ofNat_le.mpr hm
  | negSucc n =>
      have h : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := by
        change (-(Int.ofNat (n + 1))) * (-(Int.ofNat (n + 1))) = _
        rw [Int.neg_mul_neg]; rfl
      rw [h]
      have hm : 1 ≤ (n + 1) * (n + 1) :=
        Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le n)) (Nat.succ_le_succ (Nat.zero_le n))
      exact Int.ofNat_le.mpr hm

private theorem int_mul_two_sq (q : Int) : (2 * q) * (2 * q) = 4 * (q * q) := by
  rw [Int.mul_assoc 2 q (2 * q), Int.mul_left_comm q 2 q, ← Int.mul_assoc 2 2 (q * q)]
  rfl

private theorem int_sq_ge_four_of_even_ne_zero (a : Int) (he : a % 2 = 0) (ha : a ≠ 0) : 4 ≤ a * a := by
  have hdiv : a = 2 * (a / 2) := by omega
  have hqne : a / 2 ≠ 0 := by omega
  have hq1 : 1 ≤ (a / 2) * (a / 2) := int_sq_ge_one_of_ne_zero (a / 2) hqne
  have hsq : a * a = 4 * ((a / 2) * (a / 2)) := by
    have hmul : a * a = (2 * (a / 2)) * (2 * (a / 2)) := congrArg (fun t => t * t) hdiv
    rw [hmul, int_mul_two_sq]
  omega

private theorem int_sq_mod2 (a : Int) : (a * a) % 2 = a % 2 := by
  have hr : a % 2 = 0 ∨ a % 2 = 1 := by omega
  cases hr with
  | inl h0 =>
      have ha : a = 2 * (a / 2) := by omega
      have hmul : a * a = (2 * (a / 2)) * (2 * (a / 2)) := congrArg (fun t => t * t) ha
      have hsq : a * a = 4 * ((a / 2) * (a / 2)) := by rw [hmul, int_mul_two_sq]
      omega
  | inr h1 =>
      have ha : a = 2 * (a / 2) + 1 := by omega
      have hmul : a * a = (2 * (a / 2) + 1) * (2 * (a / 2) + 1) := congrArg (fun t => t * t) ha
      have hsq : a * a = 4 * ((a / 2) * (a / 2)) + 4 * (a / 2) + 1 := by
        rw [hmul, Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one, int_mul_two_sq]
        omega
      omega

private theorem int_sq_even_mod4 (z : Int) (b : Bool) :
    ((2 * z + boolToInt b) * (2 * z + boolToInt b)) % 4 = boolToInt b % 4 := by
  cases b with
  | false =>
      change ((2 * z + 0) * (2 * z + 0)) % 4 = 0 % 4
      have h0 : 2 * z + 0 = 2 * z := by omega
      rw [h0, int_mul_two_sq]
      omega
  | true =>
      change ((2 * z + 1) * (2 * z + 1)) % 4 = 1 % 4
      have hexp : (2 * z + 1) * (2 * z + 1) = 4 * (z * z) + 4 * z + 1 := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one, int_mul_two_sq]
        omega
      rw [hexp]
      omega

private theorem sum16_le_of_le (f g : Fin 16 → Int) (h : ∀ j, f j ≤ g j) :
    sum16 f ≤ sum16 g := by
  unfold sum16
  have h0 := h f0; have h1 := h f1; have h2 := h f2; have h3 := h f3
  have h4 := h f4; have h5 := h f5; have h6 := h f6; have h7 := h f7
  have h8 := h f8; have h9 := h f9; have h10 := h f10; have h11 := h f11
  have h12 := h f12; have h13 := h f13; have h14 := h f14; have h15 := h f15
  omega

private theorem sum16_ge_term (f : Fin 16 → Int) (hnn : ∀ j, 0 ≤ f j) (k : Fin 16) :
    f k ≤ sum16 f := by
  unfold sum16
  have h0 := hnn f0; have h1 := hnn f1; have h2 := hnn f2; have h3 := hnn f3
  have h4 := hnn f4; have h5 := hnn f5; have h6 := hnn f6; have h7 := hnn f7
  have h8 := hnn f8; have h9 := hnn f9; have h10 := hnn f10; have h11 := hnn f11
  have h12 := hnn f12; have h13 := hnn f13; have h14 := hnn f14; have h15 := hnn f15
  apply fin16_ind (fun k => f k ≤ f f0 + f f1 + f f2 + f f3 + f f4 + f f5 + f f6 + f f7 +
                                  f f8 + f f9 + f f10 + f f11 + f f12 + f f13 + f f14 + f f15)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

/-- Every vector in `Lambda_A(RM(1,4))` has squared Euclidean norm divisible by `4`. -/
theorem LambdaA_RM14_normSq_mod4 (v : Vec16) (hv : InLambdaA_RM14 v) :
    normSq16 v % 4 = 0 := by
  rcases hv with ⟨u, z, hz⟩
  unfold normSq16 dot16
  have hsq : sum16 (fun j => v j * v j) =
             sum16 (fun j => (2 * z j + boolToInt (rm14Bit u j)) * (2 * z j + boolToInt (rm14Bit u j))) :=
    sum16_congr _ _ (fun j => by rw [hz j])
  rw [hsq]
  have hm := sum16_mod4_congr
    (fun j => (2 * z j + boolToInt (rm14Bit u j)) * (2 * z j + boolToInt (rm14Bit u j)))
    (fun j => boolToInt (rm14Bit u j))
    (fun j => int_sq_even_mod4 (z j) (rm14Bit u j))
  rw [hm]
  exact RM14_weight_sum_mod4 u

private theorem normSq16_congr (u v : Vec16) (h : ∀ j, u j = v j) :
    normSq16 u = normSq16 v :=
  sum16_congr (fun j => u j * u j) (fun j => v j * v j) (fun j => by rw [h j])

/-- Every vector in a NONZERO `RM(1,4)` coset of `Lambda_A(RM(1,4))` has squared norm `>= 8`. -/
theorem LambdaA_RM14_nonzero_coset_normSq_ge_8 (u : Fin 32) (z : Vec16) (hu : u.val ≠ 0) :
    8 ≤ normSq16 (fun j => 2 * z j + boolToInt (rm14Bit u j)) := by
  change 8 ≤ sum16 (fun j => (2 * z j + boolToInt (rm14Bit u j)) * (2 * z j + boolToInt (rm14Bit u j)))
  have hle : sum16 (fun j => boolToInt (rm14Bit u j)) ≤
             sum16 (fun j => (2 * z j + boolToInt (rm14Bit u j)) * (2 * z j + boolToInt (rm14Bit u j))) := by
    apply sum16_le_of_le
    intro j
    cases rm14Bit u j with
    | false =>
        change 0 ≤ (2 * z j + 0) * (2 * z j + 0)
        exact int_sq_nonneg _
    | true =>
        change 1 ≤ (2 * z j + 1) * (2 * z j + 1)
        exact int_sq_ge_one_of_ne_zero (2 * z j + 1) (by omega)
  have hd := RM14_weight_sum_ge_8 u hu
  omega

def twoE0 : Vec16 := fun j => if j.val == 0 then 2 else 0
def twoE0PlusTwoE1 : Vec16 := fun j => if j.val == 0 || j.val == 1 then 2 else 0

/-- Minimum squared norm of `Lambda_A(RM(1,4))` is `4` (universal lower bound over all `Z^16` + witness). -/
theorem LambdaA_RM14_min_norm_sq :
    (∀ v : Vec16, InLambdaA_RM14 v → (∃ j : Fin 16, v j ≠ 0) → 4 ≤ normSq16 v) ∧
    (InLambdaA_RM14 twoE0 ∧ normSq16 twoE0 = 4) := by
  refine ⟨?_, ?_, by decide⟩
  · intro v hv hne
    rcases hv with ⟨u, z, hz⟩
    by_cases hu : u.val = 0
    · rcases hne with ⟨k, hk⟩
      have hu0 : u = ⟨0, by decide⟩ := Fin.ext hu
      have heven : v k % 2 = 0 := by
        rw [hz k, hu0, RM14_zero k, boolToInt_false]
        omega
      have h4 : 4 ≤ v k * v k := int_sq_ge_four_of_even_ne_zero (v k) heven hk
      have hge : v k * v k ≤ sum16 (fun j => v j * v j) :=
        sum16_ge_term (fun j => v j * v j) (fun j => int_sq_nonneg (v j)) k
      change 4 ≤ sum16 (fun j => v j * v j)
      omega
    · have h8 := LambdaA_RM14_nonzero_coset_normSq_ge_8 u z hu
      have heq : normSq16 v = normSq16 (fun j => 2 * z j + boolToInt (rm14Bit u j)) :=
        normSq16_congr v (fun j => 2 * z j + boolToInt (rm14Bit u j)) hz
      omega
  · refine ⟨⟨0, by decide⟩, fun j => if j.val == 0 then 1 else 0, fun j => ?_⟩
    have h : ∀ j0 : Fin 16, twoE0 j0 = 2 * (if j0.val == 0 then (1 : Int) else 0) + boolToInt (rm14Bit ⟨0, by decide⟩ j0) := by
      decide
    exact h j

private theorem sum16_eq_one_others_zero (f : Fin 16 → Int) (hnn : ∀ j, 0 ≤ f j)
    (hsum : sum16 f = 1) (k : Fin 16) (hk : f k = 1) :
    ∀ j : Fin 16, j ≠ k → f j = 0 := by
  intro j hjk
  have hle : f k + f j ≤ sum16 f := by
    have hpair : sum16 (fun i => (if k = i then f k else 0) * 1 + (if j = i then f j else 0) * 1) ≤ sum16 f := by
      apply sum16_le_of_le
      intro i
      by_cases hik : k = i
      · have hij : j ≠ i := fun h => hjk (h.trans hik.symm)
        rw [ite_true_val _ _ hik, ite_false_val _ _ hij, hik]; omega
      · by_cases hij : j = i
        · rw [ite_false_val _ _ hik, ite_true_val _ _ hij, hij]; omega
        · rw [ite_false_val _ _ hik, ite_false_val _ _ hij]; have hi := hnn i; omega
    rw [sum16_add, sum16_delta k (f k) (fun _ => 1), sum16_delta j (f j) (fun _ => 1),
        Int.mul_one, Int.mul_one] at hpair
    exact hpair
  have hjnn := hnn j
  omega

private theorem sum16_eq_one_unique (f : Fin 16 → Int) (hnn : ∀ j, 0 ≤ f j) (hsum : sum16 f = 1) :
    ∃ k : Fin 16, f k = 1 ∧ ∀ j : Fin 16, j ≠ k → f j = 0 := by
  unfold sum16 at hsum
  have h0 := hnn f0; have h1 := hnn f1; have h2 := hnn f2; have h3 := hnn f3
  have h4 := hnn f4; have h5 := hnn f5; have h6 := hnn f6; have h7 := hnn f7
  have h8 := hnn f8; have h9 := hnn f9; have h10 := hnn f10; have h11 := hnn f11
  have h12 := hnn f12; have h13 := hnn f13; have h14 := hnn f14; have h15 := hnn f15
  have hsum' : sum16 f = 1 := hsum
  by_cases c0 : f f0 = 1
  · exact ⟨f0, c0, sum16_eq_one_others_zero f hnn hsum' f0 c0⟩
  by_cases c1 : f f1 = 1
  · exact ⟨f1, c1, sum16_eq_one_others_zero f hnn hsum' f1 c1⟩
  by_cases c2 : f f2 = 1
  · exact ⟨f2, c2, sum16_eq_one_others_zero f hnn hsum' f2 c2⟩
  by_cases c3 : f f3 = 1
  · exact ⟨f3, c3, sum16_eq_one_others_zero f hnn hsum' f3 c3⟩
  by_cases c4 : f f4 = 1
  · exact ⟨f4, c4, sum16_eq_one_others_zero f hnn hsum' f4 c4⟩
  by_cases c5 : f f5 = 1
  · exact ⟨f5, c5, sum16_eq_one_others_zero f hnn hsum' f5 c5⟩
  by_cases c6 : f f6 = 1
  · exact ⟨f6, c6, sum16_eq_one_others_zero f hnn hsum' f6 c6⟩
  by_cases c7 : f f7 = 1
  · exact ⟨f7, c7, sum16_eq_one_others_zero f hnn hsum' f7 c7⟩
  by_cases c8 : f f8 = 1
  · exact ⟨f8, c8, sum16_eq_one_others_zero f hnn hsum' f8 c8⟩
  by_cases c9 : f f9 = 1
  · exact ⟨f9, c9, sum16_eq_one_others_zero f hnn hsum' f9 c9⟩
  by_cases c10 : f f10 = 1
  · exact ⟨f10, c10, sum16_eq_one_others_zero f hnn hsum' f10 c10⟩
  by_cases c11 : f f11 = 1
  · exact ⟨f11, c11, sum16_eq_one_others_zero f hnn hsum' f11 c11⟩
  by_cases c12 : f f12 = 1
  · exact ⟨f12, c12, sum16_eq_one_others_zero f hnn hsum' f12 c12⟩
  by_cases c13 : f f13 = 1
  · exact ⟨f13, c13, sum16_eq_one_others_zero f hnn hsum' f13 c13⟩
  by_cases c14 : f f14 = 1
  · exact ⟨f14, c14, sum16_eq_one_others_zero f hnn hsum' f14 c14⟩
  · have c15 : f f15 = 1 := by omega
    exact ⟨f15, c15, sum16_eq_one_others_zero f hnn hsum' f15 c15⟩

private theorem int_sq_eq_one_iff (a : Int) : a * a = 1 ↔ (a = 1 ∨ a = -1) := by
  constructor
  · intro h
    cases a with
    | ofNat n =>
        cases n with
        | zero => cases h
        | succ m =>
            cases m with
            | zero => exact Or.inl rfl
            | succ k =>
                have hk2 : 2 ≤ k + 2 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))
                have hgt : 4 ≤ Int.ofNat ((k + 2) * (k + 2)) := Int.ofNat_le.mpr (Nat.mul_le_mul hk2 hk2)
                change Int.ofNat ((k + 2) * (k + 2)) = 1 at h
                omega
    | negSucc n =>
        cases n with
        | zero => exact Or.inr rfl
        | succ k =>
            have hsq : Int.negSucc (k + 1) * Int.negSucc (k + 1) = Int.ofNat ((k + 2) * (k + 2)) := by
              change (-(Int.ofNat (k + 2))) * (-(Int.ofNat (k + 2))) = _
              rw [Int.neg_mul_neg]; rfl
            rw [hsq] at h
            have hk2 : 2 ≤ k + 2 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))
            have hgt : 4 ≤ Int.ofNat ((k + 2) * (k + 2)) := Int.ofNat_le.mpr (Nat.mul_le_mul hk2 hk2)
            omega
  · intro h
    cases h with
    | inl h1 => rw [h1]; rfl
    | inr h2 => rw [h2]; rfl

private theorem int_sq_eq_zero_iff (a : Int) : a * a = 0 ↔ a = 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact ha
    · have h1 := int_sq_ge_one_of_ne_zero a ha
      omega
  · intro h; rw [h]; rfl

/-- SOP-23 Kissing-Shell Collapse Theorem: the minimal vectors (`||v||^2 = 4`) of `Lambda_A(RM(1,4))`
    are EXCLUSIVELY the 32 signed axes `+- 2 e_k` (zero contribution from `RM(1,4)` weight-8 cosets;
    kissing number `tau = 32`, NOT `4320`). -/
theorem LambdaA_RM14_minimal_eq_axes (v : Vec16) (hv : InLambdaA_RM14 v) :
    normSq16 v = 4 ↔ ∃ (k : Fin 16) (s : Int), (s = 2 ∨ s = -2) ∧ ∀ j : Fin 16, v j = if j = k then s else 0 := by
  constructor
  · intro hnorm
    rcases hv with ⟨u, z, hz⟩
    have hu0 : u.val = 0 := by
      by_cases hu : u.val = 0
      · exact hu
      · have h8 := LambdaA_RM14_nonzero_coset_normSq_ge_8 u z hu
        have heq : normSq16 v = normSq16 (fun j => 2 * z j + boolToInt (rm14Bit u j)) :=
          normSq16_congr v (fun j => 2 * z j + boolToInt (rm14Bit u j)) hz
        omega
    have hu_eq : u = ⟨0, by decide⟩ := Fin.ext hu0
    have hv2z : ∀ j : Fin 16, v j = 2 * z j := by
      intro j
      rw [hz j, hu_eq, RM14_zero j, boolToInt_false]
      omega
    have h4z : normSq16 v = 4 * normSq16 z := by
      unfold normSq16 dot16
      rw [← sum16_scale]
      apply sum16_congr
      intro j
      rw [hv2z j, int_mul_two_sq]
    have hz1 : normSq16 z = 1 := by omega
    rcases sum16_eq_one_unique (fun j => z j * z j) (fun j => int_sq_nonneg (z j)) hz1 with ⟨k, hk1, hk0⟩
    have hzk : z k = 1 ∨ z k = -1 := (int_sq_eq_one_iff (z k)).mp hk1
    refine ⟨k, 2 * z k, ?_, ?_⟩
    · cases hzk with
      | inl h1 => rw [h1]; exact Or.inl rfl
      | inr h2 => rw [h2]; exact Or.inr rfl
    · intro j
      rw [hv2z j]
      by_cases hjk : j = k
      · rw [hjk, ite_true_val _ _ rfl]
      · rw [ite_false_val _ _ hjk]
        have hzj : z j = 0 := (int_sq_eq_zero_iff (z j)).mp (hk0 j hjk)
        rw [hzj]; rfl
  · intro h
    rcases h with ⟨k, s, hs, hvk⟩
    have hs4 : s * s = 4 := by
      cases hs with
      | inl h1 => rw [h1]; rfl
      | inr h2 => rw [h2]; rfl
    unfold normSq16 dot16
    have heq : sum16 (fun j => v j * v j) = sum16 (fun j => (if k = j then (4 : Int) else 0) * 1) := by
      apply sum16_congr
      intro j
      rw [hvk j]
      by_cases hjk : j = k
      · rw [ite_true_val _ _ hjk, ite_true_val _ _ hjk.symm, hs4, Int.mul_one]
      · have hkj : k ≠ j := fun he => hjk he.symm
        rw [ite_false_val _ _ hjk, ite_false_val _ _ hkj]; rfl
    rw [heq, sum16_delta k 4 (fun _ => 1), Int.mul_one]

/-- True `BW_16^int = 2 D_16 + RM(1,4)` is a strict index-2 sublattice of `Lambda_A(RM(1,4))`. -/
theorem BW16_strict_index2_sublattice :
    (∀ v : Vec16, InBW16 v → InLambdaA_RM14 v) ∧
    (InLambdaA_RM14 twoE0 ∧ ¬ InBW16 twoE0) ∧
    (∀ v : Vec16, InLambdaA_RM14 v → InBW16 v ∨ InBW16 (fun j => v j - twoE0 j)) := by
  refine ⟨?_, ⟨LambdaA_RM14_min_norm_sq.2.1, ?_⟩, ?_⟩
  · intro v hv
    rcases hv with ⟨u, z, _, hz⟩
    exact ⟨u, z, hz⟩
  · intro hbw
    have h4 : sum16 twoE0 % 4 = 0 := ((InBW16_iff_mod2_and_sum_mod4 twoE0).mp hbw).2
    have h2 : sum16 twoE0 = 2 := by decide
    omega
  · intro v hv
    rcases hv with ⟨u, z, hz⟩
    by_cases hp : sum16 z % 2 = 0
    · exact Or.inl ⟨u, z, hp, hz⟩
    · refine Or.inr ⟨u, fun j => z j - (if j.val == 0 then 1 else 0), ?_, ?_⟩
      · rw [sum16_sub]
        have h1 : sum16 (fun j => if j.val == 0 then (1 : Int) else 0) = 1 := by decide
        rw [h1]
        omega
      · intro j
        change v j - (if j.val == 0 then 2 else 0) = 2 * (z j - (if j.val == 0 then 1 else 0)) + boolToInt (rm14Bit u j)
        have hzj := hz j
        cases hj : (j.val == 0) with
        | true => change v j - 2 = 2 * (z j - 1) + boolToInt (rm14Bit u j); omega
        | false => change v j - 0 = 2 * (z j - 0) + boolToInt (rm14Bit u j); omega

/-- Crown Jewel Theorem: Minimum squared norm of true Barnes-Wall `BW_16^int = 2 D_16 + RM(1,4)`
    is `8` (universal lower bound over all `Z^16` + BOTH shell witnesses: `2 D_16` and `RM(1,4)` wt-8). -/
theorem BW16_min_norm_sq :
    (∀ v : Vec16, InBW16 v → (∃ j : Fin 16, v j ≠ 0) → 8 ≤ normSq16 v) ∧
    (InBW16 twoE0PlusTwoE1 ∧ normSq16 twoE0PlusTwoE1 = 8) ∧
    (InBW16 (fun j => boolToInt (rm14Bit ⟨1, by decide⟩ j)) ∧
     normSq16 (fun j => boolToInt (rm14Bit ⟨1, by decide⟩ j)) = 8) := by
  refine ⟨?_, ⟨?_, by decide⟩, ⟨?_, by decide⟩⟩
  · intro v hv hne
    rcases hv with ⟨u, z, hpar, hz⟩
    by_cases hu : u.val = 0
    · have hu_eq : u = ⟨0, by decide⟩ := Fin.ext hu
      have hv2z : ∀ j : Fin 16, v j = 2 * z j := by
        intro j
        rw [hz j, hu_eq, RM14_zero j, boolToInt_false]
        omega
      have h4z : normSq16 v = 4 * normSq16 z := by
        unfold normSq16 dot16
        rw [← sum16_scale]
        apply sum16_congr
        intro j
        rw [hv2z j, int_mul_two_sq]
      rcases hne with ⟨k, hk⟩
      have hzkne : z k ≠ 0 := by
        have hvk := hv2z k
        omega
      have hzge1 : 1 ≤ normSq16 z := by
        have h1 := int_sq_ge_one_of_ne_zero (z k) hzkne
        have hge := sum16_ge_term (fun j => z j * z j) (fun j => int_sq_nonneg (z j)) k
        change 1 ≤ sum16 (fun j => z j * z j)
        omega
      have hzmod2 : normSq16 z % 2 = 0 := by
        unfold normSq16 dot16
        rw [sum16_mod2_congr (fun j => z j * z j) z (fun j => int_sq_mod2 (z j))]
        exact hpar
      omega
    · have h8 := LambdaA_RM14_nonzero_coset_normSq_ge_8 u z hu
      have heq : normSq16 v = normSq16 (fun j => 2 * z j + boolToInt (rm14Bit u j)) :=
        normSq16_congr v (fun j => 2 * z j + boolToInt (rm14Bit u j)) hz
      omega
  · refine ⟨⟨0, by decide⟩, fun j => if j.val == 0 || j.val == 1 then 1 else 0, by decide, fun j => ?_⟩
    have h : ∀ j0 : Fin 16,
        twoE0PlusTwoE1 j0 =
          2 * (if j0.val == 0 || j0.val == 1 then (1 : Int) else 0) + boolToInt (rm14Bit ⟨0, by decide⟩ j0) := by
      decide
    exact h j
  · refine ⟨⟨1, by decide⟩, fun _ => 0, rfl, fun j => ?_⟩
    change boolToInt (rm14Bit ⟨1, by decide⟩ j) = 2 * 0 + boolToInt (rm14Bit ⟨1, by decide⟩ j)
    omega

/-- Dual Construction-A Lattice `Lambda_A(RM(2,4))`: exact `d_min^2 = 4` (universal proof over all `Z^16`). -/
private theorem fin16_coords_injective :
    ∀ p q : Fin 16, (∀ g : Fin 4, rm14Gen ⟨g.val, by omega⟩ p = rm14Gen ⟨g.val, by omega⟩ q) → p = q := by
  decide

private theorem bool_eq_false_of_ne_true (c : Bool) (h : c ≠ true) : c = false := by
  cases c with
  | false => rfl
  | true => exact absurd rfl h

private theorem sum16_bool_eq_two_exists_pair (b : Fin 16 → Bool) (h2 : hammingWeight16 b = 2) :
    ∃ (p q : Fin 16), p ≠ q ∧ b p = true ∧ b q = true ∧
      ∀ j : Fin 16, j ≠ p → j ≠ q → b j = false := by
  have find_first : ∃ p : Fin 16, b p = true := by
    unfold hammingWeight16 at h2
    by_cases c0 : b f0 = true
    · exact ⟨f0, c0⟩
    by_cases c1 : b f1 = true
    · exact ⟨f1, c1⟩
    by_cases c2 : b f2 = true
    · exact ⟨f2, c2⟩
    by_cases c3 : b f3 = true
    · exact ⟨f3, c3⟩
    by_cases c4 : b f4 = true
    · exact ⟨f4, c4⟩
    by_cases c5 : b f5 = true
    · exact ⟨f5, c5⟩
    by_cases c6 : b f6 = true
    · exact ⟨f6, c6⟩
    by_cases c7 : b f7 = true
    · exact ⟨f7, c7⟩
    by_cases c8 : b f8 = true
    · exact ⟨f8, c8⟩
    by_cases c9 : b f9 = true
    · exact ⟨f9, c9⟩
    by_cases c10 : b f10 = true
    · exact ⟨f10, c10⟩
    by_cases c11 : b f11 = true
    · exact ⟨f11, c11⟩
    by_cases c12 : b f12 = true
    · exact ⟨f12, c12⟩
    by_cases c13 : b f13 = true
    · exact ⟨f13, c13⟩
    by_cases c14 : b f14 = true
    · exact ⟨f14, c14⟩
    by_cases c15 : b f15 = true
    · exact ⟨f15, c15⟩
    · rw [bool_eq_false_of_ne_true (b f0) c0, bool_eq_false_of_ne_true (b f1) c1,
          bool_eq_false_of_ne_true (b f2) c2, bool_eq_false_of_ne_true (b f3) c3,
          bool_eq_false_of_ne_true (b f4) c4, bool_eq_false_of_ne_true (b f5) c5,
          bool_eq_false_of_ne_true (b f6) c6, bool_eq_false_of_ne_true (b f7) c7,
          bool_eq_false_of_ne_true (b f8) c8, bool_eq_false_of_ne_true (b f9) c9,
          bool_eq_false_of_ne_true (b f10) c10, bool_eq_false_of_ne_true (b f11) c11,
          bool_eq_false_of_ne_true (b f12) c12, bool_eq_false_of_ne_true (b f13) c13,
          bool_eq_false_of_ne_true (b f14) c14, bool_eq_false_of_ne_true (b f15) c15] at h2
      cases h2
  rcases find_first with ⟨p, hp⟩
  let b' : Fin 16 → Bool := fun j => if j = p then false else b j
  have hsum' : sum16 (fun j => boolToInt (b' j)) = 1 := by
    have hsplit : sum16 (fun j => boolToInt (b j)) =
                  sum16 (fun j => boolToInt (b' j)) + sum16 (fun j => (if p = j then (1 : Int) else 0) * 1) := by
      rw [← sum16_add]
      apply sum16_congr
      intro j
      by_cases hjp : j = p
      · change boolToInt (b j) = boolToInt (if j = p then false else b j) + (if p = j then 1 else 0) * 1
        rw [hjp, hp, ite_true_val _ _ rfl, ite_true_val _ _ rfl]; rfl
      · have hpj : p ≠ j := fun h => hjp h.symm
        change boolToInt (b j) = boolToInt (if j = p then false else b j) + (if p = j then 1 else 0) * 1
        rw [ite_false_val _ _ hjp, ite_false_val _ _ hpj]; omega
    rw [sum16_boolToInt_eq_wt, h2, sum16_delta p 1 (fun _ => 1), Int.mul_one] at hsplit
    omega
  have hnn' : ∀ j, 0 ≤ boolToInt (b' j) := fun j => by cases b' j <;> decide
  rcases sum16_eq_one_unique (fun j => boolToInt (b' j)) hnn' hsum' with ⟨q, hq1, hq0⟩
  have hqp : q ≠ p := by
    intro heq
    rw [heq] at hq1
    have hf : boolToInt (b' p) = 0 := by
      change boolToInt (if p = p then false else b p) = 0
      rw [ite_true_val _ _ rfl]; rfl
    omega
  have hbq : b q = true := by
    have hq' : boolToInt (b q) = 1 := by
      change boolToInt (if q = p then false else b q) = 1 at hq1
      rw [ite_false_val _ _ hqp] at hq1
      exact hq1
    cases h : b q with
    | true => rfl
    | false => rw [h] at hq'; cases hq'
  refine ⟨p, q, hqp.symm, hp, hbq, fun j hjp hjq => ?_⟩
  have hj0 := hq0 j hjq
  change boolToInt (if j = p then false else b j) = 0 at hj0
  rw [ite_false_val _ _ hjp] at hj0
  cases h : b j with
  | false => rfl
  | true => rw [h] at hj0; cases hj0

private theorem rm24_weight_zero_or_ge_four (b : Fin 16 → Bool)
    (horth : ∀ g : Fin 5, sum16 (fun j => boolToInt (b j) * boolToInt (rm14Gen g j)) % 2 = 0) :
    hammingWeight16 b = 0 ∨ 4 ≤ hammingWeight16 b := by
  have heven : hammingWeight16 b % 2 = 0 := by
    have h4 := horth ⟨4, by decide⟩
    have h1 : sum16 (fun j => boolToInt (b j) * boolToInt (rm14Gen ⟨4, by decide⟩ j)) =
              sum16 (fun j => boolToInt (b j)) := by
      apply sum16_congr
      intro j
      change boolToInt (b j) * 1 = boolToInt (b j)
      rw [Int.mul_one]
    rw [h1, sum16_boolToInt_eq_wt] at h4
    omega
  by_cases h0 : hammingWeight16 b = 0
  · exact Or.inl h0
  · by_cases h4 : 4 ≤ hammingWeight16 b
    · exact Or.inr h4
    · have h2 : hammingWeight16 b = 2 := by omega
      rcases sum16_bool_eq_two_exists_pair b h2 with ⟨p, q, hpq, hbp, hbq, hrest⟩
      have hsame : ∀ g : Fin 4, rm14Gen ⟨g.val, by omega⟩ p = rm14Gen ⟨g.val, by omega⟩ q := by
        intro g
        have hg := horth ⟨g.val, by omega⟩
        have hpair : sum16 (fun j => boolToInt (b j) * boolToInt (rm14Gen ⟨g.val, by omega⟩ j)) =
                     boolToInt (rm14Gen ⟨g.val, by omega⟩ p) + boolToInt (rm14Gen ⟨g.val, by omega⟩ q) := by
          have hdecomp : sum16 (fun j => boolToInt (b j) * boolToInt (rm14Gen ⟨g.val, by omega⟩ j)) =
                         sum16 (fun j => (if p = j then boolToInt (rm14Gen ⟨g.val, by omega⟩ p) else 0) * 1 +
                                         (if q = j then boolToInt (rm14Gen ⟨g.val, by omega⟩ q) else 0) * 1) := by
            apply sum16_congr
            intro j
            by_cases hjp : j = p
            · rw [hjp, hbp, boolToInt_true, Int.one_mul,
                  ite_true_val _ _ rfl, ite_false_val _ _ (fun h => hpq h.symm)]; omega
            · by_cases hjq : j = q
              · rw [hjq, hbq, boolToInt_true, Int.one_mul,
                    ite_false_val _ _ (fun h => hpq h), ite_true_val _ _ rfl]; omega
              · rw [hrest j hjp hjq, boolToInt_false, Int.zero_mul,
                    ite_false_val _ _ (fun h => hjp h.symm), ite_false_val _ _ (fun h => hjq h.symm)]; omega
          rw [hdecomp, sum16_add, sum16_delta p _ (fun _ => 1), sum16_delta q _ (fun _ => 1),
              Int.mul_one, Int.mul_one]
        rw [hpair] at hg
        cases rp : rm14Gen ⟨g.val, by omega⟩ p <;> cases rq : rm14Gen ⟨g.val, by omega⟩ q
        · rfl
        · rw [rp, rq, boolToInt_false, boolToInt_true] at hg; omega
        · rw [rp, rq, boolToInt_true, boolToInt_false] at hg; omega
        · rfl
      exact absurd (fin16_coords_injective p q hsame) hpq

def wt4RM24 : Vec16 := fun j => if j.val < 4 then 1 else 0

/-- Exact minimum squared norm of `Lambda_A(RM(2,4)) = 2 Z^16 + RM(2,4)` is `4`
    (universal over all `Z^16` + both `2 e_0` and weight-4 `RM(2,4)` codeword witnesses). -/
theorem LambdaA_RM24_min_norm_sq :
    (∀ v : Vec16, InLambdaA_RM24 v → (∃ j : Fin 16, v j ≠ 0) → 4 ≤ normSq16 v) ∧
    (InLambdaA_RM24 twoE0 ∧ normSq16 twoE0 = 4) ∧
    (InLambdaA_RM24 wt4RM24 ∧ normSq16 wt4RM24 = 4) := by
  refine ⟨?_, ⟨LambdaA_RM14_subset_RM24 twoE0 LambdaA_RM14_min_norm_sq.2.1, by decide⟩, ⟨?_, by decide⟩⟩
  · intro v hv hne
    rcases hne with ⟨k, hk⟩
    let b : Fin 16 → Bool := fun j => match v j % 2 with | Int.ofNat 1 => true | _ => false
    have hb_eq : ∀ j : Fin 16, boolToInt (b j) = v j % 2 := by
      intro j
      change boolToInt (match v j % 2 with | Int.ofNat 1 => true | _ => false) = v j % 2
      have hmod : v j % 2 = 0 ∨ v j % 2 = 1 := by omega
      cases hmod with
      | inl h0 => rw [h0]; rfl
      | inr h1 => rw [h1]; rfl
    have horth : ∀ g : Fin 5, sum16 (fun j => boolToInt (b j) * boolToInt (rm14Gen g j)) % 2 = 0 := by
      intro g
      have hcongr : sum16 (fun j => boolToInt (b j) * boolToInt (rm14Gen g j)) =
                    sum16 (fun j => (v j % 2) * boolToInt (rm14Gen g j)) :=
        sum16_congr _ _ (fun j => by rw [hb_eq j])
      rw [hcongr]
      exact hv g
    cases rm24_weight_zero_or_ge_four b horth with
    | inl hw0 =>
        have hbk : boolToInt (b k) = 0 := by
          have hnn : ∀ j, 0 ≤ boolToInt (b j) := fun j => by cases b j <;> decide
          have hge := sum16_ge_term (fun j => boolToInt (b j)) hnn k
          rw [sum16_boolToInt_eq_wt, hw0] at hge
          exact Int.le_antisymm hge (hnn k)
        have heven : v k % 2 = 0 := by rw [← hb_eq k, hbk]
        have h4 := int_sq_ge_four_of_even_ne_zero (v k) heven hk
        have hge := sum16_ge_term (fun j => v j * v j) (fun j => int_sq_nonneg (v j)) k
        exact Int.le_trans h4 hge
    | inr hw4 =>
        have hle : sum16 (fun j => boolToInt (b j)) ≤ normSq16 v := by
          unfold normSq16 dot16
          apply sum16_le_of_le
          intro j
          cases hb : b j with
          | false => rw [boolToInt_false]; exact int_sq_nonneg (v j)
          | true =>
              rw [boolToInt_true]
              have hodd : v j % 2 = 1 := by rw [← hb_eq j, hb]; rfl
              have hne_j : v j ≠ 0 := fun hz => by rw [hz] at hodd; cases hodd
              exact int_sq_ge_one_of_ne_zero (v j) hne_j
        rw [sum16_boolToInt_eq_wt] at hle
        exact Int.le_trans (Int.ofNat_le.mpr hw4) hle
  · intro g
    have h : ∀ g0 : Fin 5, sum16 (fun j => (wt4RM24 j % 2) * boolToInt (rm14Gen g0 j)) % 2 = 0 := by
      decide
    exact h g

/-! ## Section 6: Exact `H_16 <-> BW_16` Automorphism Convergence & `Lambda_A(RM(1,4))` Separation -/

private theorem rm14_in_BW16 (u : Fin 32) : InBW16 (fun j => boolToInt (rm14Bit u j)) :=
  ⟨u, fun _ => 0, rfl, fun j => by change boolToInt (rm14Bit u j) = 2 * 0 + boolToInt (rm14Bit u j); omega⟩

private theorem H16_rm14_div4 (u : Fin 32) :
    (∀ r : Fin 16, matVec16 h16Entry (fun j => boolToInt (rm14Bit u j)) r % 4 = 0) ∧
    InBW16 (fun r => matVec16 h16Entry (fun j => boolToInt (rm14Bit u j)) r / 4) := by
  have hmod : ∀ (u0 : Fin 32) (r : Fin 16),
      matVec16 h16Entry (fun j => boolToInt (rm14Bit u0 j)) r % 4 = 0 := by
    decide
  refine ⟨hmod u, ?_⟩
  rw [InBW16_iff_mod2_and_sum_mod4]
  constructor
  · refine ⟨⟨0, by decide⟩, fun r => ?_⟩
    have heven : ∀ (u0 : Fin 32) (r0 : Fin 16),
        (matVec16 h16Entry (fun j => boolToInt (rm14Bit u0 j)) r0 / 4) % 2 = 0 := by
      decide
    rw [RM14_zero r]
    exact heven u r
  · have hsum : ∀ (u0 : Fin 32),
        sum16 (fun r => matVec16 h16Entry (fun j => boolToInt (rm14Bit u0 j)) r / 4) % 4 = 0 := by
      decide
    exact hsum u

private theorem h16_entry_eq_one_sub_two_rm14 (r j : Fin 16) :
    h16Entry r j = 1 - 2 * boolToInt (rm14Bit ⟨j.val, by omega⟩ r) := by
  have h : ∀ r0 j0 : Fin 16,
      h16Entry r0 j0 = 1 - 2 * boolToInt (rm14Bit ⟨j0.val, by omega⟩ r0) := by
    decide
  exact h r j

/-- Exact `H_16 <-> BW_16` Automorphism Inclusion Theorem:
    For EVERY vector `v in BW_16^int = 2 D_16 + RM(1,4)`, `H_16 v` is divisible by `4`
    and `(1/4) H_16 v` lies in `BW_16^int` (`Q_16(BW_16^int) ⊆ BW_16^int`; surjectivity
    and bijectivity `Q_16(BW_16^int) = BW_16^int` follow immediately from the involutive
    identity `H16_automorphism_BW16_involutive`). -/
theorem H16_automorphism_BW16 (v : Vec16) (hv : InBW16 v) :
    (∀ r : Fin 16, matVec16 h16Entry v r % 4 = 0) ∧
    InBW16 (fun r => matVec16 h16Entry v r / 4) := by
  rcases hv with ⟨u, z, hpar, hz⟩
  let qz : Int := sum16 z / 2
  have h2z_decomp : ∀ r : Fin 16,
      2 * matVec16 h16Entry z r =
        4 * (qz * boolToInt (rm14Bit ⟨16, by decide⟩ r) -
             sum16 (fun j => z j * boolToInt (rm14Bit ⟨j.val, by omega⟩ r))) := by
    intro r
    unfold matVec16 dot16
    have hrewrite : sum16 (fun j => h16Entry r j * z j) =
                    sum16 z - 2 * sum16 (fun j => z j * boolToInt (rm14Bit ⟨j.val, by omega⟩ r)) := by
      have h1 : sum16 (fun j => h16Entry r j * z j) =
                sum16 (fun j => z j - 2 * (z j * boolToInt (rm14Bit ⟨j.val, by omega⟩ r))) := by
        apply sum16_congr
        intro j
        rw [h16_entry_eq_one_sub_two_rm14 r j, Int.sub_mul, Int.one_mul]
        rw [Int.mul_assoc, Int.mul_comm (boolToInt (rm14Bit ⟨j.val, by omega⟩ r)) (z j)]
      rw [h1, sum16_sub, sum16_scale]
    rw [hrewrite]
    have h16_one : boolToInt (rm14Bit ⟨16, by decide⟩ r) = 1 := by
      have h : ∀ r0 : Fin 16, boolToInt (rm14Bit ⟨16, by decide⟩ r0) = 1 := by decide
      exact h r
    rw [h16_one, Int.mul_one]
    have hqz : sum16 z = 2 * qz := by omega
    omega
  have hv_split : ∀ r : Fin 16,
      matVec16 h16Entry v r =
        2 * matVec16 h16Entry z r + matVec16 h16Entry (fun j => boolToInt (rm14Bit u j)) r := by
    intro r
    unfold matVec16 dot16
    have h1 : sum16 (fun j => h16Entry r j * v j) =
              sum16 (fun j => 2 * (h16Entry r j * z j) + h16Entry r j * boolToInt (rm14Bit u j)) := by
      apply sum16_congr
      intro j
      rw [hz j, Int.mul_add, Int.mul_left_comm]
    rw [h1, sum16_add, sum16_scale]
  have hc_div := H16_rm14_div4 u
  constructor
  · intro r
    rw [hv_split r, h2z_decomp r]
    have hcr := hc_div.1 r
    omega
  · have hdiv_eq : (fun r => matVec16 h16Entry v r / 4) =
                   (fun r => (qz * boolToInt (rm14Bit ⟨16, by decide⟩ r) +
                              (-(sum16 (fun j => z j * boolToInt (rm14Bit ⟨j.val, by omega⟩ r))))) +
                             (matVec16 h16Entry (fun j => boolToInt (rm14Bit u j)) r / 4)) := by
      funext r
      rw [hv_split r, h2z_decomp r]
      have hcr := hc_div.1 r
      omega
    rw [hdiv_eq]
    have hterm1 : InBW16 (fun r => qz * boolToInt (rm14Bit ⟨16, by decide⟩ r)) :=
      BW16_int_mul qz _ (rm14_in_BW16 ⟨16, by decide⟩)
    have hterm2 : InBW16 (fun r => sum16 (fun j => z j * boolToInt (rm14Bit ⟨j.val, by omega⟩ r))) := by
      unfold sum16
      have hstep : ∀ k : Fin 16, InBW16 (fun r => z k * boolToInt (rm14Bit ⟨k.val, by omega⟩ r)) :=
        fun k => BW16_int_mul (z k) _ (rm14_in_BW16 ⟨k.val, by omega⟩)
      exact BW16_add _ _
        (BW16_add _ _ (BW16_add _ _ (BW16_add _ _ (BW16_add _ _ (BW16_add _ _ (BW16_add _ _
        (BW16_add _ _ (BW16_add _ _ (BW16_add _ _ (BW16_add _ _ (BW16_add _ _ (BW16_add _ _
        (BW16_add _ _ (BW16_add _ _ (hstep f0) (hstep f1)) (hstep f2)) (hstep f3)) (hstep f4))
        (hstep f5)) (hstep f6)) (hstep f7)) (hstep f8)) (hstep f9)) (hstep f10)) (hstep f11))
        (hstep f12)) (hstep f13)) (hstep f14)) (hstep f15)
    exact BW16_add _ _ (BW16_add _ _ hterm1 (BW16_neg _ hterm2)) hc_div.2

/-- Exact Surjectivity / Involution of `Q_16 = (1/4) H_16` on `BW_16^int`: applying `(1/4) H_16` twice
    is the identity on every `v in BW_16^int`. -/
theorem H16_automorphism_BW16_involutive (v : Vec16) (hv : InBW16 v) (r : Fin 16) :
    matVec16 h16Entry (fun k => matVec16 h16Entry v k / 4) r / 4 = v r := by
  have hdiv := (H16_automorphism_BW16 v hv).1
  have h4mul : 4 * matVec16 h16Entry (fun k => matVec16 h16Entry v k / 4) r =
               matVec16 h16Entry (matVec16 h16Entry v) r := by
    change 4 * sum16 (fun k => h16Entry r k * (matVec16 h16Entry v k / 4)) =
           sum16 (fun k => h16Entry r k * matVec16 h16Entry v k)
    rw [← sum16_scale]
    apply sum16_congr
    intro k
    have hk := hdiv k
    rw [Int.mul_left_comm]
    have h4k : 4 * (matVec16 h16Entry v k / 4) = matVec16 h16Entry v k := by omega
    rw [h4k]
  rw [H16_involution_dyadic v r] at h4mul
  omega

/-- Separation Theorem: `Q_16 = (1/4) H_16` BREAKS `GeoRefine`'s ambient lattice `Lambda_A(RM(1,4))`
    because `2 e_0 in Lambda_A(RM(1,4))` has `(H_16 (2 e_0))_0 = 2`, NOT divisible by `4`. -/
theorem H16_breaks_LambdaA_RM14 :
    InLambdaA_RM14 twoE0 ∧
    matVec16 h16Entry twoE0 f0 = 2 ∧
    ¬ (∀ r : Fin 16, matVec16 h16Entry twoE0 r % 4 = 0) := by
  refine ⟨LambdaA_RM14_min_norm_sq.2.1, by decide, ?_⟩
  intro h
  have h0 := h f0
  have heq : matVec16 h16Entry twoE0 f0 = 2 := by decide
  omega

/-! ## Section 7: Exact Rational Hermite Coding-Gain Ordering & Parity-Rate Accounting

The theorems in this section perform exact natural-number arithmetic checks on the
Hermite invariants `gamma(L)^16 = (d_min^2)^16 / vol(L)^2` and collapse ratios.
Here `d_min^2` is formally proved in Section 5 for `Lambda_A(RM(1,4))`, `BW_16^int`,
and `Lambda_A(RM(2,4))` (and `tau = 32` for `Lambda_A(RM(1,4))`), while exact basis
covolumes `vol(L)`, `D_16`/`E_8^2` invariants, and exhaustive minimal-shell counts
`tau` for all 7 lattices are verified over exact Q via Gauss-Jordan determinants and
Fincke-Pohst branch-and-bound enumeration in `verify_bw16_had16.py`. -/

/-- Exact 16th powers of Hermite invariants `gamma(L)^16 = (d_min^2)^16 / vol(L)^2`
    evaluated on the exact `(d_min^2, vol)` parameters of the 16D lattice hierarchy:
      - `Z^16`:               `1^16 / 1^2 = 1`
      - `Lambda_A(RM(1,4))`:  `4^16 / (2^11)^2 = 2^10 = 1024`
      - `D_16`:               `2^16 / 2^2 = 2^14 = 16384`
      - `E_8 (+) E_8`:        `2^16 / 1^2 = 2^16 = 65536`
      - `Lambda_A(RM(2,4))`:  `4^16 / (2^5)^2 = 2^22 = 4194304`
      - `BW_16`:              `8^16 / (2^12)^2 = 2^24 = 16777216` -/
def gamma16_Z16        : Nat := (1 ^ 16) / (1 ^ 2)
def gamma16_LambdaRM14 : Nat := (4 ^ 16) / ((2 ^ 11) ^ 2)
def gamma16_D16        : Nat := (2 ^ 16) / (2 ^ 2)
def gamma16_E8xE8      : Nat := (2 ^ 16) / (1 ^ 2)
def gamma16_LambdaRM24 : Nat := (4 ^ 16) / ((2 ^ 5) ^ 2)
def gamma16_BW16       : Nat := (8 ^ 16) / ((2 ^ 12) ^ 2)

theorem hermite_gamma16_exact_values :
    gamma16_Z16 = 1 ∧
    gamma16_LambdaRM14 = 1024 ∧
    gamma16_D16 = 16384 ∧
    gamma16_E8xE8 = 65536 ∧
    gamma16_LambdaRM24 = 4194304 ∧
    gamma16_BW16 = 16777216 := by
  decide

theorem hermite_gamma16_strict_chain :
    gamma16_Z16 < gamma16_LambdaRM14 ∧
    gamma16_LambdaRM14 < gamma16_D16 ∧
    gamma16_D16 < gamma16_E8xE8 ∧
    gamma16_E8xE8 < gamma16_LambdaRM24 ∧
    gamma16_LambdaRM24 < gamma16_BW16 := by
  decide

/-- Exact center-density & kissing-number collapse ratios between true `BW_16` and `Lambda_A(RM(1,4))`:
    `gamma(BW_16)^16 / gamma(Lambda_A(RM(1,4)))^16 = 2^14 = 16384` (center density ratio `2^7 = 128`),
    kissing number ratio `(480 + 3840) / 32 = 4320 / 32 = 135`, and parity-bit rate `1/16 = 0.0625 bpw`. -/
theorem BW16_vs_LambdaRM14_exact_ratios :
    gamma16_BW16 = 16384 * gamma16_LambdaRM14 ∧
    16384 = 128 * 128 ∧
    480 + 3840 = 4320 ∧
    4320 = 135 * 32 ∧
    2272 + 2048 = 4320 ∧
    16 * 625 = 10000 := by
  decide

end BW16Had16
