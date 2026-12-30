module

public import AbcConjecture.Foundations.JetTheory.RankTwo.Splitting
public import AbcConjecture.Foundations.JetTheory.RankTwo.Mobius

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.RankTwoBounds

section General
variable {k : Type} [Field k] [DecidableEq k]

theorem smul_lineVal_smul (γ : GL (Fin 2) k) {N : Finset (OnePoint k)} (hN : ∀ v ∈ N, γ • v ∈ N)
    (hγ : ∀ v ∈ N, γ • γ • v = v) {a : ℕ} (ha : Even a) {f g : k[X]} (h : IsCoprime f g)
    (hpos : 0 < lineGap (fun _ => a) N f g) (s : OnePoint k) : γ • lineVal f g (γ • s) = lineVal f g s := by
  obtain ⟨h₁, e₁, v₁⟩ := gapAt_lineVal_mobius_base γ (fun _ => a) N id (fun v => γ • v) h
  obtain ⟨h₂, e₂, v₂⟩ := gapAt_lineVal_mobius_fiber γ (fun _ => a) N id (fun v => γ • v) h₁
  set f₁ := mobiusSubst γ (lineDegree₂ f g) f
  set g₁ := mobiusSubst γ (lineDegree₂ f g) g
  set f₂ := C (γ 1 0) * g₁ + C (γ 1 1) * f₁
  set g₂ := C (γ 0 0) * g₁ + C (γ 0 1) * f₁
  have e₃ : lineGap (fun _ => a) N f₂ g₂ = gapAt (fun _ => a) N id (fun v => γ • γ • v) f₂ g₂ := by
    simp only [lineGap, gapAt, id]
    congr 1
    exact Finset.sum_congr rfl fun v hv => by rw [hγ v hv]
  have e₄ : gapAt (fun _ => a) N (fun v => γ • id v) (fun v => γ • v) f g = lineGap (fun _ => a) N f g := by
    simp only [lineGap, gapAt, id]
    congr 1
    exact Finset.sum_nbij' (fun v => γ • v) (fun v => γ • v) hN hN hγ hγ fun _ _ => rfl
  have e : lineGap (fun _ => a) N f₂ g₂ = lineGap (fun _ => a) N f g := by rw [e₃, e₂, e₁, e₄]
  have hsame := lineVal_congr h₂ h (best_unique (fun _ => ha) h₂ h (e ▸ hpos) hpos)
  rw [← v₁, ← v₂, hsame]

def sigma (h2 : (2 : k) ≠ 0) : GL (Fin 2) k :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![4, -12; 1, -4] (by
    rw [Matrix.det_fin_two_of, show (4 : k) * -4 - -12 * 1 = -(2 * 2) by ring]
    exact neg_ne_zero.2 (mul_ne_zero h2 h2))

theorem sigma_smul_coe (h2 : (2 : k) ≠ 0) {s t : k} (hs : s ≠ 4) (e : 4 * s - 12 = t * (s - 4)) :
    sigma h2 • (s : OnePoint k) = t := by
  have hs' : s + -4 ≠ 0 := fun e => hs (by linear_combination e)
  rw [OnePoint.smul_some_eq_ite]
  simp only [sigma, Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, hs', ite_false]
  rw [OnePoint.coe_eq_coe, div_eq_iff hs']
  linear_combination e

theorem eq_of_sigma_smul (h2 : (2 : k) ≠ 0) {s : OnePoint k} (hs : sigma h2 • s = s) :
    s = (6 : k) ∨ s = (2 : k) := by
  induction s using OnePoint.rec with
  | infty =>
    rw [OnePoint.smul_infty_eq_ite] at hs
    simp [sigma] at hs
  | coe s =>
    rw [OnePoint.smul_some_eq_ite] at hs
    simp only [sigma, Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul] at hs
    split_ifs at hs with h0
    · exact absurd hs (OnePoint.infty_ne_coe s)
    rw [OnePoint.coe_eq_coe, div_eq_iff h0] at hs
    have : (s - 6) * (s - 2) = 0 := by linear_combination -hs
    rcases mul_eq_zero.1 this with e | e
    · exact Or.inl (by rw [sub_eq_zero.1 e])
    · exact Or.inr (by rw [sub_eq_zero.1 e])

theorem sigma_zero (h2 : (2 : k) ≠ 0) : sigma h2 • ((0 : k) : OnePoint k) = (3 : k) :=
  sigma_smul_coe h2 (fun e => mul_ne_zero h2 h2 (by linear_combination -e)) (by ring)

theorem sigma_three (h2 : (2 : k) ≠ 0) : sigma h2 • ((3 : k) : OnePoint k) = (0 : k) :=
  sigma_smul_coe h2 (fun e => one_ne_zero (α := k) (by linear_combination -e)) (by ring)

theorem sigma_two (h2 : (2 : k) ≠ 0) : sigma h2 • ((2 : k) : OnePoint k) = (2 : k) :=
  sigma_smul_coe h2 (fun e => h2 (by linear_combination -e)) (by ring)

theorem sigma_six (h2 : (2 : k) ≠ 0) : sigma h2 • ((6 : k) : OnePoint k) = (6 : k) :=
  sigma_smul_coe h2 (fun e => h2 (by linear_combination e)) (by ring)
end General

variable {p : ℕ} [Fact p.Prime]

theorem mem_nodesZeroTwoThree {v : OnePoint (ZMod p)} :
    v ∈ NodesZeroTwoThree p ↔ v = (0 : ZMod p) ∨ v = (2 : ZMod p) ∨ v = (3 : ZMod p) := by
  simp only [NodesZeroTwoThree, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨w, rfl | rfl | rfl, rfl⟩ <;> simp
  · rintro (rfl | rfl | rfl) <;> simp

theorem two_ne_zero_zmod (hp : 7 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro e
  have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast e))
  omega

theorem lineVal_six (hp : 7 ≤ p) {a : ℕ} (ha : Even a) {f g : (ZMod p)[X]} (h : IsCoprime f g)
    (hpos : 0 < lineGap (fun _ => a) (NodesZeroTwoThree p) f g) :
    lineVal f g ((6 : ZMod p) : OnePoint _) = (6 : ZMod p) ∨
      lineVal f g ((6 : ZMod p) : OnePoint _) = (2 : ZMod p) := by
  have h2 := two_ne_zero_zmod hp
  have hN : ∀ v ∈ NodesZeroTwoThree p, sigma h2 • v ∈ NodesZeroTwoThree p ∧ sigma h2 • sigma h2 • v = v := by
    intro v hv
    rcases mem_nodesZeroTwoThree.1 hv with rfl | rfl | rfl <;> simp [mem_nodesZeroTwoThree, sigma_zero, sigma_two, sigma_three]
  have := smul_lineVal_smul (sigma h2) (fun v hv => (hN v hv).1) (fun v hv => (hN v hv).2) ha h hpos (6 : ZMod p)
  rw [sigma_six] at this
  exact eq_of_sigma_smul h2 this

end AbcFoundations.JetTheory.RankTwoBounds
