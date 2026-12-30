module

public import AbcConjecture.Foundations.Heights.Transfer.ZetaCone

@[expose] public section

open scoped NNReal BigOperators

namespace AbcFoundations.Heights.ZetaClasses
open HCone

def only {σ : Type} (α : σ) : Unit ↪ σ := ⟨fun _ => α, fun _ _ _ => rfl⟩
@[simp] theorem only_apply {σ : Type} (α : σ) (u : Unit) : only α u = α := rfl

theorem gram_eq (σ : Type) [DecidableEq σ] (n : ℕ) (κ : ℝ) (x y : σ × Fin n) :
    gram σ n κ x y = gram σ n 1 x y * κ := by
  simp only [gram]
  split_ifs <;> simp

theorem unif_unit {Γ : Type} [Fintype Γ] {E : Unit → NameSampleSpace → Γ} (h : Unif fun ω α => E α ω) : Unif (E ()) :=
  (JetTheory.unif_pi_iff.1 h).1 ()

theorem dist_clip_le_two_mul_dist_add {L : Type*} [RkLat L] (x y : Fil L) (A : ℝ≥0) :
    dist x (x.clip A) ≤ 2 * dist x y + dist y (y.clip A) := by
  have short := (Fil.lipschitzWith_one_clip A).dist_le_mul y x
  rw [NNReal.coe_one, one_mul, dist_comm y x] at short
  linarith [dist_triangle4 x y (y.clip A) (x.clip A)]

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : JetTheory.ResData p} {n : ℕ} {ζ : Comb W n} {κ κ₁ : ℝ} {l : ℝ≥0}
  (h : IsZeta ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → NameSampleSpace → ZMod (p ^ n)}
  (hE : Unif fun ω α => E α ω)
include h hE

theorem zeta_zero : ζ E 0 = 0 := by
  rw [← zero_smul ℝ≥0 (0 : σ × Fin n → ℝ≥0), h.smul E 0 0 hE, HCone.zero_smul']

theorem zeta_single (q : σ × Fin n) (t : ℝ≥0) :
    ζ E (Pi.single q t) = ζ (E ∘ only q.1) (Pi.single ((), q.2) t) := by
  have off : ∀ r : σ × Fin n, r.1 ∉ Set.range (only q.1) → (Pi.single q t : σ × Fin n → ℝ≥0) r = 0 :=
    fun r hr => by rw [Pi.single_eq_of_ne fun e => hr ⟨(), congrArg Prod.fst e.symm⟩]
  rw [h.sub E (only q.1) _ hE off]
  congr 1
  funext r
  simp [Pi.single_apply, Prod.ext_iff]

theorem dist_zeta_clip_le (a : σ × Fin n → ℝ≥0) {c : ℝ} {A t : ℝ≥0} (hA : 0 < A) (ht : 0 < t)
    (hc : HCone.nrm (ζ E a) ≤ c * t) : dist (ζ E a) ((ζ E a).clip (A * t)) ≤ 2 * c ^ 2 / A * t := by
  have tail := h.tail E a (A * t) hE
  have fourth := pow_le_pow_left₀ (HCone.nrm_nonneg _) hc 4
  have root : (A * t : ℝ≥0) * dist (ζ E a) ((ζ E a).clip (A * t)) ≤ 2 * (c * t) ^ 2 :=
    le_of_sq_le_sq (by nlinarith [sq_nonneg ((c * t) ^ 2)]) (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast hA)]
  refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < t by exact_mod_cast ht)
  push_cast at root
  linarith

end AbcFoundations.Heights.ZetaClasses
