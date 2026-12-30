module

public import AbcConjecture.Foundations.Heights.Transfer.ZetaCone

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights.JetTiling
open HCone JetTheory Function

variable {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}

section Unif
variable {R : Type} [CommRing R] [Fintype R] {E : σ → NameSampleSpace → R}

theorem unif_shear (hE : Unif fun ω δ => E δ ω) (hne : α ≠ γ) {β : R} (hβ : IsUnit β) (χ : R) :
    Unif fun ω δ => update E α (fun ω => β * E α ω + χ * E γ ω) δ ω := by
  obtain ⟨β, rfl⟩ := hβ
  let e : (σ → R) ≃ (σ → R) :=
    { toFun := fun x => update x α (β * x α + χ * x γ)
      invFun := fun y => update y α (↑β⁻¹ * (y α - χ * y γ))
      left_inv := fun x => by simp [update_of_ne hne.symm]
      right_inv := fun y => by simp [update_of_ne hne.symm] }
  convert hE.comp (balanced_equiv e) using 1
  funext ω δ
  exact apply_update (fun _ (Z : NameSampleSpace → R) => Z ω) E α _ δ

theorem unif_two (hE : Unif fun ω δ => E δ ω) (hne : α ≠ γ) : Unif fun ω => (E α ω, E γ ω) :=
  hE.comp (balanced_hom ((Pi.evalAddMonoidHom (fun _ => R) α).prod (Pi.evalAddMonoidHom (fun _ => R) γ))
    fun x => ⟨update (fun _ => x.2) α x.1, by simp [update_of_ne hne.symm]⟩)
end Unif

section Residues
variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ}

theorem exists_lift {β χ : ZMod (p ^ n)} {s : ZMod p} (h : s * reduceModPrime β = reduceModPrime χ) :
    ∃ χ' : ZMod (p ^ n), χ = β * s.val + p * χ' := by
  have cast : ((β.val * s.val : ℤ) : ZMod p) = ((χ.val : ℤ) : ZMod p) := by
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, mul_comm]
    exact h
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 cast
  refine ⟨k, ?_⟩
  have := congrArg (Int.cast : ℤ → ZMod (p ^ n)) hk
  push_cast at this
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at this
  linear_combination this

theorem exists_lift_one (χ : ZMod (p ^ n)) : ∃ χ' : ZMod (p ^ n), χ = 1 * (reduceModPrime χ).val + p * χ' := by
  refine ⟨(χ.val / p : ℕ), ?_⟩
  rw [reduceModPrime, ZMod.val_natCast, one_mul, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div, ZMod.natCast_zmod_val]

theorem isUnit_sub {s t : ZMod p} (h : s ≠ t) : IsUnit ((t.val : ZMod (p ^ n)) - s.val) := by
  have prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 Fact.out
  have ndvd : ¬ (p : ℤ) ∣ t.val - s.val := fun d => h (by
    simpa using (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 d)
  have := (ZMod.coe_int_isUnit_iff_isCoprime ((t.val : ℤ) - s.val) (p ^ n)).2 (by
    rw [Nat.cast_pow]
    exact (prime.irreducible.coprime_iff_not_dvd.2 ndvd).pow_left)
  simpa using this
end Residues

variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ} {E : σ → NameSampleSpace → ZMod (p ^ n)}

def lineForm (E : σ → NameSampleSpace → ZMod (p ^ n)) (α γ : σ) (s : ZMod p) (ω : NameSampleSpace) : ZMod (p ^ n) := E α ω + s.val * E γ ω
def line (E : σ → NameSampleSpace → ZMod (p ^ n)) (α γ : σ) (s : ZMod p) : σ → NameSampleSpace → ZMod (p ^ n) :=
  update E α (lineForm E α γ s)
def cross (E : σ → NameSampleSpace → ZMod (p ^ n)) (α γ : σ) (s t : ZMod p) : σ → NameSampleSpace → ZMod (p ^ n) :=
  update (line E α γ s) γ (lineForm E α γ t)

section Algebra
omit [Fintype σ] [Fact p.Prime] [NeZero p]

theorem line_eq (s : ZMod p) : line E α γ s = update E α fun ω => 1 * E α ω + s.val * E γ ω := by
  simp only [one_mul]
  rfl

theorem cross_eq (hne : α ≠ γ) (s t : ZMod p) : cross E α γ s t = update (line E α γ s) γ
    fun ω => ((t.val : ZMod (p ^ n)) - s.val) * line E α γ s γ ω + 1 * line E α γ s α ω := by
  rw [cross]
  congr 1
  funext ω
  simp only [line, lineForm, update_self, update_of_ne hne.symm]
  ring

theorem cross_swap (hne : α ≠ γ) (s t : ZMod p) : cross E α γ t s ∘ Equiv.swap α γ = cross E α γ s t := by
  funext δ
  rcases eq_or_ne δ α with rfl | hα
  · simp [cross, line, update_of_ne hne]
  rcases eq_or_ne δ γ with rfl | hγ
  · simp [cross, line, update_of_ne hne]
  · simp [cross, line, Equiv.swap_apply_of_ne_of_ne hα hγ, update_of_ne hα, update_of_ne hγ]
end Algebra

variable (hE : Unif fun ω δ => E δ ω) (hne : α ≠ γ)
include hE hne

omit [Fact p.Prime] in
theorem unif_line (s : ZMod p) : Unif fun ω δ => line E α γ s δ ω :=
  line_eq (E := E) s ▸ unif_shear hE hne isUnit_one _

theorem unif_cross {s t : ZMod p} (h : s ≠ t) : Unif fun ω δ => cross E α γ s t δ ω :=
  cross_eq (E := E) hne s t ▸ unif_shear (unif_line hE hne s) hne.symm (isUnit_sub h) _

variable {W : JetTheory.ResData p} {η : ℝ} {Λ : Finset ℝ} (𝒥 : JetTheory.Jets W n η Λ) {w : σ × Λ × Fin n → ℝ≥0}

theorem comb_shear {β : ZMod (p ^ n)} (hβ : IsUnit β) (χ : ZMod (p ^ n))
    (h : ∀ l m, lev (fun j => w (α, l, j)) m ≤ lev (fun j => w (γ, l, j)) m) :
    𝒥.comb (update E α fun ω => β * E α ω + χ * E γ ω) w = 𝒥.comb E w := by
  obtain ⟨β, rfl⟩ := hβ
  simpa using 𝒥.shear E w α γ β χ 0 hne hE h

theorem comb_line {β χ χ' : ZMod (p ^ n)} (hβ : IsUnit β) {s : ZMod p} (hs : χ = β * s.val + p * χ')
    (h : ∀ l m, lev (fun j => w (α, l, j)) (m + 1) ≤ lev (fun j => w (γ, l, j)) m) :
    𝒥.comb (update E α fun ω => β * E α ω + χ * E γ ω) w = 𝒥.comb (line E α γ s) w := by
  obtain ⟨β, rfl⟩ := hβ
  rw [← 𝒥.shear (line E α γ s) w α γ β χ' 1 hne (unif_line hE hne s) h, line, update_idem]
  congr 2
  funext ω
  simp only [hs, lineForm, update_self, update_of_ne hne.symm, Fin.val_one, pow_one]
  ring

theorem comb_line_const (s : ZMod p) (h : ∀ l m, lev (fun j => w (α, l, j)) m ≤ lev (fun j => w (γ, l, j)) m) :
    𝒥.comb (line E α γ s) w = 𝒥.comb E w := by
  rw [line_eq, comb_shear hE hne 𝒥 isUnit_one _ h]

theorem comb_cross {s t : ZMod p} (hst : s ≠ t)
    (h : ∀ l m, lev (fun j => w (γ, l, j)) m ≤ lev (fun j => w (α, l, j)) m) :
    𝒥.comb (line E α γ s) w = 𝒥.comb (cross E α γ s t) w := by
  rw [cross_eq hne, comb_shear (unif_line hE hne s) hne.symm 𝒥 (isUnit_sub hst) _ h]

theorem comb_cross_swap {s t : ZMod p} (hst : s ≠ t)
    (h : ∀ l m, lev (fun j => w (γ, l, j)) m ≤ lev (fun j => w (α, l, j)) m) :
    𝒥.comb (line E α γ t) w = 𝒥.comb (cross E α γ s t) fun q => w (Equiv.swap α γ q.1, q.2) := by
  rw [comb_cross hE hne 𝒥 hst.symm h, ← cross_swap hne s t]
  exact 𝒥.sub _ (Equiv.swap α γ).toEmbedding w (unif_cross hE hne hst.symm) fun q hq =>
    absurd ((Equiv.swap α γ).surjective q.1) hq

end AbcFoundations.Heights.JetTiling
