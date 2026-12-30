import Mathlib
import ZilberPink.ModularCurves.GaloisOrbits.LemmaStatements
import ZilberPink.ModularCurves.JInvariant.Lemmas

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.G

namespace CyclicGenerator

theorem beta_ne (L : PeriodPair) (β : ℂ) (g : Matrix (Fin 2) (Fin 2) ℤ) (hdet : 0 < g.det)
    (h1 : β * L.ω₁ = (g 0 0 : ℂ) * L.ω₁ + (g 0 1 : ℂ) * L.ω₂)
    (h2 : β * L.ω₂ = (g 1 0 : ℂ) * L.ω₁ + (g 1 1 : ℂ) * L.ω₂) : β ≠ 0 := by
  intro hb
  subst hb
  have e1 := LinearIndependent.pair_iff.mp L.indep (g 0 0 : ℝ) (g 0 1 : ℝ)
    (by simp only [Complex.real_smul, Complex.ofReal_intCast]; linear_combination -h1)
  have e2 := LinearIndependent.pair_iff.mp L.indep (g 1 0 : ℝ) (g 1 1 : ℝ)
    (by simp only [Complex.real_smul, Complex.ofReal_intCast]; linear_combination -h2)
  have a : g 0 0 = 0 := by exact_mod_cast e1.1
  have b : g 0 1 = 0 := by exact_mod_cast e1.2
  have c : g 1 0 = 0 := by exact_mod_cast e2.1
  have d : g 1 1 = 0 := by exact_mod_cast e2.2
  rw [Matrix.det_fin_two, a, b, c, d] at hdet
  simp at hdet

end CyclicGenerator

theorem CycGenP_holds : ZilberPinkModularCurves.G.PolynomialNormAndLatticeGenerators.CycGenP := by
  intro L β g hprim hdet h1 h2
  have hb := CyclicGenerator.beta_ne L β g hdet h1 h2
  obtain ⟨γ, γ', hg⟩ := ZilberPinkModularCurves.J.J5a_holds g hprim hdet
  have hγ := γ.2
  have hγ' := γ'.2
  rw [Matrix.det_fin_two] at hγ hγ'
  have entry : ∀ i j, g i j = ((γ' : Matrix (Fin 2) (Fin 2) ℤ) * ZilberPinkModularCurves.J.dg g.det *
      (γ : Matrix (Fin 2) (Fin 2) ℤ)) i j := fun i j => by rw [← hg]
  have g00 := entry 0 0
  have g01 := entry 0 1
  have g10 := entry 1 0
  have g11 := entry 1 1
  simp only [ZilberPinkModularCurves.J.dg, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at g00 g01 g10 g11
  set p := (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0
  set q := (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1
  set r := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0
  set s := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1
  set p' := (γ' : Matrix (Fin 2) (Fin 2) ℤ) 0 0
  set q' := (γ' : Matrix (Fin 2) (Fin 2) ℤ) 0 1
  set r' := (γ' : Matrix (Fin 2) (Fin 2) ℤ) 1 0
  set s' := (γ' : Matrix (Fin 2) (Fin 2) ℤ) 1 1
  have E1 : -r' * g 0 0 + p' * g 1 0 = r := by
    rw [g00, g10]; linear_combination r * hγ'
  have E2 : -r' * g 0 1 + p' * g 1 1 = s := by
    rw [g01, g11]; linear_combination s * hγ'
  have E1c : (-(r' : ℂ)) * (g 0 0 : ℂ) + (p' : ℂ) * (g 1 0 : ℂ) = (r : ℂ) := by exact_mod_cast E1
  have E2c : (-(r' : ℂ)) * (g 0 1 : ℂ) + (p' : ℂ) * (g 1 1 : ℂ) = (s : ℂ) := by exact_mod_cast E2
  have hγc : (p : ℂ) * s - q * r = 1 := by exact_mod_cast hγ
  have hβΛ : ∀ y ∈ L.lattice, β * y ∈ L.lattice := by
    intro y hy
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hy
    refine PeriodPair.mem_lattice.mpr ⟨m * g 0 0 + n * g 1 0, m * g 0 1 + n * g 1 1, ?_⟩
    push_cast
    linear_combination (-(m : ℂ)) * h1 - (n : ℂ) * h2
  refine ⟨((p : ℂ) * L.ω₁ + (q : ℂ) * L.ω₂) / β, fun z => ⟨fun hz => ?_, fun ⟨k, hk⟩ => ?_⟩⟩
  · obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hz
    refine ⟨a * s - b * r, PeriodPair.mem_lattice.mpr ⟨(b * p - a * q) * (-r'), (b * p - a * q) * p', ?_⟩⟩
    apply mul_left_cancel₀ hb
    have hw : β * (((p : ℂ) * L.ω₁ + (q : ℂ) * L.ω₂) / β) = (p : ℂ) * L.ω₁ + (q : ℂ) * L.ω₂ := by
      field_simp
    rw [mul_sub, mul_left_comm, hw]
    push_cast
    linear_combination hab + ((a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂) * hγc
      - ((b : ℂ) * p - (a : ℂ) * q) * (r' : ℂ) * h1 + ((b : ℂ) * p - (a : ℂ) * q) * (p' : ℂ) * h2
      + ((b : ℂ) * p - (a : ℂ) * q) * L.ω₁ * E1c + ((b : ℂ) * p - (a : ℂ) * q) * L.ω₂ * E2c
  · have hm := hβΛ _ hk
    have hw : β * (((p : ℂ) * L.ω₁ + (q : ℂ) * L.ω₂) / β) = (p : ℂ) * L.ω₁ + (q : ℂ) * L.ω₂ := by
      field_simp
    have hkw : β * ((k : ℂ) * (((p : ℂ) * L.ω₁ + (q : ℂ) * L.ω₂) / β)) ∈ L.lattice := by
      rw [mul_left_comm, hw]
      exact PeriodPair.mem_lattice.mpr ⟨k * p, k * q, by push_cast; ring⟩
    have := add_mem hm hkw
    rwa [← mul_add, sub_add_cancel] at this

end ZilberPinkModularCurves.G
