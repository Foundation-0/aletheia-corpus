import AbcConjecture.NumberFields.AllDegrees.BinaryForms.Statement

noncomputable section
namespace AbcNumberFields.DegreeFree.Form
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

namespace BarPowerNe

theorem ev_bar_X {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ} (ζ : Pt p ι K) (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (bar p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (uni p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [uni, WittVector.coeff_mk]
  rw [bar, aeval_X, this, map_pow]
  exact congrArg (· ^ p ^ m) (ev_X (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)

theorem coeff_zero_ne_zero {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {w : WittVector p K} (hw : IsUnit w) :
    w.coeff 0 ≠ 0 :=
  (hw.map (WittVector.constantCoeff (p := p) (R := K))).ne_zero

end BarPowerNe

theorem barPowerNe : BarPowerNe := by
  intro p _ ι n z a E hn ha
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [map_pow, map_pow, BarPowerNe.ev_bar_X]
  exact pow_ne_zero _ (pow_ne_zero _ (BarPowerNe.coeff_zero_ne_zero ha))

end AbcNumberFields.DegreeFree.Form
