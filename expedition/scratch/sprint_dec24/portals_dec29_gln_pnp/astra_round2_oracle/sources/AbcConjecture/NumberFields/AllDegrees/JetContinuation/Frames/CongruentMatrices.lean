import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.TransportStatement

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Frames
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.DegreeFree
open AbcFoundations.WittJets (Normal Near homFiltration)

namespace MovesCongrOf

variable {p : ℕ} [Fact p.Prime]

theorem constantCoeff_eq_of_dvd {n : ℕ} (hn : 0 < n) {x y : Witt p} (hxy : (p : Witt p) ^ n ∣ x - y) :
    WittVector.constantCoeff x = WittVector.constantCoeff y := by
  obtain ⟨c, hc⟩ := hxy
  have hp : WittVector.constantCoeff (p : Witt p) = 0 := by
    rw [map_natCast]; exact CharP.cast_eq_zero _ p
  have h := congrArg (WittVector.constantCoeff (p := p) (R := JetTheory.Kb p)) hc
  rw [map_sub, map_mul, map_pow, hp, zero_pow hn.ne', zero_mul] at h
  exact sub_eq_zero.mp h

theorem map_constantCoeff_eq {B : Type} {n : ℕ} (hn : 0 < n) {g h : Matrix B B (Witt p)}
    (hgh : ∀ a b, (p : Witt p) ^ n ∣ g a b - h a b) :
    g.map WittVector.constantCoeff = h.map WittVector.constantCoeff :=
  Matrix.ext fun a b => constantCoeff_eq_of_dvd hn (hgh a b)

theorem constantCoeff_det {B : Type} [Fintype B] [DecidableEq B] (g : Matrix B B (Witt p)) :
    WittVector.constantCoeff g.det = (g.map WittVector.constantCoeff).det := by
  rw [RingHom.map_det]; rfl

theorem isFrame_mul {B σ : Type} [Fintype B] [DecidableEq B] {L : Matrix σ B (Witt p)} {g : Matrix B B (Witt p)}
    (hL : IsFrame L) (hg : IsUnit g.det) : IsFrame (L * g) := by
  set g' := g.map (WittVector.constantCoeff (p := p) (R := JetTheory.Kb p))
  have hg' : IsUnit g' := by
    rw [Matrix.isUnit_iff_isUnit_det, ← constantCoeff_det]; exact hg.map _
  have hrows : (fun α l => ((L * g) α l).coeff 0) =
      fun α => Matrix.vecMulLinear g' (fun l => (L α l).coeff 0) := by
    funext α l
    simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Matrix.mul_apply, g', Matrix.map_apply,
      ← WittVector.constantCoeff_apply, map_sum, map_mul]
  unfold IsFrame
  rw [hrows]
  refine LinearIndependent.map' hL _ (LinearMap.ker_eq_bot.mpr ?_)
  exact Matrix.vecMul_injective_iff_isUnit.mpr hg'

theorem dvd_mul_sub {B σ : Type} [Fintype B] {n : ℕ} (L : Matrix σ B (Witt p)) {g h : Matrix B B (Witt p)}
    (hgh : ∀ a b, (p : Witt p) ^ n ∣ g a b - h a b) (α : σ) (l : B) :
    (p : Witt p) ^ n ∣ (L * g) α l - (L * h) α l := by
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun k _ => by rw [← mul_sub]; exact dvd_mul_of_dvd_right (hgh k l) _

end MovesCongrOf

open MovesCongrOf in
theorem movesCongrOf : MovesCongrOf := by
  intro p _ _ W n ζ ξ κ hn _ _ hξ B _ _ g h hgh hg
  obtain ⟨hdet, hmove⟩ := hg
  refine ⟨?_, fun Z I τ _ _ L a hZ hL => ?_⟩
  · refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
    rw [← WittVector.constantCoeff_apply, constantCoeff_det, ← map_constantCoeff_eq hn hgh, ← constantCoeff_det]
    exact (hdet.map WittVector.constantCoeff).ne_zero
  · obtain ⟨E, hE, hnear⟩ := hmove Z L a hZ hL
    refine ⟨E, hE, fun ε hε => ?_⟩
    obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, hpts⟩ := hnear ε hε
    refine ⟨Φ, Ψ, hΦ, hΨ, hinv, fun i => ?_⟩
    have hc := hξ.congr Z (L i * g) (L i * h) (a i) hZ (isFrame_mul (hL i) hdet) (dvd_mul_sub (L i) hgh)
    have hi : Near (homFiltration hΦ (ξ E (L i) (a i))) (ξ Z (L i * g) (a i)) ε := hpts i
    rw [hc] at hi
    exact hi

end AbcNumberFields.DegreeFree.Continued.Frames
