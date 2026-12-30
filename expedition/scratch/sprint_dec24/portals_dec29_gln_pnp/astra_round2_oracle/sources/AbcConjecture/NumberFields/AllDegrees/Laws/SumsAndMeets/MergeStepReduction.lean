import AbcConjecture.NumberFields.AllDegrees.Laws.SumsAndMeets.MergeStatement

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.Box
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

namespace RedBoxStep

theorem intMatrixCast_map_residue (A : Host) (π : A.FieldPair) {ι κ : Type} (t : Matrix κ ι ℤ) :
    (intCastMatrix₂ (𝓞 A.F) t).map π.res = intCastMatrix₂ _ t := by
  ext k i
  simp

theorem toField_intMatrixCast_eq (A : Host) {ι κ : Type} (t : Matrix κ ι ℤ) : toField (intCastMatrix₂ (𝓞 A.F) t) = intCastMatrix₂ A.F t := by
  ext k i
  simp

theorem red_map_le (A : Host) (π : A.FieldPair) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) : (A.B.red π S).map (intCastMatrix₂ _ t) ≤ A.B.red π (S.map (intCastMatrix₂ A.F t)) := by
  simpa only [intMatrixCast_map_residue, toField_intMatrixCast_eq] using A.B.red_op π (intCastMatrix₂ (𝓞 A.F) t) S

theorem bar_map_le (A : Host) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) : (A.B.bar ℓ S).map t ≤ A.B.bar ℓ (S.map (intCastMatrix₂ A.F t)) := by
  simpa only [A.B.op_int, toField_intMatrixCast_eq] using A.B.bar_op ℓ (intCastMatrix₂ (𝓞 A.F) t) S

theorem intMatrixCast_selectionMatrix (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) : intCastMatrix₂ R (selectionMatrix₂ ℤ f) = selectionMatrix₂ R f :=
  selectionMatrix_map₂ (Int.castRingHom R) f

theorem intMatrixCast_selectionMatrix_transpose (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) :
    intCastMatrix₂ R (selectionMatrix₂ ℤ f).transpose = (selectionMatrix₂ R f).transpose := by
  rw [← intMatrixCast_selectionMatrix R]
  rfl

theorem intMatrixCast_ones (R : Type) [CommRing R] (J : Type) :
    intCastMatrix₂ R (fun (_ : Unit) (_ : Unit × J) => (1 : ℤ)) = fun _ _ => 1 := by
  funext _ _
  exact Int.cast_one

theorem red_pi_le (A : Host) (π : A.FieldPair) {J : Type} [Fintype J] (S : J → A.M.Sub Unit) :
    A.B.red π (PP.Sub.pi S) ≤ PP.Sub.pi fun j => A.B.red π (S j) := by
  rw [PP.Sub.pi_eq_inf fun j => A.B.red π (S j)]
  refine Finset.le_inf fun j _ => PP.Sub.map_le_iff_le_comap.1 ?_
  have h := red_map_le A π (selectionMatrix₂ ℤ fun i : Unit => (i, j)) (PP.Sub.pi S)
  rw [intMatrixCast_selectionMatrix, intMatrixCast_selectionMatrix] at h
  refine h.trans ((A.B.red π).mono (PP.Sub.map_le_iff_le_comap.2 ?_))
  rw [PP.Sub.pi_eq_inf S]
  exact Finset.inf_le (Finset.mem_univ j)

theorem bar_le_map_pi (A : Host) (ℓ : Nat.Primes) {J : Type} [Fintype J] (S : J → A.M.Sub Unit) (j : J) :
    A.B.bar ℓ (S j) ≤ (A.B.bar ℓ (PP.Sub.pi S)).map (Matrix.of fun (_ : Unit) (_ : Unit × J) => (1 : ℤ)) := by
  classical
  have one : Matrix.of (fun (_ : Unit) (_ : Unit × J) => (1 : ℤ)) * (selectionMatrix₂ ℤ fun i : Unit => (i, j)).transpose = 1 := by
    ext a b
    simp [Matrix.mul_apply, selectionMatrix₂]
  have inc : (S j).map (intCastMatrix₂ A.F (selectionMatrix₂ ℤ fun i : Unit => (i, j)).transpose) ≤ PP.Sub.pi S := by
    rw [intMatrixCast_selectionMatrix_transpose]
    exact PP.Sub.map_le_pi S j
  have key := PP.Sub.map_mono (Matrix.of fun (_ : Unit) (_ : Unit × J) => (1 : ℤ))
    ((bar_map_le A ℓ _ (S j)).trans ((A.B.bar ℓ).mono inc))
  rwa [PP.Sub.map_map, one, PP.Sub.map_one] at key

theorem sum_rel_red_sup_le (A : Host) (P : Nat.Primes) (s' : Finset (A.O →+* Witt P)) {J : Type} (s : Finset J)
    (S : J → A.M.Sub Unit) :
    ∑ τ ∈ s', (A.A₀.res P).M.rel (A.B.red ⟨P, τ⟩ (s.sup S)) (s.sup fun j => A.B.red ⟨P, τ⟩ (S j)) ≤
      Module.finrank ℚ A.F * (A.B.pl P).T.rel (A.B.bar P (s.sup S)) (s.sup fun j => A.B.bar P (S j)) := by
  have h := A.B.red_map P s' (fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) (PP.Sub.pi fun j : s => S j)
  rw [intMatrixCast_ones, PP.Sub.map_pi_add, Finset.univ_eq_attach, Finset.sup_attach s S, intMatrixCast_ones] at h
  refine le_trans (Finset.sum_le_sum fun τ _ => ?_) (h.trans (mul_le_mul_of_nonneg_left ?_ zero_le))
  · refine (A.A₀.res P).M.rel_anti_right _ ((PP.Sub.map_mono _ (red_pi_le A ⟨P, τ⟩ fun j : s => S j)).trans ?_)
    rw [PP.Sub.map_pi_add, Finset.univ_eq_attach, Finset.sup_attach s fun j => A.B.red ⟨P, τ⟩ (S j)]
  · exact (A.B.pl P).T.rel_anti_right _ (Finset.sup_le fun j hj => bar_le_map_pi A P (fun j : s => S j) (⟨j, hj⟩ : s))

end RedBoxStep

open RedBoxStep in
theorem redBoxStep_of (fin : ColIndexFinite) : RedBoxStep := by
  intro A y z R P s' i fy fz hy hz
  have step : ∀ {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {y z : M.F}, HarderNarasimhan.IsIntegerLabel y R → HarderNarasimhan.IsIntegerLabel z R →
      (y ⊞₂ z).step (i : ℝ) =
        (Finset.Icc (-(R : ℤ)) R).sup fun j : ℤ => y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ) := by
    intro K _ M y z hy hz
    simpa only [mul_one, div_one, Nat.floor_natCast] using
      (mesh_iff_intLab.2 hy).box_step one_pos (mesh_iff_intLab.2 hz) i
  have hfin := (fin A y z R i fy fz hy hz).1 P
  rw [colIndex, step hy hz] at hfin ⊢
  have real := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hfin)
    (sum_rel_red_sup_le A P s' (Finset.Icc (-(R : ℤ)) R) fun j : ℤ => y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ))
  rw [ENNReal.toReal_sum fun _ _ => FiniteLengthSystem.rel_ne_top _ _, ENNReal.toReal_mul, ENNReal.toReal_natCast] at real
  refine le_trans (Finset.sum_le_sum fun τ _ => ?_) real
  have low : ((Finset.Icc (-(R : ℤ)) R).sup fun j : ℤ => A.red ⟨P, τ⟩ (y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ))) ≤
      A.red ⟨P, τ⟩ ((Finset.Icc (-(R : ℤ)) R).sup fun j : ℤ => y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ)) :=
    Finset.sup_le fun j hj => (A.red ⟨P, τ⟩).mono
      (Finset.le_sup (f := fun j : ℤ => y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ)) hj)
  rw [Host.reduceFiltration_step, step hy hz, step (Host.isIntegerLabel_reduceFiltration _ hy) (Host.isIntegerLabel_reduceFiltration _ hz)]
  simp only [Host.reduceFiltration_step]
  refine (ValLat.rel_anti_right _ (Finset.sup_mono_fun fun j _ => (A.red ⟨P, τ⟩).mono.map_inf_le _ _)).trans ?_
  rw [ValLat.rel, inf_eq_right.2 low, FiniteLengthSystem.val_eq_length, FiniteLengthSystem.val_eq_length, ← FiniteLengthSystem.toReal_rel_of_le low]

end AbcNumberFields.DegreeFree.Laws.Box
