module

public import AbcConjecture.Foundations.Places.PureIndexFunction
public import AbcConjecture.Foundations.Places.Torsion.Shifts
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLengthPower

@[expose] public section

open scoped ENNReal
noncomputable section
namespace AbcFoundations.Contact
open PP PP.Sub Closed
variable {T : Closed} {ι κ : Type} [Fintype ι] [Fintype κ] {I I' Y Y' : T.Sub ι} {q : ℝ}

theorem map_add_le {R : Type} [CommRing R] {M : PP.{0} R} (t t' : Matrix κ ι R) (S : M.Sub ι) :
    S.map (t + t') ≤ S.map t ⊔ S.map t' := by
  rintro _ ⟨x, hx, rfl⟩
  exact mem_sup.2 ⟨_, ⟨x, hx, rfl⟩, _, ⟨x, hx, rfl⟩, (act_add t t' x).symm⟩

theorem map_le_of_dvd {ℓ : ℕ} (hT : T.AtPrime ℓ) {c : ℤ} (hc : c ≠ 0) {t t' : Matrix κ ι ℤ}
    (h : ∀ k i, c ∣ t k i - t' k i) (hY : Y ≤ T.o.pow ι) :
    Y.map t ≤ Y.map t' ⊔ T.pw (padicValInt ℓ c) (T.o.pow κ) := by
  classical
  choose s hs using h
  have e : t = t' + (c • (1 : Matrix κ κ ℤ)) * Matrix.of s := by
    rw [Matrix.smul_mul, Matrix.one_mul]
    ext k i
    simp [← hs k i]
  rw [← hT _ o_mem_C c hc, e]
  refine (map_add_le _ _ _).trans (sup_le_sup_left ?_ _)
  rw [← map_map]
  exact map_mono _ ((map_mono _ hY).trans (map_pow_le _ _))

theorem rel_add_rel_eq_mul_rank (hI : T.Pure I) (hY : Y ≤ I) (hq : 0 ≤ q) :
    T.rel I (Y ⊔ T.pw q I) + T.rel Y (T.pw q (T.o.pow ι)) = ENNReal.ofReal (q * T.rk I) := by
  have e : T.rel Y (T.pw q (T.o.pow ι)) = T.rel Y (T.pw q I) :=
    T.rel_congr (by rw [← hI.2.2 q hq, ← inf_assoc, inf_eq_left.2 hY])
  rw [e, ← T.rel_sup_left Y, ← T.rel_add le_sup_right (sup_le hY (PlaceTorsion.pow_le_self_of_pure hI hq)),
    PlaceTorsion.rel_piPow_of_pure hI hq]

theorem rel_sup_uniformizerPow_congr (hI : T.Pure I) (hI' : T.Pure I') (hr : T.rk I = T.rk I') (hY : Y ≤ I) (hY' : Y' ≤ I')
    (hq : 0 ≤ q) (h : Y ⊔ T.pw q (T.o.pow ι) = Y' ⊔ T.pw q (T.o.pow ι)) :
    T.rel I (Y ⊔ T.pw q I) = T.rel I' (Y' ⊔ T.pw q I') := by
  have e := rel_add_rel_eq_mul_rank hI hY hq
  have e' := rel_add_rel_eq_mul_rank hI' hY' hq
  have fin : T.rel Y' (T.pw q (T.o.pow ι)) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_add_self.trans e'.le)
  rw [← T.rel_sup_left Y (T.pw q (T.o.pow ι)), h, T.rel_sup_left, hr, ← e'] at e
  exact (ENNReal.add_left_inj fin).1 e

theorem rel_sup_uniformizerPow_mul_le (hI : I ∈ T.C ι) (hY : Y ∈ T.C ι) (hq : 0 ≤ q) (n : ℕ) :
    T.rel I (Y ⊔ T.pw (n * q) I) ≤ n * T.rel I (Y ⊔ T.pw q I) := by
  induction n with
  | zero => simp [T.rel_of_le, uniformizerPow_zero hI]
  | succ n ih =>
    have layer : T.rel (Y ⊔ T.pw (n * q) I) (Y ⊔ T.pw ((n + 1 : ℕ) * q) I) ≤ T.rel I (Y ⊔ T.pw q I) := by
      have hC : Y ⊔ T.pw q I ∈ T.C ι := (T.C ι).sup_mem hY (T.power_mem_aux _ _ hI)
      rw [T.rel_sup_of_le le_sup_left, ← rel_uniformizerPow_eq_rel (n * q) hI hC, uniformizerPow_sup _ hY (T.power_mem_aux _ _ hI), ← uniformizerPow_add _ _ hI,
        Nat.cast_succ, add_one_mul]
      exact T.rel_anti_right _ (sup_le_sup_right (T.powUniformizerLe _ (by positivity) Y hY) _)
    refine (T.rel_triangle _ (Y ⊔ T.pw (n * q) I) _).trans ?_
    rw [Nat.cast_succ (R := ℝ≥0∞), add_one_mul]
    exact add_le_add ih layer

theorem rel_le_of_chain {H : ℕ → T.Sub ι} (pure : ∀ i, T.Pure (H i)) (mono : ∀ i, H i ≤ H (i + 1))
    {Z : T.Sub ι} (h₀ : H 0 ≤ Z) (hq : 0 ≤ q) (step : ∀ i, T.pw q (H (i + 1)) ≤ H i ⊔ Z) (n : ℕ) :
    T.rel (H n) Z + ENNReal.ofReal (q * T.rk (H 0)) ≤ ENNReal.ofReal (q * T.rk (H n)) := by
  induction n with
  | zero => rw [T.rel_of_le h₀, zero_add]
  | succ n ih =>
    have layer := rel_add_rel_eq_mul_rank (pure (n + 1)) (mono n) hq
    rw [PlaceTorsion.rel_window_of_pure₂ (pure n) hq] at layer
    have h₁ : T.rel (H (n + 1)) (H n ⊔ Z) ≤ T.rel (H (n + 1)) (H n ⊔ T.pw q (H (n + 1))) :=
      T.rel_anti_right _ (sup_le le_sup_left (step n))
    have h₂ := T.rel_triangle (H (n + 1)) (H n ⊔ Z) Z
    rw [T.rel_sup_left] at h₂
    calc _ ≤ T.rel (H (n + 1)) (H n ⊔ Z) + T.rel (H n) Z + _ := add_le_add h₂ le_rfl
      _ = T.rel (H (n + 1)) (H n ⊔ Z) + (T.rel (H n) Z + _) := add_assoc _ _ _
      _ ≤ _ := (add_le_add h₁ ih).trans layer.le

end AbcFoundations.Contact
