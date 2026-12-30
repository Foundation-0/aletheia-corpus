module

public import AbcConjecture.Foundations.Places.PureIndexFunction
public import AbcConjecture.Foundations.Places.FiltrationHeights.Mesh
public import AbcConjecture.Foundations.Places.DegreeExistence.Preparation.Elements
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLength

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard

theorem intCastMatrix_mul_eq_one {ι κ : Type} [Fintype κ] [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ}
    (R : Type) [CommRing R] (h : s * t = 1) : intCastMatrix₂ R s * intCastMatrix₂ R t = 1 := by
  have := Matrix.map_mul (L := s) (M := t) (f := Int.castRingHom R)
  rw [h, Matrix.map_one _ (map_zero _) (map_one _)] at this
  exact this.symm

theorem intCastMatrix_bijectionMatrix {ι κ : Type} (R : Type) [CommRing R] (e : ι ≃ κ) : intCastMatrix₂ R (bijectionMatrix ℤ e) = bijectionMatrix R e := by
  ext k i
  simp [bijectionMatrix]

theorem bijectionMatrix_symm_mul {ι κ : Type} [Fintype κ] [DecidableEq ι] (e : ι ≃ κ) : bijectionMatrix ℤ e.symm * bijectionMatrix ℤ e = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e j) (fun k _ hk => by simp [bijectionMatrix, hk.symm]) (by simp)]
  simp [bijectionMatrix, Matrix.one_apply, eq_comm]

theorem PP.Sub.map_pi_add {R : Type} [CommRing R] {M : PP.{0} R} {J : Type} [Fintype J] (U : J → M.Sub Unit) :
    (PP.Sub.pi U).map (fun (_ : Unit) (_ : Unit × J) => (1 : R)) = Finset.univ.sup U := by
  refine (PP.Sub.span_eq_map_pi (fun (_ : Unit) (_ : J) => (1 : R)) U).symm.trans ?_
  refine Finset.sup_congr rfl fun j _ => ?_
  have one : (fun _ _ => 1 : Matrix Unit Unit R) = 1 := by ext; simp
  exact (congrArg (fun t : Matrix Unit Unit R => (U j).map t) one).trans (PP.Sub.map_one _)

namespace Arith
variable {A : Arith} {ι κ : Type} [Fintype ι] [Fintype κ] (ℓ : Nat.Primes)

theorem ker_split [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    ker t S = ⊥ := by
  rw [ker, PP.Sub.ker_eq_bot (intCastMatrix_mul_eq_one ℚ h), inf_bot_eq]

theorem bAt_bot (n : A.X ℓ) : A.bAt ℓ (⊥ : A.M.Sub ι) n = 0 := by
  rw [bAt, bar_bot, Closed.bSub_bot n.pt.2]

theorem bAt_top {n : A.X ℓ} (hn : (A.pl ℓ).vol n = 0) : A.bAt ℓ (⊤ : A.M.Sub ι) n = 0 := by
  rw [bAt, bar_top, Closed.bSub_top n.pt.2, ← Place.vol, hn, mul_zero]

theorem bAt_directSum (S : A.M.Sub ι) (S' : A.M.Sub κ) (n : A.X ℓ) :
    A.bAt ℓ (subDirectSum S S') n = A.bAt ℓ S n + A.bAt ℓ S' n := by
  rw [bAt, subDirectSum, A.bar_oplus, Closed.bSub_oplus (A.bar_pure ℓ S).1 (A.bar_pure ℓ S').1 n.pt.2, bAt, bAt]

theorem bAt_img_split [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι)
    (n : A.X ℓ) : A.bAt ℓ (img t S) n = A.bAt ℓ S n := by
  rw [bAt, bar_img_split ℓ h, Closed.bSub_map_split h (A.bar_pure ℓ S).1 n.pt.2, bAt]

theorem bAt_perm (e : ι ≃ κ) (S : A.M.Sub ι) (n : A.X ℓ) : A.bAt ℓ (perm e S) n = A.bAt ℓ S n := by
  classical
  rw [← bAt_img_split ℓ (bijectionMatrix_symm_mul e) S n, img, intCastMatrix_bijectionMatrix]

theorem bAt_tensorDirectSum (U : ι → A.M.Sub Unit) (n : A.X ℓ) : A.bAt ℓ (HarderNarasimhan.directSumSub U) n = ∑ j, A.bAt ℓ (U j) n := by
  revert U
  refine Fintype.induction_empty_option (P := fun ι _ => ∀ U : ι → A.M.Sub Unit,
    A.bAt ℓ (HarderNarasimhan.directSumSub U) n = ∑ j, A.bAt ℓ (U j) n) (fun α β _ e ih U => ?_) (fun U => ?_) (fun α _ ih U => ?_) ι
  · let : Fintype α := .ofEquiv β e.symm
    have h := bAt_perm ℓ e (HarderNarasimhan.directSumSub (U ∘ e)) n
    rw [SubobjectElements.perm_familyDirectSum, Function.comp_assoc, e.self_comp_symm, Function.comp_id, ih] at h
    rw [h, ← e.sum_comp]
    rfl
  · rw [SubobjectElements.eq_of_isEmpty (HarderNarasimhan.directSumSub U) ⊥, bAt_bot, Fintype.sum_empty]
  · have h := bAt_perm ℓ (Equiv.optionEquivSumPUnit α) (HarderNarasimhan.directSumSub U) n
    have e : U ∘ (Equiv.optionEquivSumPUnit α).symm = Sum.elim (U ∘ some) fun _ : Unit => U none := by
      funext j
      cases j <;> rfl
    rw [SubobjectElements.perm_familyDirectSum, e, SubobjectElements.tensorDirectSum_elim_eq_subDirectSum, SubobjectElements.tensorDirectSum_unit_eq, bAt_directSum, ih] at h
    rw [← h, Fintype.sum_option, add_comm]
    rfl

theorem b_eq_integral_bAt {y : A.M.F} (hy : (range y.step).Finite) {n : A.X ℓ} (hn : (A.pl ℓ).vol n = 0) :
    (A.pl ℓ).b y n = ∫ a, A.bAt ℓ (y.step a) n := by
  simp only [(A.pl ℓ).b_eq_integral y hy n hn, bAt, A.bar_unit]

theorem tauAtE_add [DecidableEq ι] (S S' : A.M.Sub ι) :
    A.tauAtE ℓ (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) (subDirectSum S S') =
      (A.pl ℓ).T.rel (A.bar ℓ (S ⊔ S')) (A.bar ℓ S ⊔ A.bar ℓ S') := by
  have cast : intCastMatrix₂ ℚ (Matrix.fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) = Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp [Matrix.one_apply]
  simp only [tauAtE, subDirectSum, cast, A.bar_oplus, PP.Sub.map_fromCols, PP.Sub.map_one]

theorem bAt_sup (d : Degree A) {S S' : A.M.Sub ι} (hS : A.Word S) (hS' : A.Word S') (n : A.X ℓ) :
    A.bAt ℓ S n + A.bAt ℓ S' n - A.supDef ℓ S S' ≤ A.bAt ℓ (S ⊔ S') n + A.bAt ℓ (S ⊓ S') n := by
  classical
  have fin := tauAtE_ne_top ℓ (d.summable (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) _ (word_osum_of_word hS hS'))
  rw [tauAtE_add] at fin
  simp only [bAt, bar_inf]
  exact Closed.bSub_sup_inf (A.bar_pure ℓ S).1 (A.bar_pure ℓ S').1 (A.bar_pure ℓ _).1 ((A.bar ℓ).mono.le_map_sup S S') fin n.pt.2

theorem rel_red_sup_le (P : Nat.Primes) {J : Type} (s : Finset J) (S : J → A.M.Sub Unit) :
    (A.res P).M.rel (A.red P (s.sup S)) (s.sup fun j => A.red P (S j)) ≤
      (A.pl P).T.rel (A.bar P (s.sup S)) (s.sup fun j => A.bar P (S j)) := by
  have h := (A.red_map P (fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) (PP.Sub.pi fun j : s => S j)).2
  have cast : ∀ (R : Type) [CommRing R],
      intCastMatrix₂ R (fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) = fun _ _ => 1 := fun R _ => by
    funext _ _
    exact Int.cast_one
  rw [red_pi, bar_pi, cast, cast, PP.Sub.map_pi_add, PP.Sub.map_pi_add, PP.Sub.map_pi_add] at h
  simpa only [Finset.univ_eq_attach, Finset.sup_attach s S, Finset.sup_attach s fun j => A.red P (S j),
    Finset.sup_attach s fun j => A.bar P (S j)] using h

theorem mesh_reduceFiltration (P : Nat.Primes) {y : A.M.F} {δ R : ℝ} (hy : Mesh y δ R) : Mesh (A.reduceFiltration P y) δ R :=
  hy.mapVal _ _ _

end Arith

namespace Degree
open Arith
variable {A : Arith} (d : Degree A) {y z : A.M.F} {δ R : ℝ}
include d

theorem rel_red_box_step (hδ : 0 < δ) (fy : A.Fin' y) (fz : A.Fin' z) (hy : Mesh y δ R) (hz : Mesh z δ R)
    (P : Nat.Primes) (i : ℤ) :
    ValLat.rel ((A.reduceFiltration P (y ⊞₂ z)).step (i * δ)) ((A.reduceFiltration P y ⊞₂ A.reduceFiltration P z).step (i * δ)) ≤
      ((A.pl P).T.rel (A.bar P ((y ⊞₂ z).step (i * δ)))
        ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j =>
          A.bar P (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ)))).toReal := by
  have fin := d.col_index_ne_top hδ fy fz hy hz P i
  rw [reduceFil_step, (mesh_reduceFiltration P hy).box_step hδ (mesh_reduceFiltration P hz)]
  rw [hy.box_step hδ hz] at fin ⊢
  set s := Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊
  set S : ℤ → A.M.Sub Unit := fun j => y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ)
  have low : (s.sup fun j => A.red P (S j)) ≤ A.red P (s.sup S) :=
    Finset.sup_le fun j hj => (A.red P).mono (Finset.le_sup hj)
  refine (ValLat.rel_anti_right _ (b := s.sup fun j => A.red P (S j))
    (Finset.sup_mono_fun fun j _ => (A.red P).mono.map_inf_le _ _)).trans ?_
  rw [ValLat.rel, inf_eq_right.2 low, FiniteLengthSystem.val_eq_length, FiniteLengthSystem.val_eq_length, ← FiniteLengthSystem.toReal_rel_of_le low]
  exact ENNReal.toReal_mono fin (rel_red_sup_le P s S)

theorem l1_red_box (hδ : 0 < δ) (fy : A.Fin' y) (fz : A.Fin' z) (hy : Mesh y δ R) (hz : Mesh z δ R)
    (P : Nat.Primes) :
    ∫ p, |p.1 - p.2| ∂Fil.law2 (A.reduceFiltration P (y ⊞₂ z)) (A.reduceFiltration P y ⊞₂ A.reduceFiltration P z) ≤ 2 * A.col P y z := by
  have hw := mesh_reduceFiltration P ((hy.floor_range hδ).box hδ (hz.floor_range hδ))
  have hw' := (mesh_reduceFiltration P (hy.floor_range hδ)).box hδ (mesh_reduceFiltration P (hz.floor_range hδ))
  have two : ((2 * ⌊R / δ⌋₊ : ℕ) : ℝ) * δ = ⌊R / δ⌋₊ * δ + ⌊R / δ⌋₊ * δ := by push_cast; ring
  rw [Fil.integral_abs_sub_of_mean_eq (by simp only [reduceFil_mean, Fil.mean_box]), col_eq_sum P hδ hy hz,
    integral_of_mesh hδ (r := 2 * ⌊R / δ⌋₊) (fun a => by rw [← hw.1, ← hw'.1])
      (fun a ha => ValLat.rel_of_le (by rw [hw'.within.low a (two ▸ ha)]; exact le_top))
      (fun a ha => ValLat.rel_of_le (by rw [hw.2.2 a (two ▸ ha)]; exact bot_le))]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hδ.le) zero_le_two
  push_cast
  exact Finset.sum_le_sum fun i _ => by exact_mod_cast d.rel_red_box_step hδ fy fz hy hz P i

end Degree
end AbcFoundations
