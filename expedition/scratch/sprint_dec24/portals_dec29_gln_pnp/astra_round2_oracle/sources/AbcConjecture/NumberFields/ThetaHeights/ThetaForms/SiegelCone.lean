module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaSeries.Holomorphic
public import AbcConjecture.NumberFields.Preliminaries.Analysis.HolomorphicRing

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff
open AbcNumberFields.Preliminaries₃ TopologicalSpace

abbrev BaseIndex (g : ℕ) := Option (SiegelIndex g)

def baseMatrix (x : BaseIndex g → ℂ) : Matrix (Fin g) (Fin g) ℂ := siegelMatrix fun p => x (some p)

def baseOpen (g : ℕ) : Opens (BaseIndex g → ℂ) :=
  ⟨{x | Siegel (baseMatrix x)},
    isOpen_setOf_siegel.preimage (f := fun (x : BaseIndex g → ℂ) p => x (some p)) (by fun_prop)⟩

abbrev BaseRing (g : ℕ) := smoothRing (baseOpen g)

instance : IsDomain (BaseRing g) := by
  refine smoothRing.isDomain (fun x hx y hy a b ha hb hab => convex_setOf_siegel hx hy ha hb hab) ?_
  obtain ⟨t, ht⟩ := nonempty_setOf_siegel (g := g)
  exact ⟨fun o => o.elim 0 t, ht⟩

theorem exists_baseOpen {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) (κ : ℂ) :
    ∃ x : baseOpen g, baseMatrix x.1 = τ ∧ x.1 none = κ := by
  obtain ⟨t, ht⟩ := exists_siegelMatrix_eq hτ.1
  have hx : Siegel (baseMatrix fun o => o.elim κ t) := by
    change Siegel (siegelMatrix t)
    rw [ht]
    exact hτ
  exact ⟨⟨fun o => o.elim κ t, hx⟩, ht, rfl⟩

theorem contDiffOn_levelMoment_base (s : Multiset (Fin g)) (M : ℕ) (c : Characteristic g M) :
    ContDiffOn ℂ ∞ (fun x : BaseIndex g → ℂ => levelMoment s M (baseMatrix x) 0 c) (baseOpen g) := by
  have hf : ContDiff ℂ ∞ (fun x : BaseIndex g → ℂ =>
      ((fun p => x (some p)), fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)) := by
    fun_prop
  have hm : Set.MapsTo (fun x : BaseIndex g → ℂ =>
      ((fun p => x (some p)), fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)) (baseOpen g)
      {x | Siegel (siegelMatrix x.1)} := fun x hx => hx
  have h := (contDiffOn_thetaMoment s fun j => ((c.1 j : ℕ) : ℝ) / M).comp hf.contDiffOn hm
  refine h.congr fun x _ => ?_
  simp only [Function.comp_apply, levelMoment, baseMatrix]

def baseScale (g : ℕ) : BaseRing g := smoothRing.ofFunction (fun x => x none) (by fun_prop)

def nullMoment (s : Multiset (Fin g)) (M : ℕ) (c : Characteristic g M) : BaseRing g :=
  smoothRing.ofFunction _ (contDiffOn_levelMoment_base s M c)

def thetaNull (M : ℕ) (c : Characteristic g M) : BaseRing g := baseScale g * nullMoment 0 M c

def gradientDeterminant (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (E : Fin g → Characteristic g M) : ℂ :=
  (Matrix.of fun i j => levelMoment {j} M τ 0 (E i)).det

def gradientForm (M : ℕ) (E : Fin g → Characteristic g M) : BaseRing g :=
  baseScale g ^ (g + 2) * (Matrix.of fun i j => nullMoment {j} M (E i)).det

def modularJacobian (F : BaseIndex g → BaseRing g) : BaseRing g :=
  ((2 * Real.pi * I) ^ Fintype.card (SiegelIndex g))⁻¹ • (baseScale g ^ (2 * g + 3) * smoothRing.jacobian F)

def frameForm (M : ℕ) (f : Frame g M) : BaseRing g := modularJacobian fun s => thetaNull M (f s)

def IsFormOfDegree (d : ℕ) (F : BaseRing g) : Prop :=
  ∃ f : Matrix (Fin g) (Fin g) ℂ → ℂ, ∀ x : baseOpen g, F.1 x = x.1 none ^ d * f (baseMatrix x.1)

private theorem det_val {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n (BaseRing g)) (x : baseOpen g) :
    A.det.1 x = (A.map fun F => F.1 x).det :=
  RingHom.map_det (smoothRing.value x).toRingHom A

private theorem card_siegelIndex (g : ℕ) : Fintype.card (SiegelIndex g) = g * (g + 1) / 2 := by
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin, Nat.choose_two_right,
    Nat.add_sub_cancel, mul_comm]

private theorem baseMatrix_add_smul_single (x : BaseIndex g → ℂ) (t : ℂ) (p : SiegelIndex g) :
    baseMatrix (x + t • Pi.single (some p) 1) = baseMatrix x + t • siegelDirection p := by
  simp only [baseMatrix, siegelMatrix, Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [hq]
  · simp

theorem thetaNull_apply (M : ℕ) (c : Characteristic g M) (x : baseOpen g) :
    (thetaNull M c).1 x = x.1 none * thetaConstant M (baseMatrix x.1) c := by
  rw [thetaConstant, thetaFunction_eq_levelMoment]
  rfl

theorem gradientForm_apply (M : ℕ) (E : Fin g → Characteristic g M) (x : baseOpen g) :
    (gradientForm M E).1 x = x.1 none ^ (g + 2) * gradientDeterminant M (baseMatrix x.1) E := by
  have hv : ∀ F : BaseRing g, F.1 x = smoothRing.value x F := fun _ => rfl
  rw [hv, gradientForm, map_mul, map_pow, AlgHom.map_det]
  rfl

theorem derivation_none_nullMoment (s : Multiset (Fin g)) (M : ℕ) (c : Characteristic g M) :
    smoothRing.derivation (baseOpen g) (Pi.single none 1) (nullMoment s M c) = 0 := by
  refine Subtype.ext (funext fun x => ?_)
  refine smoothRing.derivation_apply_of_hasDerivAt _ _
    (F := fun y => levelMoment s M (baseMatrix y) 0 c) (fun _ => rfl) x ?_
  have h : (fun t : ℂ => levelMoment s M (baseMatrix (x.1 + t • Pi.single none 1)) 0 c) =
      fun _ => levelMoment s M (baseMatrix x.1) 0 c := by
    funext t
    simp [baseMatrix]
  exact h ▸ hasDerivAt_const _ _

theorem derivation_some_nullMoment (s : Multiset (Fin g)) (M : ℕ) (c : Characteristic g M) (p : SiegelIndex g) :
    smoothRing.derivation (baseOpen g) (Pi.single (some p) 1) (nullMoment s M c) =
      (2 * Real.pi * I : ℂ) • nullMoment (p.1.1 ::ₘ p.1.2 ::ₘ s) M c := by
  refine Subtype.ext (funext fun x => ?_)
  refine smoothRing.derivation_apply_of_hasDerivAt _ _
    (F := fun y => levelMoment s M (baseMatrix y) 0 c) (fun _ => rfl) x ?_
  have hx : Siegel (baseMatrix x.1) := x.2
  have h := hasDerivAt_thetaMoment_siegelDirection s hx (fun j => ((c.1 j : ℕ) : ℝ) / M)
    (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M) p
  simp only [baseMatrix_add_smul_single]
  exact h

theorem derivation_baseScale (t : BaseIndex g) :
    smoothRing.derivation (baseOpen g) (Pi.single t 1) (baseScale g) = if t = none then 1 else 0 := by
  refine Subtype.ext (funext fun x => ?_)
  refine smoothRing.derivation_apply_of_hasDerivAt _ _ (F := fun y => y none) (fun _ => rfl) x ?_
  have h := ((hasDerivAt_id (0 : ℂ)).mul_const ((Pi.single t 1 : BaseIndex g → ℂ) none)).const_add (x.1 none)
  rw [one_mul] at h
  show HasDerivAt (fun s : ℂ => x.1 none + id s * (Pi.single t 1 : BaseIndex g → ℂ) none) _ 0
  convert h using 1
  split_ifs with ht
  · subst ht
    rw [Pi.single_eq_same]
    rfl
  · rw [Pi.single_apply, ite_eq_right (Ne.symm ht)]
    rfl

private theorem derivation_thetaNull_apply (M : ℕ) (c : Characteristic g M) (t : BaseIndex g) (x : baseOpen g) :
    (smoothRing.derivation (baseOpen g) (Pi.single t 1) (thetaNull M c)).1 x =
      (t.elim 1 fun _ => x.1 none * (2 * Real.pi * I)) *
        t.elim (thetaConstant M (baseMatrix x.1) c) fun p => thetaConstantDeriv M (baseMatrix x.1) c p := by
  have hx : Siegel (baseMatrix x.1) := x.2
  rw [thetaNull, Derivation.leibniz, derivation_baseScale]
  cases t with
  | none =>
    rw [derivation_none_nullMoment, ite_eq_left rfl, smul_zero, zero_add, smul_eq_mul, mul_one]
    show _ = 1 * thetaConstant M (baseMatrix x.1) c
    rw [one_mul, thetaConstant, thetaFunction_eq_levelMoment]
    rfl
  | some p =>
    rw [derivation_some_nullMoment, ite_eq_right (Option.some_ne_none p), smul_zero, add_zero]
    show _ = x.1 none * (2 * Real.pi * I) * thetaConstantDeriv M (baseMatrix x.1) c p
    rw [thetaConstantDeriv_eq_levelMoment M hx c p]
    show x.1 none * ((2 * Real.pi * I) * levelMoment (p.1.1 ::ₘ p.1.2 ::ₘ 0) M (baseMatrix x.1) 0 c) = _
    exact (mul_assoc _ _ _).symm

theorem frameForm_apply (M : ℕ) (f : Frame g M) (x : baseOpen g) :
    (frameForm M f).1 x = x.1 none ^ frameDegree g * frameJacobian M (baseMatrix x.1) f := by
  have hJ : (smoothRing.jacobian fun s => thetaNull M (f s)).1 x =
      (x.1 none * (2 * Real.pi * I)) ^ Fintype.card (SiegelIndex g) * frameJacobian M (baseMatrix x.1) f := by
    rw [smoothRing.jacobian, det_val]
    have hA : (Matrix.of fun s t : BaseIndex g =>
        smoothRing.derivation (baseOpen g) (Pi.single t 1) (thetaNull M (f s))).map (fun F => F.1 x) =
        Matrix.of fun s t => (fun t : BaseIndex g => t.elim 1 fun _ => x.1 none * (2 * Real.pi * I)) t *
          (Matrix.of fun s t : BaseIndex g => t.elim (thetaConstant M (baseMatrix x.1) (f s))
            fun p => thetaConstantDeriv M (baseMatrix x.1) (f s) p) s t := by
      ext s t
      rw [Matrix.map_apply, Matrix.of_apply, derivation_thetaNull_apply]
      rfl
    rw [hA, Matrix.det_mul_row, Fintype.prod_option]
    simp only [Option.elim_none, Option.elim_some, one_mul, Finset.prod_const, Finset.card_univ]
    rfl
  have hv : ∀ F : BaseRing g, F.1 x = smoothRing.value x F := fun _ => rfl
  have hκ : smoothRing.value x (baseScale g) = x.1 none := rfl
  have hn : frameDegree g = Fintype.card (SiegelIndex g) + (2 * g + 3) := by
    rw [card_siegelIndex, frameDegree]
    ring
  have h2 : (2 * (Real.pi : ℂ) * I) ^ Fintype.card (SiegelIndex g) ≠ 0 :=
    pow_ne_zero _ Complex.two_pi_I_ne_zero
  rw [hv, frameForm, modularJacobian, map_smul, map_mul, map_pow, hκ, ← hv, hJ, hn, smul_eq_mul, mul_pow,
    pow_add]
  field_simp
  ring

end AbcNumberFields.ThetaHeights
