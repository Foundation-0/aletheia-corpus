import Mathlib
import AbelianVarieties.IsogenyEstimate.Defs
import AbelianVarieties.IsogenyEstimate.Velu.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.L.TorsionDeformation

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Nat

set_option linter.unusedSectionVars false

variable {Om Om' : Type} [Field Om] [Field Om'] [DecidableEq Om] [DecidableEq Om']
  (φ : Om →+* Om') (l : Om)
  (m : (Leg l).toAffine.Point →+ (Leg (φ l)).toAffine.Point)

def IsPtMap : Prop :=
  ∀ (x y : Om) (h : (Leg l).toAffine.Nonsingular x y),
    ∃ h' : (Leg (φ l)).toAffine.Nonsingular (φ x) (φ y), m (.some x y h) = .some (φ x) (φ y) h'

theorem abscissa_pointMap (hm : IsPtMap φ l m) (P : (Leg l).toAffine.Point) : xc (m P) = φ (xc P) := by
  cases P with
  | zero =>
    show xc (m 0) = φ (xc (0 : (Leg l).toAffine.Point))
    rw [map_zero]
    exact (map_zero φ).symm
  | some x y h =>
    obtain ⟨h', e⟩ := hm x y h
    rw [e]
    rfl

theorem cstar_map (hinj : Function.Injective m) (C : AddSubgroup (Leg l).toAffine.Point) :
    Cstar (φ l) (C.map m) = m '' Cstar l C := by
  simp only [Cstar, AddSubgroup.coe_map]
  rw [Set.image_sdiff hinj, Set.image_singleton, map_zero]

theorem cstar_fin (C : AddSubgroup (Leg l).toAffine.Point) [Finite C] : (Cstar l C).Finite :=
  Set.Finite.subset (@Set.toFinite _ (C : Set (Leg l).toAffine.Point) (inferInstanceAs (Finite C)))
    Set.sdiff_subset

theorem f_map (x : Om) : (f (φ l)).eval (φ x) = φ ((f l).eval x) := by
  have hf : f (φ l) = (f l).map φ := by simp [f]
  rw [hf, eval_map, eval₂_at_apply]

theorem fd_map (x : Om) :
    (derivative (f (φ l))).eval (φ x) = φ ((derivative (f l)).eval x) := by
  have hf : f (φ l) = (f l).map φ := by simp [f]
  rw [hf, derivative_map, eval_map, eval₂_at_apply]

theorem sum_map (hm : IsPtMap φ l m) (hinj : Function.Injective m)
    (C : AddSubgroup (Leg l).toAffine.Point) [Finite C] (g : Om → Om) (g' : Om' → Om')
    (hg : ∀ x, g' (φ x) = φ (g x)) :
    ∑ᶠ T ∈ Cstar (φ l) (C.map m), g' (xc T) = φ (∑ᶠ T ∈ Cstar l C, g (xc T)) := by
  rw [cstar_map φ l m hinj C, finsum_mem_image hinj.injOn]
  rw [show φ (∑ᶠ T ∈ Cstar l C, g (xc T)) = (φ : Om →+ Om') (∑ᶠ T ∈ Cstar l C, g (xc T)) from rfl,
    AddMonoidHom.map_finsum_mem _ _ (cstar_fin l C)]
  refine finsum_mem_congr rfl fun T _ => ?_
  rw [abscissa_pointMap φ l m hm, hg]
  rfl

theorem ord_map (hinj : Function.Injective m) (C : AddSubgroup (Leg l).toAffine.Point) :
    ord (φ l) (C.map m) = ord l C :=
  AddSubgroup.card_map_of_injective hinj

theorem veluData_map (hm : IsPtMap φ l m) (hinj : Function.Injective m)
    (C : AddSubgroup (Leg l).toAffine.Point) [Finite C] (i : Fin 5) :
    vel (φ l) (C.map m) i = φ (vel l C i) := by
  have hsx : sx (φ l) (C.map m) = φ (sx l C) :=
    sum_map φ l m hm hinj C id id (fun _ => rfl)
  have ht1 : t1 (φ l) (C.map m) = φ (t1 l C) := by
    unfold t1
    exact sum_map φ l m hm hinj C (fun x => (derivative (f l)).eval x)
      (fun x => (derivative (f (φ l))).eval x) (fd_map φ l)
  have ht2 : t2 (φ l) (C.map m) = φ (t2 l C) := by
    unfold t2
    exact sum_map φ l m hm hinj C (fun x => 2 * (f l).eval x + x * (derivative (f l)).eval x)
      (fun x => 2 * (f (φ l)).eval x + x * (derivative (f (φ l))).eval x) (fun x => by
        simp only [map_add, map_mul, map_ofNat, f_map φ l, fd_map φ l])
  have ho : ((ord (φ l) (C.map m) : ℕ) : Om') = φ (ord l C : Om) := by
    rw [ord_map φ l m hinj C, map_natCast]
  have ha2 : a2 (φ l) = φ (a2 l) := by simp [a2]
  fin_cases i
  · rfl
  · simp [vel, a, map_div₀, map_ofNat]
  · simp only [vel, P, p]
    rw [hsx, ho, ha2]; simp [map_div₀, map_ofNat]
  · simp only [vel, Q]
    rw [ht1, ho, ha2]; simp [map_div₀, map_ofNat]
  · simp only [vel, R]
    rw [ht1, ht2, ho, ha2]; simp [map_div₀, map_ofNat]

theorem dn_map (hm : IsPtMap φ l m) (hinj : Function.Injective m)
    (C : AddSubgroup (Leg l).toAffine.Point) [Finite C] :
    KernelXPolynomial (φ l) (C.map m) = (KernelXPolynomial l C).map φ := by
  unfold KernelXPolynomial
  rw [cstar_map φ l m hinj C, finprod_mem_image hinj.injOn]
  have e := MonoidHom.map_finprod_mem (fun T => (X - Polynomial.C (xc T)))
    (Polynomial.mapRingHom φ).toMonoidHom (cstar_fin l C)
  simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, Polynomial.coe_mapRingHom] at e
  rw [e]
  refine finprod_mem_congr rfl fun T _ => ?_
  rw [abscissa_pointMap φ l m hm]
  simp

end Nat

theorem sub_cyclic_eq {G : Type} [AddCommGroup G] (g : G) [Finite (AddSubgroup.zmultiples g)]
    (H1 H2 : AddSubgroup G) (h1 : H1 ≤ AddSubgroup.zmultiples g) (h2 : H2 ≤ AddSubgroup.zmultiples g)
    (hc : Nat.card H1 = Nat.card H2) : H1 = H2 := by
  classical
  set Z := AddSubgroup.zmultiples g
  set α := Nat.card H1
  have : Finite H1 := Finite.Set.subset (Z : Set G) h1
  have hα : 0 < α := Nat.card_pos
  let Kα : AddSubgroup G := Z ⊓ (nsmulAddMonoidHom (α := G) α).ker
  have : Finite Kα := Finite.Set.subset (Z : Set G) inf_le_left
  have hK : Nat.card Kα ≤ α := by
    have : Fintype Z := Fintype.ofFinite Z
    have hcyc : IsAddCyclic Z := ⟨⟨⟨g, AddSubgroup.mem_zmultiples g⟩, fun ⟨x, hx⟩ => by
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hx
      exact ⟨k, Subtype.ext (by simp)⟩⟩⟩
    have := IsAddCyclic.card_nsmul_eq_zero_le (α := Z) hα
    refine le_trans ?_ this
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_le_card_of_injective (fun x => ⟨⟨x.1, (AddSubgroup.mem_inf.1 x.2).1⟩, ?_⟩) ?_
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Subtype.ext (by simpa using (AddSubgroup.mem_inf.1 x.2).2)
    · intro a b hab
      exact Subtype.ext (by simpa using congrArg (fun y => (y.1 : G)) hab)
  have key : ∀ H : AddSubgroup G, H ≤ Z → Nat.card H = α → H = Kα := by
    intro H hH hcard
    refine AddSubgroup.eq_of_le_of_card_ge ?_ (hcard ▸ hK)
    intro x hx
    refine AddSubgroup.mem_inf.2 ⟨hH hx, ?_⟩
    show α • x = 0
    have := card_nsmul_eq_zero' (G := H) (x := ⟨x, hx⟩)
    rw [hcard] at this
    simpa using congrArg Subtype.val this
  rw [key H1 h1 rfl, key H2 h2 hc.symm]

end

end IsogenyEstimate.L.TorsionDeformation
