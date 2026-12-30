module

public import AbcConjecture.Foundations.Preliminaries.Filtrations.LayerCake
public import AbcConjecture.Foundations.HadamardValuedLattices.ConeOpposite
public import AbcConjecture.Foundations.HadamardValuedLattices.LatticeUltraproduct
import AbcConjecture.Foundations.HadamardValuedLattices.GradingLaws.Restriction

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

namespace Fil
variable {L : Type*} [RkLat L]
open HCone
theorem inner_ind_supermodular (x : Fil L) (S T : L) :
    ip (ind S) x + ip (ind T) x ≤ ip (ind (S ⊔ T)) x + ip (ind (S ⊓ T)) x := GradingLaws.inner_indicator_supermodular x S T
theorem inner_eq_choquet₂ (z x : Fil L) : ip z x = choquet (fun S => ip (ind S) x) z := GradingLaws.inner_eq_choquet z x
theorem inner_ind_top₂ (x : Fil L) : ip (ind ⊤) x = x.mean := by rw [ind_top, inner_const_left, one_mul]
theorem abs_inner_ind_sub_le (S T : L) (x : Fil L) :
    |ip (ind S) x - ip (ind T) x| ≤ nrm x * √(ValLat.d1 S T) := GradingLaws.abs_inner_indicator_sub_le S T x
theorem inner_ind_mono (S : L) {x y : Fil L} (h : x ≤ y) : ip (ind S) x ≤ ip (ind S) y := GradingLaws.inner_indicator_mono S h
theorem mean_mono {x y : Fil L} (h : x ≤ y) : x.mean ≤ y.mean := by simpa [inner_ind_top₂] using inner_ind_mono ⊤ h
theorem eq_of_le_of_mean {x y : Fil L} (h : x ≤ y) (hm : y.mean ≤ x.mean) : x = y := GradingLaws.eq_of_le_of_mean h hm
theorem inner_ind_sub_le (x : Fil L) (a : ℝ) (S : L) :
    ip (ind S) x - a * val S ≤ ip (ind (x.step a)) x - a * val (x.step a) ∧
    (ip (ind (x.step a)) x - a * val (x.step a) ≤ ip (ind S) x - a * val S → S ≤ x.step a) := GradingLaws.inner_indicator_sub_le_step x a S

theorem Opp.symm {x x' : Fil L} (h : Opp x x') : Opp x' x := (box_comm _ _).trans h
theorem Opp.smul {x x' : Fil L} (h : Opp x x') (a : ℝ≥0) : Opp (a • x) (a • x') := opp_smul h a
theorem Opp.law {x x' : Fil L} (h : Opp x x') : x'.law = x.law.map Neg.neg := GradingLaws.opp_law h
theorem Opp.mean {x x' : Fil L} (h : Opp x x') : x'.mean = -x.mean := GradingLaws.opp_mean h
theorem Opp.isCompl {x x' : Fil L} (h : Opp x x') {a : ℝ} (ha : x.law {a} = 0) :
    IsCompl (x.step a) (x'.step (-a)) := GradingLaws.opp_isCompl h ha
theorem Opp.isCompl' {x x' : Fil L} (h : Opp x x') (a : ℝ) :
    IsCompl (x.step a) (⨆ b ∈ Set.Ioi (-a), x'.step b) := GradingLaws.opp_isCompl' h a
theorem opp_of_isCompl {x x' : Fil L} {D : Set ℝ} (hD : Dense D)
    (h : ∀ a ∈ D, IsCompl (x.step a) (x'.step (-a))) : Opp x x' := GradingLaws.opp_of_isCompl hD h
theorem Opp.comp {x x' : Fil L} (h : Opp x x') (φ : ℝ → ℝ) (hφ : Lev φ) (hφ' : Lev fun a => -φ (-a)) :
    Opp (comp φ hφ x) (comp _ hφ' x') := GradingLaws.opp_comp h φ hφ hφ'
theorem Opp.ip_add_ip_nonpos {x x' : Fil L} (h : Opp x x') (z : Fil L) : ip z x + ip z x' ≤ 0 := ip_add_ip_nonpos_of_box_eq_zero h z
theorem Opp.keeps_iff {x x' : Fil L} (h : Opp x x') (z : Fil L) : Keeps x x' z ↔ ip z x + ip z x' = 0 :=
  GradingLaws.keeps_iff h z
theorem Opp.keeps_iff_par {x x' : Fil L} (h : Opp x x') {z : Fil L} : Keeps x x' z ↔ Par x x' z := h.keeps_iff z
theorem Opp.keepsSub_iff {x x' : Fil L} (h : Opp x x') (S : L) : KeepsSub x x' S ↔
    ∀ a, x.law {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) := GradingLaws.keepsSub_iff h S
theorem KeepsSub.symm {x x' : Fil L} {S : L} (h : KeepsSub x x' S) : KeepsSub x' x S := (add_comm _ _).trans h
theorem Keeps.symm {x x' z : Fil L} (h : Keeps x x' z) : Keeps x' x z := fun a => (h a).symm
theorem Opp.keepsSub_lattice {x x' : Fil L} (h : Opp x x') : KeepsSub x x' ⊥ ∧ KeepsSub x x' ⊤ ∧
    SupClosed {S | KeepsSub x x' S} ∧ InfClosed {S | KeepsSub x x' S} ∧
    ValLat.cl {S | KeepsSub x x' S} ⊆ {S | KeepsSub x x' S} := GradingLaws.keepsSub_lattice h
theorem Opp.keepsSub_comp {x x' : Fil L} (h : Opp x x') (φ : ℝ → ℝ) (hφ : Lev φ) (hφ' : Lev fun a => -φ (-a))
    {S : L} (hS : KeepsSub x x' S) : KeepsSub (Fil.comp φ hφ x) (Fil.comp _ hφ' x') S := GradingLaws.keepsSub_comp h φ hφ hφ' hS
section Shift
variable {n n' x y z : Fil L} (h : Opp n n')
include h
theorem Opp.keeps_left : Keeps n n' n := h.keeps_iff_par.2 (par_self h)
theorem Opp.keeps_right : Keeps n n' n' := h.symm.keeps_left.symm
theorem Opp.keeps_const (c : ℝ) : Keeps n n' (const c) :=
  (h.keeps_iff _).2 (by rw [inner_const_left, inner_const_left, h.mean]; ring)
theorem Opp.keeps_smul (hx : Keeps n n' x) (a : ℝ≥0) : Keeps n n' (a • x) :=
  h.keeps_iff_par.2 ((h.keeps_iff_par.1 hx).smul a)
theorem Opp.keeps_box (hx : Keeps n n' x) (hy : Keeps n n' y) : Keeps n n' (x ⊞₂ y) :=
  h.keeps_iff_par.2 (Par.box h (h.keeps_iff_par.1 hx) (h.keeps_iff_par.1 hy))
theorem Opp.cconv_keeps : Hadamard.IsClosedConvexNonempty {z | Keeps n n' z} := by
  simpa only [h.keeps_iff_par] using cconv_par h
theorem Opp.smul_keeps (hx : Keeps n n' x) (a : ℝ≥0) : Keeps (a • n) (a • n') x :=
  (h.smul a).keeps_iff_par.2 ((h.keeps_iff_par.1 hx).smul_left a)
theorem Opp.box_cancel (hx : Keeps n n' x) : x ⊞₂ n ⊞₂ n' = x := Par.cancel h (h.keeps_iff_par.1 hx)
theorem Opp.inner_box_left_of_keeps (hx : Keeps n n' x) (hy : Keeps n n' y) : ip n (x ⊞₂ y) = ip n x + ip n y :=
  Par.inner_box_left_of_parallel h (h.keeps_iff_par.1 hx) (h.keeps_iff_par.1 hy)
theorem Opp.inner_box_of_keeps (hx : Keeps n n' x) (hz : Keeps n n' z) : ip z (x ⊞₂ n) = ip z x + ip z n :=
  Par.inner_box_of_parallel h (h.keeps_iff_par.1 hx) (h.keeps_iff_par.1 hz)
theorem Opp.dist_box (hx : Keeps n n' x) (hy : Keeps n n' y) : dist (x ⊞₂ n) (y ⊞₂ n) = dist x y :=
  Par.dist_box h (h.keeps_iff_par.1 hx) (h.keeps_iff_par.1 hy)
theorem Opp.box_assoc (hx : Keeps n n' x) (hy : Keeps n n' y) : x ⊞₂ y ⊞₂ n = x ⊞₂ (y ⊞₂ n) :=
  Par.assoc h (h.keeps_iff_par.1 hx) (h.keeps_iff_par.1 hy)
end Shift
theorem Opp.cancel {x x' z z' : Fil L} (h : Opp x x') (hz : Keeps x x' z) (hz' : Keeps x x' z')
    (e : z ⊞₂ x = z' ⊞₂ x) : z = z' := by rw [← h.box_cancel hz, e, h.box_cancel hz']

section MapVal
variable {L' : Type*} [RkLat L'] (f : L →o L') (hv : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
theorem inner_le_mapVal (x y : Fil L) :
    ip x y ≤ ip (mapVal f hv ht x) (mapVal f hv ht y) ∧ nrm (mapVal f hv ht x) = nrm x := GradingLaws.inner_le_mapVal_and_norm_eq f hv ht x y
theorem mapVal_smul (t : ℝ≥0) (x : Fil L) : mapVal f hv ht (t • x) = t • mapVal f hv ht x := mapVal_scale f hv ht t x
theorem mapVal_zero : mapVal f hv ht 0 = 0 := mapVal_const f hv ht 0
theorem mapVal_lip : LipschitzWith 1 (mapVal f hv ht) := by
  refine LipschitzWith.mk_one fun x y => (sq_le_sq₀ dist_nonneg dist_nonneg).1 ?_
  have := (inner_le_mapVal f hv ht x y).1
  rw [dist_sq_eq, dist_sq_eq, (inner_le_mapVal f hv ht x y).2, (inner_le_mapVal f hv ht y x).2]
  linarith
theorem dist_mapVal_of_inner {x y : Fil L} (h : ip (mapVal f hv ht x) (mapVal f hv ht y) = ip x y) :
    dist (mapVal f hv ht x) (mapVal f hv ht y) = dist x y := by
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [dist_sq_eq, dist_sq_eq, (inner_le_mapVal f hv ht x y).2, (inner_le_mapVal f hv ht y x).2, h]
theorem mapVal_box_of_dist {x y : Fil L} (h : dist (mapVal f hv ht x) (mapVal f hv ht y) = dist x y) :
    mapVal f hv ht (x ⊞₂ y) = mapVal f hv ht x ⊞₂ mapVal f hv ht y :=
  map_box (mapVal_lip f hv ht) (mapVal_smul f hv ht) h
theorem mapVal_box (x y : Fil L) (h : ip (mapVal f hv ht x) (mapVal f hv ht y) = ip x y) :
    mapVal f hv ht (x ⊞₂ y) = mapVal f hv ht x ⊞₂ mapVal f hv ht y :=
  mapVal_box_of_dist f hv ht (dist_mapVal_of_inner f hv ht h)
theorem law2_mapVal_of_inner {x y : Fil L} (h : ip (mapVal f hv ht x) (mapVal f hv ht y) ≤ ip x y) :
    law2 (mapVal f hv ht x) (mapVal f hv ht y) = law2 x y := GradingLaws.jointLaw_mapVal_of_inner_le f hv ht h
theorem Opp.mapVal {x x' : Fil L} (h : Opp x x') (e : dist (mapVal f hv ht x) (mapVal f hv ht x') = dist x x') :
    Opp (mapVal f hv ht x) (mapVal f hv ht x') := by
  rw [Opp, ← mapVal_box_of_dist f hv ht e, h, mapVal_zero]
variable (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
include hi
theorem isometry_mapVal : Isometry (mapVal f hv ht) := .of_dist_eq (dist_mapVal f hv ht hi)
theorem law2_mapVal (x y : Fil L) : law2 (mapVal f hv ht x) (mapVal f hv ht y) = law2 x y :=
  jointLaw_unique _ _ fun a b => by rw [jointLaw_Ici_prod_Ici, mapVal_step, mapVal_step, ← hi, hv]
theorem product_mapVal (x y : Fil L) : ip (mapVal f hv ht x) (mapVal f hv ht y) = ip x y :=
  map_coneInner (isometry_mapVal f hv ht hi) (mapVal_zero f hv ht) x y
theorem mapVal_box_of_inf (x y : Fil L) : mapVal f hv ht (x ⊞₂ y) = mapVal f hv ht x ⊞₂ mapVal f hv ht y :=
  mapVal_box_of_dist f hv ht (dist_mapVal f hv ht hi x y)
theorem range_mapVal : Set.range (mapVal f hv ht) = {y | ∀ a, y.step a ∈ Set.range f} := GradingLaws.range_mapVal f hv ht hi
end MapVal
theorem dist_mapLip_le {L' : Type*} [RkLat L'] (f : L →o L') (C : ℝ) (hv ht hb) (x y : Fil L) :
    dist (mapLip f C hv ht hb x) (mapLip f C hv ht hb y) ≤ √C * dist x y := GradingLaws.dist_mapLip_le f C hv ht hb x y

instance (S : L) : Fact (⊥ ≤ S) := ⟨bot_le⟩
instance (S : L) : Fact (S ≤ ⊤) := ⟨le_top⟩
theorem res_lip (b a : L) [Fact (b ≤ a)] : LipschitzWith 1 (res b a) :=
  .mk_one fun x y => (dist_mapLip_le (resMap b a) 1 _ _ _ x y).trans_eq (by simp)
theorem mean_res (b a : L) [Fact (b ≤ a)] (x : Fil L) : (res b a x).mean = ip (ind a) x - ip (ind b) x := GradingLaws.mean_res x
theorem convex_order {x y : Fil L} (h : ∀ a, 0 ≤ ip (ind (x.step a)) y) (c : ℝ) :
    ∫ a, max (a - c) 0 ∂x.law ≤ ∫ a, max (a - c) 0 ∂(x ⊞₂ y).law := GradingLaws.convex_order h c
end Fil

end AbcFoundations
