/- Reading edition
Splits the lattice ℤ^{2(g+r)} into pure, low and weight coordinates, records how the
symplectic pairing decomposes, and derives majorant properties of theta-type functions
satisfying addition and translation laws.
-/

import P.MixedShimura.T.ThetaGaloisLevelStructureStatements
import P.MixedShimura.Q.QuasiQuadraticHeightsAndValuations
import P.Siegel.T.ThetaCongruenceShiftRule

set_option autoImplicit false

noncomputable section
namespace MixedShimura2.ValuationGaloisDescent
open Matrix Siegel2 Siegel2.ValuationGaloisDescent MixedShimura2.Special2
open Siegel2.uniformHeightOrSubspace (AuxVar2 toFamily2 signMatrix basisThreePointLimit Scheme2)
variable {g r : ℕ}

def pp : AuxVar2 (g + r) →ₗ[ℤ] AuxVar2 g := LinearMap.funLeft ℤ ℤ fun i => e3 g r (.inl i)
def shearedGrading : AuxVar2 (g + r) →ₗ[ℤ] (Fin r → ℤ) := LinearMap.funLeft ℤ ℤ fun j => e3 g r (.inr (.inl j))
def wt : AuxVar2 (g + r) →ₗ[ℤ] (Fin r → ℤ) := LinearMap.funLeft ℤ ℤ fun j => e3 g r (.inr (.inr j))
def weightLift (g : ℕ) (w : Fin r → ℤ) : AuxVar2 (g + r) := Sum.elim 0 (Sum.elim 0 w) ∘ (e3 g r).symm
lemma ext_of_pp_grading_wt {x y : AuxVar2 (g + r)} (h1 : pp x = pp y) (h2 : shearedGrading x = shearedGrading y) (h3 : wt x = wt y) : x = y := by
  ext i
  obtain ⟨i | j | j, rfl⟩ := (e3 g r).surjective i
  exacts [congrFun h1 i, congrFun h2 j, congrFun h3 j]
@[simp] lemma pp_embed (a : AuxVar2 g) : pp (toGeometricPoint3 a : AuxVar2 (g + r)) = a := by ext i; simp [pp, toGeometricPoint3]
@[simp] lemma lowPart_embed (a : AuxVar2 g) : shearedGrading (toGeometricPoint3 a : AuxVar2 (g + r)) = 0 := by ext i; simp [shearedGrading, toGeometricPoint3]
@[simp] lemma wt_embed (a : AuxVar2 g) : wt (toGeometricPoint3 a : AuxVar2 (g + r)) = 0 := by ext i; simp [wt, toGeometricPoint3]
@[simp] lemma pp_weightVector (w : Fin r → ℤ) : pp (weightLift g w) = 0 := by ext i; simp [pp, weightLift]
@[simp] lemma lowPart_weightVector (w : Fin r → ℤ) : shearedGrading (weightLift g w) = 0 := by ext i; simp [shearedGrading, weightLift]
@[simp] lemma wt_weightVector (w : Fin r → ℤ) : wt (weightLift g w) = w := by ext i; simp [wt, weightLift]
lemma low_eq_single (j : Fin r) : low ℤ g j = Pi.single (e3 g r (.inr (.inl j))) 1 := rfl
@[simp] lemma pp_low (j : Fin r) : pp (low ℤ g j) = 0 := by ext i; simp [pp, low_eq_single]
@[simp] lemma wt_low (j : Fin r) : wt (low ℤ g j) = 0 := by ext i; simp [wt, low_eq_single]
@[simp] lemma lowPart_low (j : Fin r) : shearedGrading (low ℤ g j) = Pi.single j 1 := by ext i; simp [shearedGrading, low_eq_single, Pi.single_apply]
lemma to_geometric_point_add (a b : AuxVar2 g) : (toGeometricPoint3 (a + b) : AuxVar2 (g + r)) = toGeometricPoint3 a + toGeometricPoint3 b := ext_of_pp_grading_wt (by simp) (by simp) (by simp)
lemma embed_sub (a b : AuxVar2 g) : (toGeometricPoint3 (a - b) : AuxVar2 (g + r)) = toGeometricPoint3 a - toGeometricPoint3 b := ext_of_pp_grading_wt (by simp) (by simp) (by simp)
lemma embed_neg2 (a : AuxVar2 g) : (toGeometricPoint3 (-a) : AuxVar2 (g + r)) = -toGeometricPoint3 a := ext_of_pp_grading_wt (by simp) (by simp) (by simp)
lemma to_geometric_point_zero : (toGeometricPoint3 0 : AuxVar2 (g + r)) = 0 := ext_of_pp_grading_wt (by simp) (by simp) (by simp)
lemma embed_zsmul (k : ℤ) (a : AuxVar2 g) : (toGeometricPoint3 (k • a) : AuxVar2 (g + r)) = k • toGeometricPoint3 a :=
  ext_of_pp_grading_wt (by rw [map_smul, pp_embed, pp_embed]) (by rw [map_smul, lowPart_embed, lowPart_embed, smul_zero])
    (by rw [map_smul, wt_embed, wt_embed, smul_zero])
lemma pairing_eq_pure_add_cross (x y : AuxVar2 (g + r)) : toFamily2 x y = toFamily2 (pp x) (pp y) + (wt x ⬝ᵥ shearedGrading y - shearedGrading x ⬝ᵥ wt y) := by
  rw [pairing_eq_sum, pairing_eq_sum, Fin.sum_univ_add, dotProduct, dotProduct, ← Finset.sum_sub_distrib]; rfl
lemma pairing_embed_left (a : AuxVar2 g) (y : AuxVar2 (g + r)) : toFamily2 (toGeometricPoint3 a) y = toFamily2 a (pp y) := by simp [pairing_eq_pure_add_cross]
lemma pairing_embed_right (a : AuxVar2 g) (y : AuxVar2 (g + r)) : toFamily2 y (toGeometricPoint3 a) = toFamily2 (pp y) a := by simp [pairing_eq_pure_add_cross]

structure ThetaShiftRelations {F : Type} [CommRing F] (h : ℤ) (ζ : ℤ → F) (u : AuxVar2 (g + r) → F) : Prop where
  pure : Scheme2 h ζ fun a => u (toGeometricPoint3 a)
  even : ∀ a, u (-a) = u a
  remaining_condition : ∀ a n, u (a + (2 * h) • toGeometricPoint3 n) = ζ (4 * h ^ 2 * signMatrix n + 2 * h * toFamily2 (toGeometricPoint3 n) a) * u a
  low : ∀ a d, pp d = 0 → wt d = 0 → u (a + d) = ζ (toFamily2 d a) * u a
  exists_complex_compatible_form : ∃ s : (SymplecticIndex g → Fin 2) → ℤ, ∀ a b c d y, a + b + c + d + (2 : ℤ) • y = 0 →
    2 ^ g * (u a * u b * u c * u d) = ∑ e : SymplecticIndex g → Fin 2, ζ (4 * h ^ 2 * s e + 2 * h * toFamily2 y (toGeometricPoint3 (basisThreePointLimit e))) *
      (u (a + y + h • toGeometricPoint3 (basisThreePointLimit e)) * u (b + y + h • toGeometricPoint3 (basisThreePointLimit e)) * u (c + y + h • toGeometricPoint3 (basisThreePointLimit e)) * u (d + y + h • toGeometricPoint3 (basisThreePointLimit e)))
def NonvanishingOnShiftCosets {F : Type} [CommRing F] (h : ℤ) (u : AuxVar2 (g + r) → F) : Prop := ∀ a, ∃ e, u (a + h • toGeometricPoint3 e) ≠ 0

section ring
variable {F : Type} [CommRing F] {h : ℤ} {ζ : ℤ → F} {u : AuxVar2 (g + r) → F}
lemma theta_relations_of_strong_relations (S : ThetaValueAxioms h ζ u) : ThetaShiftRelations h ζ u := by
  refine ⟨S.pure, S.even, S.remaining_condition, fun a d h1 h2 => ?_, 0, by simpa using S.exists_complex_compatible_form⟩
  have z : ∀ x y : AuxVar2 (g + r), pp x = 0 → wt x = 0 → wt y = 0 → toFamily2 x y = 0 := fun x y a b c => by simp [pairing_eq_pure_add_cross, a, b, c]
  let H : AddSubgroup (AuxVar2 (g + r)) :=
    { carrier := {d | pp d = 0 ∧ wt d = 0 ∧ ∀ a, u (a + d) = ζ (toFamily2 d a) * u a}
      zero_mem' := ⟨by simp, by simp, fun a => by simp [S.pure.z0]⟩
      add_mem' := by
        rintro x y ⟨x1, hxRight, hxRest⟩ ⟨hOneLeY, y2, hCubeAux⟩
        refine ⟨by simp [x1, hOneLeY], by simp [hxRight, y2], fun a => ?_⟩
        rw [← add_assoc, hCubeAux, hxRest, pairing_add_right2, z y x hOneLeY y2 hxRight, add_zero, pairing_add_left4, S.pure.map_add_mul2]; ring
      neg_mem' := by
        rintro x ⟨x1, hxRight, hxRest⟩
        refine ⟨by simp [x1], by simp [hxRight], fun a => ?_⟩
        rw [← S.even, neg_add, neg_neg, hxRest, S.even, pairing_neg_right2, pairing_neg_left] }
  have e : d = ∑ j, shearedGrading d j • low ℤ g j := ext_of_pp_grading_wt
    (by simp only [map_sum, map_smul, pp_low, smul_zero, Finset.sum_const_zero, h1])
    (by simp only [map_sum, map_smul, lowPart_low]; exact pi_eq_sum_univ' _)
    (by simp only [map_sum, map_smul, wt_low, smul_zero, Finset.sum_const_zero, h2])
  have : d ∈ H := e ▸ sum_mem fun j _ => zsmul_mem (⟨pp_low j, wt_low j, fun a => S.low a j⟩ : low ℤ g j ∈ H) _
  exact this.2.2 a
lemma ThetaShiftRelations.change_support_weight_bound (S : ThetaShiftRelations h ζ u) (a : AuxVar2 (g + r)) {d : AuxVar2 (g + r)} (n : AuxVar2 g) (h1 : pp d = (4 * h) • n) (h2 : wt d = 0) :
    u (a + d) = ζ (toFamily2 d a) * u a := by
  have e : a + d = a + (d - (4 * h) • toGeometricPoint3 n) + (2 * h) • toGeometricPoint3 ((2 : ℤ) • n) := by (try simp only [to_geometric_point_add, embed_sub, embed_neg2, embed_zsmul, to_geometric_point_zero]); module
  have p : pp (d - (4 * h) • toGeometricPoint3 n) = 0 := by rw [map_sub, map_smul, pp_embed, h1, sub_self]
  rw [e, S.remaining_condition, S.low _ _ p (by rw [map_sub, map_smul, wt_embed, h2, smul_zero, sub_zero]), ← mul_assoc, ← S.pure.map_add_mul2,
    signMatrix_smul, pairing_add_right2, pairing_embed_left _ (_ - _), p]
  congr 1
  refine char_eq_of_congr S.pure (2 * signMatrix n) ?_
  simp only [embed_zsmul, pairing_sub_left, pairing_smul_left4, pairing_zero_right3]; ring
lemma ThetaShiftRelations.map {F' : Type} [CommRing F'] (S : ThetaShiftRelations h ζ u) (f : F →+* F') : ThetaShiftRelations h (fun n => f (ζ n)) fun a => f (u a) :=
  ⟨scheme_map_ringHom S.pure f, fun a => by simp only [S.even], fun a n => by simp only [S.remaining_condition, map_mul],
    fun a d h1 h2 => by simp only [S.low a d h1 h2, map_mul], S.exists_complex_compatible_form.imp fun s R a b c d y e => by
      simpa only [map_mul, map_pow, map_sum, map_ofNat] using congrArg f (R a b c d y e)⟩
lemma ThetaShiftRelations.comap2 {F' : Type} [CommRing F'] (f : F →+* F') (hf : Function.Injective f)
    (S : ThetaShiftRelations h (fun n => f (ζ n)) fun a => f (u a)) : ThetaShiftRelations h ζ u :=
  ⟨scheme_of_injective_map f hf S.pure, fun a => hf (S.even a), fun a n => hf (by simpa only [map_mul] using S.remaining_condition a n),
    fun a d h1 h2 => hf (by simpa only [map_mul] using S.low a d h1 h2), S.exists_complex_compatible_form.imp fun s R a b c d y e =>
      hf (by simpa only [map_mul, map_pow, map_sum, map_ofNat] using R a b c d y e)⟩
lemma ThetaShiftRelations.smul (S : ThetaShiftRelations h ζ u) (κ : F) : ThetaShiftRelations h ζ fun a => κ * u a :=
  ⟨scheme_const_mul S.pure κ, fun a => by simp only [S.even], fun a n => by simp only [S.remaining_condition]; ring,
    fun a d h1 h2 => by simp only [S.low a d h1 h2]; ring, S.exists_complex_compatible_form.imp fun s R a b c d y e => by
      have := congrArg (fun t => κ ^ 4 * t) (R a b c d y e)
      simp only [Finset.mul_sum] at this
      exact Eq.trans (by ring) (this.trans (Finset.sum_congr rfl fun m _ => by ring))⟩
lemma NonvanishingOnShiftCosets.arithmetic_subgroup_restrict (H : NonvanishingOnShiftCosets h u) : Siegel2.uniformHeightOrSubspace.arithmeticSubgroup h fun a => u (toGeometricPoint3 a) := fun a => (H (toGeometricPoint3 a)).imp fun m hm => by
  simpa only [to_geometric_point_add, embed_zsmul] using hm
end ring

section trop
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
structure ShiftedValuationMaxima (h : ℤ) (φ ψ : AuxVar2 (g + r) → Γ) : Prop where
  even : ∀ a, φ (-a) = φ a
  low : ∀ a d, pp d = 0 → wt d = 0 → φ (a + d) = φ a
  exists_complex_compatible_form : ∀ a b c d y, a + b + c + d + (2 : ℤ) • y = 0 → ∃ m : AuxVar2 g, φ a * φ b * φ c * φ d ≤
    φ (a + y + h • toGeometricPoint3 m) * φ (b + y + h • toGeometricPoint3 m) * φ (c + y + h • toGeometricPoint3 m) * φ (d + y + h • toGeometricPoint3 m)
  le : ∀ a m, φ (a + h • toGeometricPoint3 m) ≤ ψ a
  ex : ∀ a, ∃ m, φ (a + h • toGeometricPoint3 m) = ψ a
  ne : ∀ a, ψ a ≠ 0
variable {h l : ℤ} {φ ψ : AuxVar2 (g + r) → Γ}
lemma ShiftedValuationMaxima.valuation_aeval_le_one (T : ShiftedValuationMaxima h φ ψ) (a b : AuxVar2 (g + r)) (m : AuxVar2 g) (e : b = a + h • toGeometricPoint3 m) : φ b ≤ ψ a := e ▸ T.le a m
lemma ShiftedValuationMaxima.hHeightTailBound (T : ShiftedValuationMaxima h φ ψ) (a b : AuxVar2 (g + r)) (m : AuxVar2 g) (e : b = -(a + h • toGeometricPoint3 m)) : φ b ≤ ψ a := by
  rw [e, T.even]; exact T.le a m
lemma ShiftedValuationMaxima.remaining_condition (T : ShiftedValuationMaxima h φ ψ) (a : AuxVar2 (g + r)) (n : AuxVar2 g) : ψ (a + h • toGeometricPoint3 n) = ψ a := by
  apply le_antisymm
  · obtain ⟨m, hm⟩ := T.ex (a + h • toGeometricPoint3 n)
    rw [← hm]; exact T.valuation_aeval_le_one _ _ (n + m) (by (try simp only [to_geometric_point_add, embed_sub, embed_neg2, embed_zsmul, to_geometric_point_zero]); module)
  · obtain ⟨m, hm⟩ := T.ex a
    rw [← hm]; exact T.valuation_aeval_le_one _ _ (m - n) (by (try simp only [to_geometric_point_add, embed_sub, embed_neg2, embed_zsmul, to_geometric_point_zero]); module)
lemma ShiftedValuationMaxima.neg2 (T : ShiftedValuationMaxima h φ ψ) (a : AuxVar2 (g + r)) : ψ (-a) = ψ a := by
  have : ∀ a, ψ (-a) ≤ ψ a := fun a => by
    obtain ⟨m, hm⟩ := T.ex (-a)
    rw [← hm]; exact T.hHeightTailBound _ _ (-m) (by (try simp only [to_geometric_point_add, embed_sub, embed_neg2, embed_zsmul, to_geometric_point_zero]); module)
  exact le_antisymm (this a) (by simpa using this (-a))
lemma ShiftedValuationMaxima.congr (T : ShiftedValuationMaxima h φ ψ) {a b : AuxVar2 (g + r)} (h1 : pp a = pp b) (h2 : wt a = wt b) : ψ a = ψ b := by
  have : ∀ a b, pp a = pp b → wt a = wt b → ψ a ≤ ψ b := fun a b h1 h2 => by
    obtain ⟨m, hm⟩ := T.ex a
    rw [← hm, ← T.low _ (b - a) (by rw [map_sub, h1, sub_self]) (by rw [map_sub, h2, sub_self])]
    exact T.valuation_aeval_le_one _ _ m (by module)
  exact le_antisymm (this a b h1 h2) (this b a h1.symm h2.symm)
lemma ShiftedValuationMaxima.majorant_sq_mul_le (T : ShiftedValuationMaxima (2 * l) φ ψ) (X Y : AuxVar2 (g + r)) (s : AuxVar2 g) :
    (ψ (X + l • toGeometricPoint3 s) * ψ (Y + l • toGeometricPoint3 s)) ^ 2 ≤ ψ (X + Y) * ψ (X - Y) * ψ 0 * ψ 0 := by
  obtain ⟨n1, h1⟩ := T.ex (X + l • toGeometricPoint3 s)
  obtain ⟨neg_one_zpow_mul_self3, h2⟩ := T.ex (Y + l • toGeometricPoint3 s)
  obtain ⟨p, hp⟩ : ∃ p, p = X + l • toGeometricPoint3 s + (2 * l) • toGeometricPoint3 n1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = Y + l • toGeometricPoint3 s + (2 * l) • toGeometricPoint3 neg_one_zpow_mul_self3 := ⟨_, rfl⟩
  rw [← hp] at h1; rw [← hq] at h2
  obtain ⟨m, hm⟩ := T.exists_complex_compatible_form p p q (-q) (-p) (by module)
  rw [T.even, h1, h2] at hm
  have e1 := T.valuation_aeval_le_one 0 (p + -p + (2 * l) • toGeometricPoint3 m) m (by module)
  have e2 := T.hHeightTailBound (X - Y) (q + -p + (2 * l) • toGeometricPoint3 m) (n1 - neg_one_zpow_mul_self3 - m) (by rw [hp, hq]; (try simp only [to_geometric_point_add, embed_sub, embed_neg2, embed_zsmul, to_geometric_point_zero]); module)
  have e3 := T.hHeightTailBound (X + Y) (-q + -p + (2 * l) • toGeometricPoint3 m) (s + n1 + neg_one_zpow_mul_self3 - m) (by rw [hp, hq]; (try simp only [to_geometric_point_add, embed_sub, embed_neg2, embed_zsmul, to_geometric_point_zero]); module)
  calc _ = ψ (X + l • toGeometricPoint3 s) * ψ (X + l • toGeometricPoint3 s) * ψ (Y + l • toGeometricPoint3 s) * ψ (Y + l • toGeometricPoint3 s) := by rw [sq]; ac_rfl
    _ ≤ _ := hm
    _ ≤ ψ 0 * ψ 0 * ψ (X - Y) * ψ (X + Y) := mul_le_mul' (mul_le_mul' (mul_le_mul' e1 e1) e2)                   e3
    _ = _ := by ac_rfl
lemma ShiftedValuationMaxima.parallelogram_identity (T : ShiftedValuationMaxima (2 * l) φ ψ) (X Y : AuxVar2 (g + r)) :
    ∃ s : AuxVar2 g, ψ (X + Y) * ψ (X - Y) * ψ 0 * ψ 0 = (ψ (X + l • toGeometricPoint3 s) * ψ (Y + l • toGeometricPoint3 s)) ^ 2 := by
  obtain ⟨m1, h1⟩ := T.ex (X + Y)
  obtain ⟨exDiff, h2⟩ := T.ex (X - Y)
  obtain ⟨exZero, h3⟩ := T.ex 0
  obtain ⟨s, hs⟩ : ∃ s, s = m1 + exDiff + (2 : ℤ) • exZero := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ := T.exists_complex_compatible_form (X + Y + (2 * l) • toGeometricPoint3 m1) (X - Y + (2 * l) • toGeometricPoint3 exDiff) (0 + (2 * l) • toGeometricPoint3 exZero)
    (0 + (2 * l) • toGeometricPoint3 exZero) (-X - l • toGeometricPoint3 s) (by rw [hs]; (try simp only [to_geometric_point_add, embed_sub, embed_neg2, embed_zsmul, to_geometric_point_zero]); module)
  rw [h1, h2, h3] at hm
  refine ⟨s, le_antisymm (hm.trans ?_) (T.majorant_sq_mul_le X Y s)⟩
  have e1 := T.valuation_aeval_le_one (Y + l • toGeometricPoint3 s) (X + Y + (2 * l) • toGeometricPoint3 m1 + (-X - l • toGeometricPoint3 s) + (2 * l) • toGeometricPoint3 m) (m1 + m - s) (by (try simp only [to_geometric_point_add, embed_sub, embed_neg2, embed_zsmul, to_geometric_point_zero]); module)
  have e2 := T.hHeightTailBound (Y + l • toGeometricPoint3 s) (X - Y + (2 * l) • toGeometricPoint3 exDiff + (-X - l • toGeometricPoint3 s) + (2 * l) • toGeometricPoint3 m) (-exDiff - m) (by (try simp only [to_geometric_point_add, embed_sub, embed_neg2, embed_zsmul, to_geometric_point_zero]); module)
  have e3 := T.hHeightTailBound (X + l • toGeometricPoint3 s) (0 + (2 * l) • toGeometricPoint3 exZero + (-X - l • toGeometricPoint3 s) + (2 * l) • toGeometricPoint3 m) (-exZero - m) (by (try simp only [to_geometric_point_add, embed_sub, embed_neg2, embed_zsmul, to_geometric_point_zero]); module)
  calc _ ≤ ψ (Y + l • toGeometricPoint3 s) * ψ (Y + l • toGeometricPoint3 s) * ψ (X + l • toGeometricPoint3 s) * ψ (X + l • toGeometricPoint3 s) :=
        mul_le_mul' (mul_le_mul' (mul_le_mul' e1 e2) e3) e3
    _ = _ := by rw [sq]; ac_rfl

lemma ShiftedValuationMaxima.span_bounded_elements_eq_top (T : ShiftedValuationMaxima (2 * l) φ ψ) (hl : Odd l) (relativeMass : 0 < l) (q : AuxVar2 (g + r)) {t : Γ} (ht : t ≠ 0) (e : ℕ)
    (hc : ∀ c, (∃ n : ℤ, ψ (l • toGeometricPoint3 c) ^ e = t ^ n) ∧ ∃ n : ℤ, ψ (l • toGeometricPoint3 c + l • q) ^ e = t ^ n) :
    ∃ D : ℕ, 0 < D ∧ ∀ a (μ : ℤ), |μ| ≤ l → ∃ k : ℤ, ψ (toGeometricPoint3 a + μ • q) ^ (D * e) = t ^ k := by
  obtain ⟨k, hk⟩ := hl
  let H := (Subgroup.zpowers (Units.mk0 t ht)).comap (powMonoidHom e)
  let p : AuxVar2 (g + r) → Γˣ ⧸ H := fun a => QuotientGroup.mk (Units.mk0 _ (T.ne a))
  have p1 : ∀ a, (∃ n : ℤ, ψ a ^ e = t ^ n) → p a = 1 := fun a ⟨n, hn⟩ =>
    (QuotientGroup.eq_one_iff _).2 ⟨n, by ext; simpa using hn.symm⟩
  have p0 : p 0 = 1 := p1 0 (by simpa [to_geometric_point_zero] using (hc 0).1)
  obtain ⟨D, hD, hp⟩ := exists_odd_annihilator (fun a : AuxVar2 g × Set.Icc (-l) l => Additive.ofMul (p (toGeometricPoint3 a.1 + a.2.1 • q)))
    ((Set.finite_iUnion fun μ : Set.Icc (-l) l => range_finite_of_periodic (fun a => Additive.ofMul (p (toGeometricPoint3 a + μ.1 • q)))
      (N := 2 * l) (by omega) fun a n => by
        have : toGeometricPoint3 (a + (2 * l) • n) + μ.1 • q = toGeometricPoint3 a + μ.1 • q + (2 * l) • toGeometricPoint3 n := by (try simp only [to_geometric_point_add, embed_sub, embed_neg2, embed_zsmul, to_geometric_point_zero]); module
        simp only [p, this, T.remaining_condition]).subset (by rintro _ ⟨a, rfl⟩; exact Set.mem_iUnion.2 ⟨a.2, a.1, rfl⟩)) (by
      rintro ⟨a, μ, h1, h2⟩
      obtain ⟨ν, δ, n1, neg_one_zpow_mul_self3, hNuLe, hNegLeNuDelta, hNuDeltaLe, hRest⟩ : ∃ ν δ : ℤ, μ = 2 * ν + δ ∧ -l ≤ ν ∧ ν ≤ l ∧ -l ≤ ν + δ ∧ ν + δ ≤ l ∧
          p (l • toGeometricPoint3 a + δ • q) = 1 := by
        obtain ⟨ν, e | e⟩ := Int.even_or_odd' μ
        · exact ⟨ν, 0, by omega, by omega, by omega, by omega, by omega, p1 _ (by simpa using (hc a).1)⟩
        · exact ⟨ν - k, l, by omega, by omega, by omega, by omega, by omega, p1 _ (hc a).2⟩
      obtain ⟨s, hs⟩ := T.parallelogram_identity ((l - k) • toGeometricPoint3 a + (ν + δ) • q) ((-k) • toGeometricPoint3 a + ν • q)
      have e1 : (l - k) • toGeometricPoint3 a + (ν + δ) • q + ((-k) • toGeometricPoint3 a + ν • q) = toGeometricPoint3 a + μ • q := by rw [n1, hk]; module
      have e2 : (l - k) • toGeometricPoint3 a + (ν + δ) • q - ((-k) • toGeometricPoint3 a + ν • q) = l • toGeometricPoint3 a + δ • q := by module
      have e3 : (l - k) • toGeometricPoint3 a + (ν + δ) • q + l • toGeometricPoint3 s = toGeometricPoint3 ((l - k) • a + l • s) + (ν + δ) • q := by (try simp only [to_geometric_point_add, embed_sub, embed_neg2, embed_zsmul, to_geometric_point_zero]); module
      have hSmulRewrite : (-k) • toGeometricPoint3 a + ν • q + l • toGeometricPoint3 s = toGeometricPoint3 ((-k) • a + l • s) + ν • q := by (try simp only [to_geometric_point_add, embed_sub, embed_neg2, embed_zsmul, to_geometric_point_zero]); module
      rw [e1, e2, e3, hSmulRewrite] at hs
      refine ⟨⟨(l - k) • a + l • s, ν + δ, hNegLeNuDelta, hNuDeltaLe⟩, ⟨(-k) • a + l • s, ν, neg_one_zpow_mul_self3, hNuLe⟩, ?_⟩
      have : p (toGeometricPoint3 a + μ • q) * p (l • toGeometricPoint3 a + δ • q) * p 0 * p 0 =
          (p (toGeometricPoint3 ((l - k) • a + l • s) + (ν + δ) • q) * p (toGeometricPoint3 ((-k) • a + l • s) + ν • q)) ^ 2 := by
        simp only [p, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_pow]
        congr 1; ext
        simpa only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0] using hs
      rw [hRest, p0, mul_one, mul_one, mul_one] at this
      change Additive.ofMul (p (toGeometricPoint3 a + μ • q)) = _
      rw [this, ofMul_pow, ofMul_mul, two_smul, two_smul])
  refine ⟨D, hD.pos, fun a μ hμ => ?_⟩
  have := hp ⟨a, μ, abs_le.1 hμ⟩
  rw [← ofMul_pow, ofMul_eq_zero] at this
  obtain ⟨k, hk⟩ : Units.mk0 _ (T.ne (toGeometricPoint3 a + μ • q)) ^ D ∈ H :=
    (QuotientGroup.eq_one_iff _).1 (by rw [QuotientGroup.mk_pow]; exact this)
  refine ⟨k, ?_⟩
  have := congrArg Units.val hk
  rw [pow_mul]
  simpa only [Units.val_zpow_eq_zpow_val, powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mk0] using this.symm

lemma ShiftedValuationMaxima.shift (T : ShiftedValuationMaxima (2 * l) φ ψ) (relativeMass : l ≠ 0) (G : ∀ a, ψ (toGeometricPoint3 a) = 1) (P : AuxVar2 (g + r)) (a : AuxVar2 g) :
    ψ (P + toGeometricPoint3 a) = ψ P := by
  have z : ψ 0 = 1 := to_geometric_point_zero (g := g) (r := r) ▸ G 0
  obtain ⟨b, hb⟩ := exists_maximizer (fun a => ψ (P + toGeometricPoint3 a)) (N := 2 * l) (by omega) fun a n => by
    rw [to_geometric_point_add, embed_zsmul, ← add_assoc, T.remaining_condition]
  have k : ∀ a, ψ (P + toGeometricPoint3 a) = ψ (P + toGeometricPoint3 b) := fun a => by
    have := T.majorant_sq_mul_le (P + toGeometricPoint3 b) (toGeometricPoint3 (a - b)) 0
    rw [to_geometric_point_zero, smul_zero, add_zero, add_zero, G, z, mul_one, mul_one, mul_one, sq,
      show P + toGeometricPoint3 b + toGeometricPoint3 (a - b) = P + toGeometricPoint3 a by (try simp only [to_geometric_point_add, embed_sub, embed_neg2, embed_zsmul, to_geometric_point_zero]); module, show P + toGeometricPoint3 b - toGeometricPoint3 (a - b) = P + toGeometricPoint3 (b - (a - b)) by (try simp only [to_geometric_point_add, embed_sub, embed_neg2, embed_zsmul, to_geometric_point_zero]); module] at this
    exact le_antisymm (hb a) (le_of_mul_le_mul_right (this.trans (mul_le_mul' le_rfl (hb _))) (zero_lt_iff.2 (T.ne _)))
  rw [k a, ← k 0, to_geometric_point_zero, add_zero]
lemma ShiftedValuationMaxima.max_eq_of_weight_eq (T : ShiftedValuationMaxima (2 * l) φ ψ) (relativeMass : l ≠ 0) (G : ∀ a, ψ (toGeometricPoint3 a) = 1) {a b : AuxVar2 (g + r)} (h : wt a = wt b) :
    ψ a = ψ b := by
  rw [← T.shift relativeMass G b (pp a - pp b)]
  exact T.congr (by simp) (by simp [h])
lemma ShiftedValuationMaxima.extendModuli (T : ShiftedValuationMaxima (2 * l) φ ψ) (relativeMass : l ≠ 0) (G : ∀ a, ψ (toGeometricPoint3 a) = 1) : ApproximateParallelogramLaw (fun a => size2 (ψ a)) 0 := by
  have z : ψ 0 = 1 := to_geometric_point_zero (g := g) (r := r) ▸ G 0
  have k : ∀ P Q, size2 (ψ (P + Q)) + size2 (ψ (P - Q)) = size2 (ψ P) + size2 (ψ P) + size2 (ψ Q) + size2 (ψ Q) := fun P Q => by
    obtain ⟨s, hs⟩ := T.parallelogram_identity P Q
    rw [← embed_zsmul, T.shift relativeMass G, T.shift relativeMass G, z, mul_one, mul_one] at hs
    rw [← degree_mul2 (T.ne _) (T.ne _), hs, dim_pow_of_ne_zero (mul_ne_zero (T.ne _) (T.ne _)), degree_mul2 (T.ne _) (T.ne _)]; module
  exact ⟨le_rfl, fun a => by rw [T.neg2], fun P Q => by rw [k, zero_add], fun P Q => by rw [k, zero_add]⟩
lemma ShiftedValuationMaxima.pow (T : ShiftedValuationMaxima (2 * l) φ ψ) (relativeMass : l ≠ 0) (G : ∀ a, ψ (toGeometricPoint3 a) = 1) (P : AuxVar2 (g + r)) (n : ℕ) :
    ψ ((n : ℤ) • P) = ψ P ^ n ^ 2 := by
  have n0 := pow_ne_zero (n ^ 2) (T.ne P)
  rw [natCast_zsmul]
  apply le_antisymm
  · rw [← dim_le_dim_iff_of_ne_zero (T.ne _) n0, dim_pow_of_ne_zero (T.ne P)]; simpa using (T.extendModuli relativeMass G).mul P n
  · rw [← dim_le_dim_iff_of_ne_zero n0 (T.ne _), dim_pow_of_ne_zero (T.ne P)]; simpa using (T.extendModuli relativeMass G).neg2.mul P n
def pairSupportIndicator (o : UpperIndex r) (j : Fin r) : ℤ := o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0
lemma pairIndicator_cast_eq (o : UpperIndex r) (j : Fin r) : (pairSupportIndicator o j : ℚ) = pairIndicator o j := by
  rcases o with _ | p <;> simp [pairSupportIndicator, pairIndicator]
lemma exists_pair_eq_single (i : Fin r) : ∃ o, pairSupportIndicator o = Pi.single i 1 := ⟨some ⟨(i, i), le_rfl⟩, by ext j; simp [pairSupportIndicator, Pi.single_apply]⟩
lemma exists_pair_eq_single_add {i i' : Fin r} (h : i ≠ i') : ∃ o, pairSupportIndicator o = Pi.single i 1 + Pi.single i' 1 := by
  wlog c : i ≤ i' generalizing i i'
  · rw [add_comm]; exact this h.symm (le_of_not_ge c)
  refine ⟨some ⟨(i, i'), c⟩, ?_⟩
  ext j
  by_cases a : j = i <;> by_cases b : j = i' <;> simp_all [pairSupportIndicator, Pi.single_apply]
lemma ShiftedValuationMaxima.all (T : ShiftedValuationMaxima (2 * l) φ ψ) (relativeMass : l ≠ 0) (G : ∀ a, ψ (toGeometricPoint3 a) = 1) (G' : ∀ o, ψ (weightLift g (pairSupportIndicator o)) = 1)
    (a : AuxVar2 (g + r)) : ψ a = 1 := by
  have Q := T.extendModuli relativeMass G
  have h1 : ∀ i, size2 (ψ (weightLift g (Pi.single i 1))) = 0 := fun i => by
    obtain ⟨o, e⟩ := exists_pair_eq_single i; rw [← e, G', degree_one2]
  have h2 : ∀ i i', i ≠ i' → size2 (ψ (weightLift g (Pi.single i 1) + weightLift g (Pi.single i' 1))) = 0 := fun i i' c => by
    obtain ⟨o, e⟩ := exists_pair_eq_single_add c
    rw [T.max_eq_of_weight_eq relativeMass G (b := weightLift g (pairSupportIndicator o)) (by simp [e]), G', degree_one2]
  rw [T.max_eq_of_weight_eq relativeMass G (b := ∑ i, wt a i • weightLift g (Pi.single i 1)) (by
    simp only [map_sum, map_smul, wt_weightVector]; exact pi_eq_sum_univ' _)]
  apply le_antisymm
  · rw [← dim_le_dim_iff_of_ne_zero (T.ne _) one_ne_zero, degree_one2]
    simpa only [add_zero, smul_zero] using Q.sum2 _ le_rfl (fun i => by simp [h1]) (fun i i' c => by simp [h2 i i' c])
      _ (wt a) (Int.self_le_toNat _)
  · rw [← dim_le_dim_iff_of_ne_zero one_ne_zero (T.ne _), degree_one2, ← neg_nonpos]
    simpa only [add_zero, smul_zero] using Q.neg2.sum2 _ le_rfl (fun i => by simp [h1]) (fun i i' c => by simp [h2 i i' c])
      _ (wt a) (Int.self_le_toNat _)

variable {F : Type} [Field F] (v : Valuation F Γ) {ζ : ℤ → F} {u : AuxVar2 (g + r) → F}
lemma ThetaShiftRelations.exists_valuation_maxima (S : ThetaShiftRelations h ζ u) (H : NonvanishingOnShiftCosets h u) (h0 : h ≠ 0) (h2 : v 2 = 1) : ∃ ψ, ShiftedValuationMaxima h (fun a => v (u a)) ψ := by
  have z := valuation_char_eq_one v S.pure h0
  choose m hm using fun a => exists_maximizer (fun m => v (u (a + h • toGeometricPoint3 m))) (N := 2) (by norm_num) fun m n => by
    have : a + h • toGeometricPoint3 (m + (2 : ℤ) • n) = a + h • toGeometricPoint3 m + (2 * h) • toGeometricPoint3 n := by (try simp only [to_geometric_point_add, embed_sub, embed_neg2, embed_zsmul, to_geometric_point_zero]); module
    rw [this, S.remaining_condition, map_mul, z, one_mul]
  refine ⟨fun a => v (u (a + h • toGeometricPoint3 (m a))), fun a => by rw [S.even], fun a d h1 h2 => by
    rw [S.low a d h1 h2, map_mul, z, one_mul], fun a b c d y e => ?_, hm, fun a => ⟨m a, rfl⟩, fun a e => ?_⟩
  · obtain ⟨m, hm⟩ := Finite.exists_max fun m : SymplecticIndex g → Fin 2 => v (u (a + y + h • toGeometricPoint3 (basisThreePointLimit m))) *
      v (u (b + y + h • toGeometricPoint3 (basisThreePointLimit m))) * v (u (c + y + h • toGeometricPoint3 (basisThreePointLimit m))) * v (u (d + y + h • toGeometricPoint3 (basisThreePointLimit m)))
    refine ⟨basisThreePointLimit m, ?_⟩
    have := congrArg v (S.exists_complex_compatible_form.choose_spec a b c d y e)
    simp only [map_mul, map_pow, h2, one_pow, one_mul] at this
    rw [this]
    refine v.map_sum_le fun i _ => ?_
    simp only [map_mul, z, one_mul]
    exact hm i
  · obtain ⟨k, hk⟩ := H a
    exact hk (by simpa using (hm a k).trans e.le)
end trop

end MixedShimura2.ValuationGaloisDescent
