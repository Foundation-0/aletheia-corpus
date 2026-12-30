module

public import AbcConjecture.Foundations.HarderNarasimhan.CurveGradedFiber.Subbundles
public import AbcConjecture.Foundations.HarderNarasimhan.LatticeCompleteness
public import AbcConjecture.Foundations.Preliminaries.ValuedLattices.MonotoneExtension

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard PP PP.Sub
namespace HarderNarasimhan.GradedFiberCurve
variable {K : Type} [Field K] {Λ : Lev K} {M : FiniteLengthSystem.{0} K}

theorem smul_smul_z (c : Cells M) (a b : ℕ) : ((c.smul a).smul b).z = (c.smul (b * a)).z := by
  rw [smul_z, smul_z, smul_z, ← mul_smul, Nat.cast_mul]
theorem smul_smul_z' (c : Cells M) (a b : ℕ) : ((c.smul a).smul b).z' = (c.smul (b * a)).z' := by
  rw [smul_z', smul_z', smul_z', ← mul_smul, Nat.cast_mul]

def gradedFiberAt (Λ : Lev K) (f : ℕ) (s : OnePoint K) (c : Cells M) (𝔟 : Subbundle₂ M) : M.Sub Unit :=
  𝔟.subbundleGradedFiber (nodeMat (Λ.root f s)) c

theorem gradedFiberAt_congr {f : ℕ} {s : OnePoint K} {c c' : Cells M} (𝔟 : Subbundle₂ M) (hz : c'.z = c.z) (hz' : c'.z' = c.z') :
    gradedFiberAt Λ f s c' 𝔟 = gradedFiberAt Λ f s c 𝔟 := gradedFiber_congr_ends (det_ne _) 𝔟 hz hz'

theorem gradedFiberAt_smul_one (f : ℕ) (s : OnePoint K) (c : Cells M) (𝔟 : Subbundle₂ M) :
    gradedFiberAt Λ f s (c.smul (Λ.q ^ 0)) 𝔟 = gradedFiberAt Λ f s c 𝔟 :=
  gradedFiberAt_congr 𝔟 (by simp [smul_z]) (by simp [smul_z'])

theorem gradedFiberAt_pull (f : ℕ) (s : OnePoint K) (c : Cells M) (𝔟 : Subbundle₂ M) :
    gradedFiberAt Λ (f + 1) s (c.smul Λ.q) (𝔟.pull Λ) = gradedFiberAt Λ f s c 𝔟 := by
  rw [gradedFiberAt, Subbundle₂.subbundleGradedFiber_pull, Λ.root_succ, gradedFiberAt]

variable [Infinite K]

theorem exists_lift (f k : ℕ) (𝔟 : Subbundle₂ M) (h : 𝔟.FinDeg) : ∃ 𝔟' h', Cv.gen Λ (f + k) 𝔟' h' = Cv.gen Λ f 𝔟 h ∧
    ∀ s c, gradedFiberAt Λ (f + k) s (c.smul (Λ.q ^ k)) 𝔟' = gradedFiberAt Λ f s c 𝔟 := by
  induction k with
  | zero => exact ⟨𝔟, h, rfl, fun s c => gradedFiberAt_smul_one f s c 𝔟⟩
  | succ k ih =>
    obtain ⟨𝔟', h', e, e'⟩ := ih
    rw [← Nat.add_assoc]
    refine ⟨𝔟'.pull Λ, (𝔟'.pull_rank_degree Λ).2.1.2 h', by rw [Cv.gen_pull _ h', e], fun s c => ?_⟩
    rw [← e', ← gradedFiberAt_pull (f + k) s]
    exact gradedFiberAt_congr _ (by rw [smul_smul_z, pow_succ']) (by rw [smul_smul_z', pow_succ'])

def above (Λ : Lev K) (M : FiniteLengthSystem.{0} K) (j : ℕ) : Set (Cv Λ M) := {x | ∃ i 𝔟 h, x = Cv.gen Λ (j + i) 𝔟 h}

theorem dense_above (j : ℕ) (x : Cv Λ M) : x ∈ ValLat.cl (above Λ M j) := fun ε hε => by
  obtain ⟨f, 𝔟, h, near⟩ := x.2 _ (half_pos hε)
  obtain ⟨𝔟', h', e, -⟩ := exists_lift (Λ := Λ) f j 𝔟 h
  rw [Nat.add_comm] at e
  exact ⟨Cv.gen Λ f 𝔟 h, ⟨f, 𝔟', h', e.symm⟩,
    ((Cv.d1_le_iff x (Cv.gen Λ f 𝔟 h) _).2 near).trans_lt (half_lt_self hε)⟩

private theorem rel_gradedFiberAt_le (f : ℕ) (s : OnePoint K) (c : Cells M) {𝔟 𝔟' : Subbundle₂ M} (h : 𝔟.FinDeg) (h' : 𝔟'.FinDeg) :
    ValLat.rel (gradedFiberAt Λ f s c 𝔟) (gradedFiberAt Λ f s c 𝔟') ≤ ValLat.rel (Cv.gen Λ f 𝔟 h) (Cv.gen Λ f 𝔟' h') := by
  have le : gradedFiberAt Λ f s c (𝔟.inf 𝔟') ≤ gradedFiberAt Λ f s c 𝔟 ⊓ gradedFiberAt Λ f s c 𝔟' :=
    le_inf (Subbundle₂.subbundleGradedFiber_mono c (Subbundle₂.le_def.2 fun _ => inf_le_left)) (Subbundle₂.subbundleGradedFiber_mono c (Subbundle₂.le_def.2 fun _ => inf_le_right))
  have := FiniteLengthSystem.length_mono₂ le
  rw [gradedFiberAt, Subbundle₂.length_subbundleGradedFiber (det_ne _)] at this
  rw [ValLat.rel, ValLat.rel, ← Cv.gen_inf, Cv.val_gen, Cv.val_gen, FiniteLengthSystem.val_eq_length, FiniteLengthSystem.val_eq_length]
  rw [gradedFiberAt, Subbundle₂.length_subbundleGradedFiber (det_ne _), ← gradedFiberAt]
  linarith

structure IsGradedEval (j : ℕ) (s : OnePoint K) (c : Cells M) (F : Cv Λ M →o M.Sub Unit) : Prop where
  val : ∀ x, val (F x) = val x
  gen : ∀ i 𝔟 h, F (Cv.gen Λ (j + i) 𝔟 h) = gradedFiberAt Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟

theorem exists_isGev (j : ℕ) (s : OnePoint K) (c : Cells M) : ∃ F : Cv Λ M →o M.Sub Unit, IsGradedEval j s c F := by
  let P : Cv Λ M → M.Sub Unit → Prop := fun x S =>
    ∃ i 𝔟 h, x = Cv.gen Λ (j + i) 𝔟 h ∧ S = gradedFiberAt Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟
  have lift : ∀ {i 𝔟 h} (k : ℕ), ∃ 𝔟' h', Cv.gen Λ (j + i) 𝔟 h = Cv.gen Λ (j + (i + k)) 𝔟' h' ∧
      gradedFiberAt Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟 = gradedFiberAt Λ (j + (i + k)) s (c.smul (Λ.q ^ (i + k))) 𝔟' := by
    intro i 𝔟 h k
    obtain ⟨𝔟', h', e, e'⟩ := exists_lift (Λ := Λ) (j + i) k 𝔟 h
    refine ⟨𝔟', h', by rw [← e, Nat.add_assoc], ?_⟩
    rw [← e', Nat.add_assoc]
    exact gradedFiberAt_congr _ (by rw [smul_smul_z, pow_add, mul_comm]) (by rw [smul_smul_z', pow_add, mul_comm])
  refine (ValLat.exists_extend_mono (P := P) ?_ ?_ ?_).imp fun F hF =>
    ⟨hF.2, fun i 𝔟 h => hF.1 _ _ ⟨i, 𝔟, h, rfl, rfl⟩⟩
  · rintro _ _ _ _ ⟨i, 𝔟, h, rfl, rfl⟩ ⟨k, 𝔟', h', rfl, rfl⟩
    obtain ⟨𝔠, _, e₁, e₂⟩ := lift (i := i) (h := h) k
    obtain ⟨𝔠', _, e₁', e₂'⟩ := lift (i := k) (h := h') i
    rw [e₁, e₂, e₁', e₂', Nat.add_comm k i]
    exact rel_gradedFiberAt_le _ _ _ _ _
  · intro x ε hε
    obtain ⟨_, ⟨i, 𝔟, h, rfl⟩, near⟩ := dense_above j x ε hε
    exact ⟨_, ⟨_, i, 𝔟, h, rfl, rfl⟩, near⟩
  · rintro _ _ ⟨i, 𝔟, h, rfl, rfl⟩
    rw [Cv.val_gen, FiniteLengthSystem.val_eq_length, gradedFiberAt, Subbundle₂.length_subbundleGradedFiber (det_ne _)]

theorem ext_above (j : ℕ) {L : Type*} [RkLat L] {F G : Cv Λ M → L} (hF : Monotone F) (hG : Monotone G)
    (vF : ∀ x, val (F x) = val x) (vG : ∀ x, val (G x) = val x)
    (h : ∀ i 𝔟 h, F (Cv.gen Λ (j + i) 𝔟 h) = G (Cv.gen Λ (j + i) 𝔟 h)) (x : Cv Λ M) : F x = G x :=
  ValLat.eq_of_dense (dense_above j) (ValLat.d1_map_le hF vF) (ValLat.d1_map_le hG vG)
    (by rintro _ ⟨i, 𝔟, h', rfl⟩; exact h i 𝔟 h') x

theorem cst_eq_gen (f : ℕ) (S : M.Sub Unit) : Cv.cst Λ S = Cv.gen Λ f (Subbundle₂.const S) (Subbundle₂.const_finDeg S).1 :=
  Cv.ext fun _ => (Subbundle₂.const_fib S _).symm

namespace IsGradedEval
variable {j : ℕ} {s : OnePoint K} {c : Cells M} {F : Cv Λ M →o M.Sub Unit} (hF : IsGradedEval j s c F)
include hF

theorem d1_le (x y : Cv Λ M) : ValLat.d1 (F x) (F y) ≤ ValLat.d1 x y := ValLat.d1_map_le F.mono hF.val x y

theorem top : F ⊤ = ⊤ := RkLat.eq_top_of_val ((hF.val ⊤).trans Cv.mass_eq).ge

theorem bot : F ⊥ = ⊥ := Fil.map_bot_of_val F hF.val

theorem gen_self (𝔟 : Subbundle₂ M) (h : 𝔟.FinDeg) : F (Cv.gen Λ j 𝔟 h) = gradedFiberAt Λ j s c 𝔟 :=
  (hF.gen 0 𝔟 h).trans (gradedFiberAt_smul_one j s c 𝔟)

theorem cst (S : M.Sub Unit) : F (Cv.cst Λ S) = c.grSub Unit S := by
  rw [cst_eq_gen j, hF.gen_self, gradedFiberAt, Subbundle₂.subbundleGradedFiber_const (det_ne _)]

theorem grSub_smul (i : ℕ) (S : M.Sub Unit) : (c.smul (Λ.q ^ i)).grSub Unit S = c.grSub Unit S := by
  rw [← hF.cst, cst_eq_gen (j + i), hF.gen, gradedFiberAt, Subbundle₂.subbundleGradedFiber_const (det_ne _)]

theorem le_of_le_cst {A : M.Sub Unit} (hA : Fil.KeepsSub c.z c.z' A) {x : Cv Λ M} (hx : x ≤ Cv.cst Λ A) : F x ≤ A :=
  (F.mono hx).trans_eq ((hF.cst A).trans (c.grSub_eq hA))
end IsGradedEval

end HarderNarasimhan.GradedFiberCurve
end AbcFoundations
