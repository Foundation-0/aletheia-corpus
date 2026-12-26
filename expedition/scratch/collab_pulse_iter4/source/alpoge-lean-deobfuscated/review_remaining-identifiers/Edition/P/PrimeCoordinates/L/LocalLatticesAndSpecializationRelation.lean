/- Reading edition
Defines local lattices of rational sections at points, a specialization relation to fibre
values, and global sections regular away from nodes with bounded growth at infinity.
-/

module
public import P.PrimeCoordinates.R.RationalFunctionRegularityAtPoints

@[expose] public section

open Polynomial TensorProduct
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiberBounds
variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W]

theorem tmul_mem_local_sections {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} {x : W} (hr : r ∈ CoordPolynomial s) (hx : x ∈ S) :
    r ⊗ₜ x ∈ regularTensorSubmodule s S := Submodule.subset_span ⟨r, x, mem_regularSubalgebra_iff.1 hr, hx, rfl⟩

theorem map_mem_of_mem_regularTensor {V : Type} [AddCommGroup V] [Module K V] [Module (RatFunc K) V]
    [IsScalarTower K (RatFunc K) V] (f : RatFunc K ⊗[K] W →ₗ[RatFunc K] V) (N : Submodule K V) {s : OnePoint K}
    {S : Submodule K W} (h : ∀ r ∈ CoordPolynomial s, ∀ x ∈ S, f (r ⊗ₜ x) ∈ N) {w} (hw : w ∈ regularTensorSubmodule s S) : f w ∈ N :=
  Submodule.span_induction (fun w hw => by obtain ⟨r, x, hr, hx, rfl⟩ := hw; exact h r (mem_regularSubalgebra_iff.2 hr) x hx)
    (by simp) (fun _ _ _ _ h₁ h₂ => by simpa using N.add_mem h₁ h₂)
    (fun a _ _ h₁ => by rw [LinearMap.map_smul_of_tower]; exact N.smul_mem a h₁) hw

theorem smul_mem_regularTensor {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} (hr : r ∈ CoordPolynomial s) {w}
    (hw : w ∈ regularTensorSubmodule s S) : r • w ∈ regularTensorSubmodule s S :=
  map_mem_of_mem_regularTensor (r • LinearMap.id) (regularTensorSubmodule s S) (fun r' hr' x hx => by
    simpa [TensorProduct.smul_tmul'] using tmul_mem_local_sections (mul_mem hr hr') hx) hw

theorem baseChange_mem_regularTensor {s : OnePoint K} {S S' : Submodule K W} (f : Module.End K W) (hf : ∀ x ∈ S, f x ∈ S')
    {w} (hw : w ∈ regularTensorSubmodule s S) : f.baseChange (RatFunc K) w ∈ regularTensorSubmodule s S' :=
  map_mem_of_mem_regularTensor _ _ (fun r hr x hx => by
    simpa [LinearMap.baseChange_tmul] using tmul_mem_local_sections hr (hf x hx)) hw

def co (φ : Module.Dual K W) : RatFunc K ⊗[K] W →ₗ[RatFunc K] RatFunc K :=
  LinearMap.liftBaseChange (RatFunc K) (Algebra.linearMap K (RatFunc K) ∘ₗ φ)
theorem co_tmul (φ : Module.Dual K W) (r : RatFunc K) (x : W) : co φ (r ⊗ₜ x) = φ x • r := by
  simp [co, LinearMap.liftBaseChange_tmul, Algebra.smul_def, mul_comm]
theorem co_mem {s : OnePoint K} {S : Submodule K W} (φ : Module.Dual K W) {w} (hw : w ∈ regularTensorSubmodule s S) :
    co φ w ∈ CoordPolynomial s :=
  map_mem_of_mem_regularTensor (co φ) (Subalgebra.toSubmodule (CoordPolynomial s)) (fun r hr x _ => by
    rw [co_tmul]; exact Subalgebra.smul_mem _ hr _) hw
theorem co_sum_tmul {J : Type} [Fintype J] (φ : Module.Dual K W) (f : J → K[X]) (x : J → W) :
    co φ (∑ j, polyToRatFunc (f j) ⊗ₜ x j) = polyToRatFunc (∑ j, φ (x j) • f j) := by
  simp only [map_sum, co_tmul]
  exact Finset.sum_congr rfl fun j _ => by simp [Algebra.smul_def, RatFunc.algebraMap_C]

section Val
variable {c : K} {w w' : RatFunc K ⊗[K] W} {x x' : W}
theorem specializesTo_zero (c : K) : SpecializesTo c (0 : RatFunc K ⊗[K] W) 0 := ⟨0, zero_mem _, by simp⟩
theorem specializesTo_add (h : SpecializesTo c w x) (h' : SpecializesTo c w' x') : SpecializesTo c (w + w') (x + x') := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨u', hu', rfl⟩ := h'
  exact ⟨u + u', add_mem hu hu', by rw [TensorProduct.tmul_add, smul_add]; abel⟩
theorem specializesTo_sum {J : Type} (s : Finset J) {w : J → RatFunc K ⊗[K] W} {x : J → W}
    (h : ∀ j ∈ s, SpecializesTo c (w j) (x j)) : SpecializesTo c (∑ j ∈ s, w j) (∑ j ∈ s, x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using specializesTo_zero c
  | insert j s hj ih =>
    simpa only [Finset.sum_insert hj] using specializesTo_add (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem mem_regularTensor_of_specializesTo (h : SpecializesTo c w x) : w ∈ regularTensorSubmodule (c : OnePoint K) (⊤ : Submodule K W) := by
  obtain ⟨u, hu, rfl⟩ := h
  exact add_mem (tmul_mem_local_sections (one_mem _) Submodule.mem_top) (smul_mem_regularTensor (xSubC_mem_regularSubalgebra c c) hu)
theorem specializesTo_poly_tmul (c : K) (p : K[X]) (x : W) : SpecializesTo c (polyToRatFunc p ⊗ₜ[K] x) (p.eval c • x) := by
  refine ⟨polyToRatFunc (p /ₘ (X - C c)) ⊗ₜ x, tmul_mem_local_sections (algebraMap_mem_regularSubalgebra c _) Submodule.mem_top, ?_⟩
  conv_lhs => rw [← modByMonic_add_div p (X - C c), modByMonic_X_sub_C_eq_C_eval]
  rw [map_add, map_mul, algebraMap_X_sub_C, add_tmul, TensorProduct.smul_tmul', smul_eq_mul, TensorProduct.tmul_smul,
    TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
  simp [RatFunc.algebraMap_C]
theorem specializesTo_xSubC_smul_zero (hw : w ∈ regularTensorSubmodule (c : OnePoint K) (⊤ : Submodule K W)) : SpecializesTo c (wittVariables c • w) 0 :=
    ⟨w, hw, by simp⟩
theorem specializesTo_poly_smul (p : K[X]) (h : SpecializesTo c w x) : SpecializesTo c (polyToRatFunc p • w) (p.eval c • x) := by
  obtain ⟨u, hu, rfl⟩ := h
  have h₁ := specializesTo_add (specializesTo_poly_tmul c p x) (specializesTo_xSubC_smul_zero (smul_mem_regularTensor (algebraMap_mem_regularSubalgebra c p) hu))
  rw [add_zero] at h₁
  rwa [smul_add, TensorProduct.smul_tmul', smul_eq_mul, mul_one, smul_comm]
theorem specializesTo_baseChange (f : Module.End K W) (h : SpecializesTo c w x) : SpecializesTo c (f.baseChange (RatFunc K) w) (f x) := by
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨f.baseChange (RatFunc K) u, baseChange_mem_regularTensor f (fun _ _ => Submodule.mem_top) hu,
    by simp [LinearMap.baseChange_tmul]⟩
end Val

def localNodeWeight (c : K) (z : ℤ → Submodule K W) : Submodule K (RatFunc K ⊗[K] W) :=
  Submodule.span K {w | ∃ (a : ℤ), ∃ r ∈ CoordPolynomial (c : OnePoint K), ∃ x ∈ z a, w = wittVariables c ^ (-a) • r ⊗ₜ x}

section localNodeWeight
variable {c : K} {z z' : ℤ → Submodule K W}
theorem tmul_mem_localLattice (a : ℤ) {r : RatFunc K} (hr : r ∈ CoordPolynomial (c : OnePoint K)) {x : W} (hx : x ∈ z a) :
    wittVariables c ^ (-a) • r ⊗ₜ x ∈ localNodeWeight c z := Submodule.subset_span ⟨a, r, hr, x, hx, rfl⟩
theorem zpow_smul_mem_localLattice (a : ℤ) {u} (hu : u ∈ regularTensorSubmodule (c : OnePoint K) (z a)) : wittVariables c ^ (-a) • u ∈ localNodeWeight c z :=
  map_mem_of_mem_regularTensor (wittVariables c ^ (-a) • LinearMap.id) (localNodeWeight c z) (fun r hr x hx => by
    simpa only [LinearMap.smul_apply, LinearMap.id_apply] using tmul_mem_localLattice a hr hx) hu
theorem map_mem_of_mem_localLattice {V : Type} [AddCommGroup V] [Module K V] [Module (RatFunc K) V]
    [IsScalarTower K (RatFunc K) V] (f : RatFunc K ⊗[K] W →ₗ[RatFunc K] V) (N : Submodule K V)
    (h : ∀ a, ∀ r ∈ CoordPolynomial (c : OnePoint K), ∀ x ∈ z a, wittVariables c ^ (-a) • f (r ⊗ₜ x) ∈ N) {w} (hw : w ∈ localNodeWeight c z) :
    f w ∈ N :=
  Submodule.span_induction (fun w hw => by obtain ⟨a, r, hr, x, hx, rfl⟩ := hw; rw [map_smul]; exact h a r hr x hx)
    (by simp) (fun _ _ _ _ h₁ h₂ => by simpa using N.add_mem h₁ h₂)
    (fun a _ _ h₁ => by rw [LinearMap.map_smul_of_tower]; exact N.smul_mem a h₁) hw
theorem baseChange_mem_localLattice (f : Module.End K W) (hf : ∀ a, ∀ x ∈ z a, f x ∈ z' a) {w} (hw : w ∈ localNodeWeight c z) :
    f.baseChange (RatFunc K) w ∈ localNodeWeight c z' :=
  map_mem_of_mem_localLattice _ _ (fun a r hr x hx => by
    simpa [LinearMap.baseChange_tmul] using tmul_mem_localLattice a hr (hf a x hx)) hw
theorem xSubC_pow_smul_mem_regularTensor {R : ℕ} (hz : ∀ a : ℤ, (R : ℤ) < a → z a = ⊥) {w} (hw : w ∈ localNodeWeight c z) :
    wittVariables c ^ R • w ∈ regularTensorSubmodule (c : OnePoint K) (⊤ : Submodule K W) :=
  map_mem_of_mem_localLattice (wittVariables c ^ R • LinearMap.id) (regularTensorSubmodule (c : OnePoint K) ⊤) (fun a r hr x hx => by
    rcases le_or_gt a R with ha | ha
    · rw [LinearMap.smul_apply, LinearMap.id_apply, smul_smul, ← zpow_natCast, ← zpow_add₀ (xSubC_ne_zero c)]
      exact smul_mem_regularTensor (xSubC_zpow_mem_regularSubalgebra c (by omega)) (tmul_mem_local_sections hr Submodule.mem_top)
    · rw [hz a ha, Submodule.mem_bot] at hx
      simp [hx]) hw
theorem xSubC_zpow_mul_co_mem_regular (anti : Antitone z) {a : ℤ} {φ : Module.Dual K W} (hφ : ∀ x ∈ z a, φ x = 0) {w}
    (hw : w ∈ localNodeWeight c z) : wittVariables c ^ (a - 1) * co φ w ∈ CoordPolynomial (c : OnePoint K) :=
  map_mem_of_mem_localLattice (wittVariables c ^ (a - 1) • co φ) (Subalgebra.toSubmodule (CoordPolynomial (c : OnePoint K))) (fun b r hr x hx => by
    rw [LinearMap.smul_apply, co_tmul, smul_smul, Subalgebra.mem_toSubmodule, smul_eq_mul]
    rcases le_or_gt a b with hb | hb
    · simp [hφ x (anti hb hx)]
    · rw [← zpow_add₀ (xSubC_ne_zero c)]
      exact mul_mem (xSubC_zpow_mem_regularSubalgebra c (by omega)) (Subalgebra.smul_mem _ hr _)) hw
end localNodeWeight

structure coefficientSpace {k : ℕ} (b : Fin k → K) (z : Fin k → ℤ → Submodule K W) (c : ℤ) (w : RatFunc K ⊗[K] W) : Prop where
  node : ∀ v, w ∈ localNodeWeight (b v) (z v)
  off : ∀ s : K, (∀ v, s ≠ b v) → w ∈ regularTensorSubmodule (s : OnePoint K) (⊤ : Submodule K W)
  infty : (RatFunc.X : RatFunc K) ^ c • w ∈ regularTensorSubmodule OnePoint.infty (⊤ : Submodule K W)

namespace coefficientSpace
variable {k : ℕ} {b : Fin k → K} {z : Fin k → ℤ → Submodule K W} {c c' : ℤ} {w : RatFunc K ⊗[K] W}
theorem lower_left_trace_eq_zero (h : coefficientSpace b z c w) (hc : c' ≤ c) : coefficientSpace b z c' w := by
  refine ⟨h.node, h.off, ?_⟩
  have h₁ := smul_mem_regularTensor (X_zpow_mem_infty (K := K) (a := c' - c) (by omega)) h.infty
  rwa [smul_smul, ← zpow_add₀ RatFunc.X_ne_zero, sub_add_cancel] at h₁
theorem coefficientSpace_baseChange (h : coefficientSpace b z c w) (f : Module.End K W) (hf : ∀ v a, ∀ x ∈ z v a, f x ∈ z v a) :
    coefficientSpace b z c (f.baseChange (RatFunc K) w) := by
  refine ⟨fun v => baseChange_mem_localLattice f (hf v) (h.node v),
    fun s hs => baseChange_mem_regularTensor f (fun _ _ => Submodule.mem_top) (h.off s hs), ?_⟩
  rw [← map_smul]
  exact baseChange_mem_regularTensor f (fun _ _ => Submodule.mem_top) h.infty
end coefficientSpace
def gen {k : ℕ} (b : Fin k → K) (z : Fin k → ℤ → Submodule K W) (c : ℤ) :
    Submodule (RatFunc K) (RatFunc K ⊗[K] W) := Submodule.span (RatFunc K) {w | coefficientSpace b z c w}

end AuxiliaryTheory.PrimeCoordinates.FiberBounds
