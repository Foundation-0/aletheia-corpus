module

public import AbcConjecture.Foundations.HarderNarasimhan.SectionTransport.LocalRings

@[expose] public section

open Polynomial TensorProduct
noncomputable section
namespace AbcFoundations.JetTheory.SectionTransport
variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W]

theorem tmul_mem_locAt {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} {x : W} (hr : r ∈ O s) (hx : x ∈ S) :
    r ⊗ₜ x ∈ locAt s S := Submodule.subset_span ⟨r, x, hr, hx, rfl⟩

theorem map_mem_of_locAt {V : Type} [AddCommGroup V] [Module K V] [Module (RatFunc K) V]
    [IsScalarTower K (RatFunc K) V] (f : RatFunc K ⊗[K] W →ₗ[RatFunc K] V) (N : Submodule K V) {s : OnePoint K}
    {S : Submodule K W} (h : ∀ r ∈ O s, ∀ x ∈ S, f (r ⊗ₜ x) ∈ N) {w} (hw : w ∈ locAt s S) : f w ∈ N := by
  have : locAt s S ≤ N.comap (f.restrictScalars K) := Submodule.span_le.2 <| by
    rintro _ ⟨r, x, hr, hx, rfl⟩
    exact h r hr x hx
  exact this hw

theorem smul_mem_locAt {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} (hr : r ∈ O s) {w}
    (hw : w ∈ locAt s S) : r • w ∈ locAt s S :=
  map_mem_of_locAt (r • LinearMap.id) _ (fun _ hr' _ hx => tmul_mem_locAt (mul_mem hr hr') hx) hw

theorem baseChange_mem_locAt {s : OnePoint K} {S S' : Submodule K W} (f : Module.End K W) (hf : ∀ x ∈ S, f x ∈ S')
    {w} (hw : w ∈ locAt s S) : f.baseChange (RatFunc K) w ∈ locAt s S' :=
  map_mem_of_locAt _ _ (fun _ hr x hx => tmul_mem_locAt hr (hf x hx)) hw

def co (φ : Module.Dual K W) : RatFunc K ⊗[K] W →ₗ[RatFunc K] RatFunc K :=
  LinearMap.liftBaseChange (RatFunc K) (Algebra.linearMap K (RatFunc K) ∘ₗ φ)
theorem co_tmul (φ : Module.Dual K W) (r : RatFunc K) (x : W) : co φ (r ⊗ₜ x) = φ x • r := by
  simp [co, RatFunc.smul_eq_C_mul, mul_comm]
theorem co_mem {s : OnePoint K} {S : Submodule K W} (φ : Module.Dual K W) {w} (hw : w ∈ locAt s S) :
    co φ w ∈ O s :=
  map_mem_of_locAt (co φ) (Subalgebra.toSubmodule (O s))
    (fun r hr x _ => co_tmul φ r x ▸ Submodule.smul_mem _ _ hr) hw
theorem co_sum {J : Type} [Fintype J] (φ : Module.Dual K W) (f : J → K[X]) (x : J → W) :
    co φ (∑ j, pol (f j) ⊗ₜ x j) = pol (∑ j, φ (x j) • f j) := by
  simp only [map_sum, co_tmul, Algebra.smul_def, map_mul]
  rfl

section Val
variable {c : K} {w w' : RatFunc K ⊗[K] W} {x x' : W}
theorem hasVal_zero (c : K) : HasVal c (0 : RatFunc K ⊗[K] W) 0 := ⟨0, zero_mem _, by simp⟩
theorem hasVal_add (h : HasVal c w x) (h' : HasVal c w' x') : HasVal c (w + w') (x + x') := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨u', hu', rfl⟩ := h'
  exact ⟨u + u', add_mem hu hu', by rw [tmul_add, smul_add]; abel⟩
theorem hasVal_sum {J : Type} (s : Finset J) {w : J → RatFunc K ⊗[K] W} {x : J → W}
    (h : ∀ j ∈ s, HasVal c (w j) (x j)) : HasVal c (∑ j ∈ s, w j) (∑ j ∈ s, x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasVal_zero c
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact hasVal_add (h j (Finset.mem_insert_self j s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem mem_locAt_of_hasVal (h : HasVal c w x) : w ∈ locAt (c : OnePoint K) (⊤ : Submodule K W) := by
  obtain ⟨u, hu, rfl⟩ := h
  exact add_mem (tmul_mem_locAt (one_mem _) trivial) (smul_mem_locAt (uni_mem c c) hu)
theorem hasVal_pol_smul (p : K[X]) (h : HasVal c w x) : HasVal c (pol p • w) (p.eval c • x) := by
  obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (a := c) (p := p)
  have hp : pol p = RatFunc.C (p.eval c) + uni c * pol q := by
    rw [← pol_uni, ← map_mul, ← hq, map_sub, RatFunc.algebraMap_C]; ring
  have hw := mem_locAt_of_hasVal h
  obtain ⟨u, hu, e⟩ := h
  refine ⟨p.eval c • u + pol q • w, add_mem (Submodule.smul_mem _ _ hu) (smul_mem_locAt (pol_mem c q) hw), ?_⟩
  have hC : RatFunc.C (p.eval c) • w = p.eval c • w := algebraMap_smul (RatFunc K) (p.eval c) w
  rw [hp, add_smul, mul_smul, hC, smul_add, tmul_smul, ← add_assoc, smul_comm (uni c) (p.eval c), ← smul_add, ← e]
theorem hasVal_pol_tmul (c : K) (p : K[X]) (x : W) : HasVal c (pol p ⊗ₜ[K] x) (p.eval c • x) := by
  have := hasVal_pol_smul p (⟨0, zero_mem _, by simp⟩ : HasVal c ((1 : RatFunc K) ⊗ₜ[K] x) x)
  rwa [smul_tmul', smul_eq_mul, mul_one] at this
theorem hasVal_uni_smul (hw : w ∈ locAt (c : OnePoint K) (⊤ : Submodule K W)) : HasVal c (uni c • w) 0 :=
  ⟨w, hw, by simp⟩
theorem hasVal_baseChange (f : Module.End K W) (h : HasVal c w x) : HasVal c (f.baseChange (RatFunc K) w) (f x) := by
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨_, baseChange_mem_locAt (S := ⊤) (S' := ⊤) f (fun _ _ => trivial) hu,
    by rw [map_add, map_smul, LinearMap.baseChange_tmul]⟩
end Val

def Lam (c : K) (z : ℤ → Submodule K W) : Submodule K (RatFunc K ⊗[K] W) :=
  Submodule.span K {w | ∃ (a : ℤ), ∃ r ∈ O (c : OnePoint K), ∃ x ∈ z a, w = uni c ^ (-a) • r ⊗ₜ x}

section Lam
variable {c : K} {z z' : ℤ → Submodule K W}
theorem tmul_mem_Lam (a : ℤ) {r : RatFunc K} (hr : r ∈ O (c : OnePoint K)) {x : W} (hx : x ∈ z a) :
    uni c ^ (-a) • r ⊗ₜ x ∈ Lam c z := Submodule.subset_span ⟨a, r, hr, x, hx, rfl⟩
theorem smul_mem_Lam (a : ℤ) {u} (hu : u ∈ locAt (c : OnePoint K) (z a)) : uni c ^ (-a) • u ∈ Lam c z :=
  map_mem_of_locAt (uni c ^ (-a) • LinearMap.id) _ (fun _ hr _ hx => tmul_mem_Lam a hr hx) hu
theorem map_mem_of_Lam {V : Type} [AddCommGroup V] [Module K V] [Module (RatFunc K) V]
    [IsScalarTower K (RatFunc K) V] (f : RatFunc K ⊗[K] W →ₗ[RatFunc K] V) (N : Submodule K V)
    (h : ∀ a, ∀ r ∈ O (c : OnePoint K), ∀ x ∈ z a, uni c ^ (-a) • f (r ⊗ₜ x) ∈ N) {w} (hw : w ∈ Lam c z) :
    f w ∈ N := by
  have : Lam c z ≤ N.comap (f.restrictScalars K) := Submodule.span_le.2 <| by
    rintro _ ⟨a, r, hr, x, hx, rfl⟩
    simpa using h a r hr x hx
  exact this hw
theorem baseChange_mem_Lam (f : Module.End K W) (hf : ∀ a, ∀ x ∈ z a, f x ∈ z' a) {w} (hw : w ∈ Lam c z) :
    f.baseChange (RatFunc K) w ∈ Lam c z' :=
  map_mem_of_Lam _ _ (fun a _ hr x hx => tmul_mem_Lam a hr (hf a x hx)) hw
theorem pow_smul_mem_locAt {R : ℕ} (hz : ∀ a : ℤ, (R : ℤ) < a → z a = ⊥) {w} (hw : w ∈ Lam c z) :
    uni c ^ R • w ∈ locAt (c : OnePoint K) (⊤ : Submodule K W) := by
  refine map_mem_of_Lam (uni c ^ R • LinearMap.id) _ (fun a r hr x hx => ?_) hw
  rcases lt_or_ge (R : ℤ) a with ha | ha
  · obtain rfl : x = 0 := by simpa [hz a ha] using hx
    simp
  · rw [LinearMap.smul_apply, smul_smul, ← zpow_natCast, ← zpow_add₀ (uni_ne_zero c)]
    exact smul_mem_locAt (uni_zpow_mem c (by omega)) (tmul_mem_locAt hr trivial)
theorem co_mem_of_Lam (anti : Antitone z) {a : ℤ} {φ : Module.Dual K W} (hφ : ∀ x ∈ z a, φ x = 0) {w}
    (hw : w ∈ Lam c z) : uni c ^ (a - 1) * co φ w ∈ O (c : OnePoint K) := by
  refine map_mem_of_Lam (uni c ^ (a - 1) • co φ) (Subalgebra.toSubmodule (O c)) (fun a' r hr x hx => ?_) hw
  rw [LinearMap.smul_apply, smul_smul, ← zpow_add₀ (uni_ne_zero c), co_tmul]
  rcases le_or_gt a a' with ha | ha
  · simp [hφ x (anti ha hx)]
  · exact (O _).mul_mem (uni_zpow_mem c (by omega)) ((O _).smul_mem hr _)
end Lam

structure Sec {k : ℕ} (b : Fin k → K) (z : Fin k → ℤ → Submodule K W) (c : ℤ) (w : RatFunc K ⊗[K] W) : Prop where
  node : ∀ v, w ∈ Lam (b v) (z v)
  off : ∀ s : K, (∀ v, s ≠ b v) → w ∈ locAt (s : OnePoint K) (⊤ : Submodule K W)
  infty : (RatFunc.X : RatFunc K) ^ c • w ∈ locAt OnePoint.infty (⊤ : Submodule K W)

namespace Sec
variable {k : ℕ} {b : Fin k → K} {z : Fin k → ℤ → Submodule K W} {c c' : ℤ} {w : RatFunc K ⊗[K] W}
theorem anti (h : Sec b z c w) (hc : c' ≤ c) : Sec b z c' w := by
  refine ⟨h.node, h.off, ?_⟩
  have := smul_mem_locAt (X_zpow_mem_infty (sub_nonpos.2 hc)) h.infty
  rwa [smul_smul, ← zpow_add₀ RatFunc.X_ne_zero, sub_add_cancel] at this
theorem baseChange (h : Sec b z c w) (f : Module.End K W) (hf : ∀ v a, ∀ x ∈ z v a, f x ∈ z v a) :
    Sec b z c (f.baseChange (RatFunc K) w) := by
  refine ⟨fun v => baseChange_mem_Lam f (hf v) (h.node v),
    fun s hs => baseChange_mem_locAt (S := ⊤) (S' := ⊤) f (fun _ _ => trivial) (h.off s hs), ?_⟩
  rw [← map_smul]
  exact baseChange_mem_locAt (S := ⊤) (S' := ⊤) f (fun _ _ => trivial) h.infty
end Sec
def gen {k : ℕ} (b : Fin k → K) (z : Fin k → ℤ → Submodule K W) (c : ℤ) :
    Submodule (RatFunc K) (RatFunc K ⊗[K] W) := Submodule.span (RatFunc K) {w | Sec b z c w}

end AbcFoundations.JetTheory.SectionTransport
