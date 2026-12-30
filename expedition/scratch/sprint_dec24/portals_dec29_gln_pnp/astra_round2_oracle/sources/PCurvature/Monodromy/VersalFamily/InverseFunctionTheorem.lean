import PCurvature.Monodromy.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
namespace PCurvatureTheory.Monodromy.Versal
open MvPolynomial Function
open RingHom (ker)
variable {K R T ξ τ : Type} [Field K] [CommRing R] [Algebra K R] [CommRing T] [Algebra K T] [Fintype τ] [DecidableEq τ] {k : ℕ}
  {ρ : R →ₐ[K] K} {φ : R →ₗ[K] K}

def IsDer (ρ : R →ₐ[K] K) (φ : R →ₗ[K] K) : Prop := ∀ f g, φ (f * g) = φ f * ρ g + ρ f * φ g

theorem IsDer.const (h : IsDer ρ φ) (c : K) : φ (algebraMap K R c) = 0 := by
  simp [Algebra.algebraMap_eq_smul_one, show φ 1 = 0 by simpa using h 1 1]

theorem IsDer.comp (h : IsDer ρ φ) (θ : T →ₐ[K] R) : IsDer (ρ.comp θ) (φ ∘ₗ θ.toLinearMap) := fun f g => by simpa using h (θ f) (θ g)

theorem mem_of_der (B : Subalgebra K R) (pow : ∀ f ∈ ker ρ ^ k, f ∈ B) (h : ∀ φ, IsDer ρ φ → (∀ f ∈ B, φ f = 0) → ∀ f, φ f = 0) (f) : f ∈ B := by
  have two f : ∃ b ∈ B, f - b ∈ ker ρ ^ 2 := by
    suffices f ∈ B.toSubmodule ⊔ (ker ρ ^ 2).restrictScalars K by
      obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.1 this
      exact ⟨b, hb, by rwa [add_sub_cancel_left]⟩
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff ..).1 fun φ hφ => ?_
    rw [Submodule.mem_dualAnnihilator] at hφ
    refine h φ (fun f g => ?_) (fun f h => hφ f (Submodule.mem_sup_left h)) f
    have mem f : f - ρ f • 1 ∈ ker ρ := by simp
    have := hφ _ (Submodule.mem_sup_right ((sq (ker ρ)).ge (Ideal.mul_mem_mul (mem f) (mem g))))
    simp [mul_sub, sub_mul, hφ 1 (Submodule.mem_sup_left B.one_mem)] at this
    grind
  have step n : ∀ f ∈ ker ρ ^ n, ∃ b ∈ B, f - b ∈ ker ρ ^ (n + 1) := by
    induction n with
    | zero => exact fun f _ => ⟨_, B.algebraMap_mem (ρ f), by simp⟩
    | succ n ih =>
      intro f hf
      rw [pow_succ] at hf
      refine Submodule.mul_induction_on hf (fun x hx y hy => ?_) fun x y ⟨a, ha, h⟩ ⟨b, hb, h'⟩ =>
        ⟨_, add_mem ha hb, add_sub_add_comm x y a b ▸ add_mem h h'⟩
      obtain ⟨a, ha, h⟩ := ih x hx
      obtain ⟨b, hb, h'⟩ := two y
      have : b ∈ ker ρ := (Submodule.sub_mem_iff_right _ hy).1 (Ideal.pow_le_self two_ne_zero h')
      refine ⟨_, mul_mem ha hb, ?_⟩
      rw [show x * y - a * b = x * (y - b) + (x - a) * b by ring]
      exact add_mem ((pow_add (ker ρ) n 2).ge (Ideal.mul_mem_mul hx h')) ((pow_succ (ker ρ) _).ge (Ideal.mul_mem_mul h this))
  have (n : ℕ) : ∃ b ∈ B, f - b ∈ ker ρ ^ n := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨a, ha, h⟩ := ih
      obtain ⟨b, hb, h⟩ := step n _ h
      exact ⟨_, add_mem ha hb, by rwa [← sub_sub]⟩
  obtain ⟨b, hb, h⟩ := this k
  simpa using add_mem hb (pow _ h)

variable (K T τ k) in
structure Free where
  μ : MvPolynomial τ K →ₐ[K] T
  ρ : T →ₐ[K] K
  d : τ → T →ₗ[K] K
  onto : Surjective μ
  ker_eq : ker μ = idealOfVars τ K ^ k
  vars : idealOfVars τ K = (ker ρ).comap μ
  der (t) : IsDer ρ (d t)
  dual (t s) : d t (μ (X s)) = if s = t then 1 else 0

namespace Free
variable (J : Free K T τ k)

omit [Fintype τ] in
theorem map_vars : (idealOfVars τ K).map J.μ = ker J.ρ := J.vars ▸ Ideal.map_comap_of_surjective _ J.onto _

omit [Fintype τ] in
theorem nil : ker J.ρ ^ k = ⊥ := by rw [← map_vars, ← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, J.ker_eq]

omit [Fintype τ] in
theorem zero (t) : J.ρ (J.μ (X t)) = 0 := J.vars.le (Ideal.subset_span ⟨t, rfl⟩)

variable (θ : MvPolynomial ξ K →ₐ[K] T)

theorem eq_sum {φ} (h : IsDer (J.ρ.comp θ) φ) {a : τ → K} (ha : ∀ q, φ (X q) = ∑ t, a t * J.d t (θ (X q))) (f) : φ f = ∑ t, a t * J.d t (θ f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simpa [(J.der _).const] using h.const c
  | add f g hf hg => simp [hf, hg, mul_add, Finset.sum_add_distrib]
  | mul_X f q hf =>
    rw [h, hf, ha, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr! 1 with t; simp [J.der t _ _]; ring

theorem surjective (li : ∀ a : τ → K, (∀ q, ∑ t, a t * J.d t (θ (X q)) = 0) → a = 0) : Surjective θ := by
  refine mem_of_der (ρ := J.ρ) (k := k) θ.range (fun f h => Ideal.mem_bot.1 (J.nil.le h) ▸ zero_mem _) fun φ h kill f => ?_
  obtain ⟨a, ha⟩ : ∃ a : τ → K, ∀ f, φ f = ∑ t, a t * J.d t f :=
    ⟨fun t => φ (J.μ (X t)), J.onto.forall.2 (J.eq_sum J.μ (h.comp J.μ) (by simp [J.dual]))⟩
  simp [ha, li a fun q => ha _ ▸ kill _ ⟨_, rfl⟩]

theorem ker_le (onto : Surjective θ) {I} (pow : (ker J.ρ).comap θ ^ k ≤ I)
    (span : ∀ φ, IsDer (J.ρ.comp θ) φ → (∀ f ∈ I ⊓ ker θ, φ f = 0) → ∃ a : τ → K, ∀ q, φ (X q) = ∑ t, a t * J.d t (θ (X q))) : ker θ ≤ I := by
  obtain ⟨e, he⟩ : ∃ e : MvPolynomial τ K →ₐ[K] MvPolynomial ξ K, θ.comp e = J.μ :=
    ⟨aeval fun t => surjInv onto (J.μ (X t)), algHom_ext fun t => by simp [surjInv_eq]⟩
  replace he f : θ (e f) = J.μ f := congr($he f)
  let p := Ideal.Quotient.mkₐ K (I ⊓ ker θ)
  have le : (ker J.ρ).comap θ ^ k ≤ I ⊓ ker θ := le_inf pow ((Ideal.le_comap_pow θ k).trans (Ideal.comap_mono J.nil.le))
  have mem f (h : f ∈ I ⊓ ker θ) : f ∈ (p.comp e).range.comap p := ⟨0, (map_zero _).trans (Ideal.Quotient.eq_zero_iff_mem.2 h).symm⟩
  intro f hf
  obtain ⟨g, hg⟩ := mem_of_der (ρ := J.ρ.comp θ) (k := k) _ (fun f h => mem f (le h)) (fun φ h kill f => by
    obtain ⟨a, ha⟩ := span φ h fun f h => kill f (mem f h)
    have zero t : a t = 0 := by simpa [J.eq_sum θ h ha, he, J.dual] using kill (e (X t)) ⟨_, rfl⟩
    simp [J.eq_sum θ h ha, zero]) f
  have sub : e g - f ∈ I ⊓ ker θ := Ideal.Quotient.eq.1 hg
  have : g ∈ idealOfVars τ K ^ k := J.ker_eq.le ((he g).symm.trans (((ker θ).sub_mem_iff_left hf).1 sub.2))
  have vars : idealOfVars τ K = ((ker J.ρ).comap θ).comap e := by ext; simp [J.vars, he]
  exact (I.sub_mem_iff_right (pow (Ideal.le_comap_pow e k (vars ▸ this)))).1 sub.1

end Free
end PCurvatureTheory.Monodromy.Versal
