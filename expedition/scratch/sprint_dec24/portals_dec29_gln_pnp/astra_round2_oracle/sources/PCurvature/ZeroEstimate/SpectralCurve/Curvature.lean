import PCurvature.ZeroEstimate.Basic
import Mathlib.Data.Nat.Choose.Dvd

namespace PCurvatureTheory.Zero.Spectral
open Polynomial Finset
variable {κ R ι : Type*} [CommRing κ] [CommRing R] [Algebra κ R] [Fintype ι] [DecidableEq ι]

theorem iterate_prime {M : Type*} [AddCommGroup M] [Module R M] (δ : R → R) (D : M →+ M) (h : ∀ f x, D (f • x) = δ f • x + f • D x)
    {p : ℕ} (hp : p.Prime) (p0 : (p : R) = 0) (f : R) (x : M) : D^[p] (f • x) = δ^[p] f • x + f • D^[p] x := by
  have key (n : ℕ) : D^[n] (f • x) = ∑ i ∈ range (n + 1), n.choose i • (δ^[i] f • D^[n - i] x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_choose_succ_nsmul fun i j => δ^[i] f • D^[j] x, Function.iterate_succ_apply', ih, map_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [Nat.succ_sub (mem_range_succ_iff.1 hi), map_nsmul, h, Function.iterate_succ_apply', Function.iterate_succ_apply', smul_add, add_comm]
  rw [key, sum_range_succ, sum_eq_single_of_mem 0 (mem_range.2 hp.pos)]
  · simp [add_comm]
  · intro i hi i0
    obtain ⟨c, hc⟩ := hp.dvd_choose_self i0 (mem_range.1 hi)
    simp [← Nat.cast_smul_eq_nsmul R, hc, p0]

noncomputable def nablaHom (q : R[X]) (A : Matrix ι ι R[X]) : Matrix ι ι R[X] →+ Matrix ι ι R[X] :=
  .mk' (nabla q A) fun g h => by simp only [nabla, Matrix.map_add _ (map_add derivative), smul_add, add_mul]; abel

theorem nabla_smul (q : R[X]) (A : Matrix ι ι R[X]) (f : R[X]) (h : Matrix ι ι R[X]) :
    nabla q A (f • h) = (q * derivative f) • h + f • nabla q A h := by
  ext a b : 1
  simp [nabla]
  ring

variable (q : κ[X]) (A : Matrix ι ι R[X])
local notation "∇" => nabla (Polynomial.map (algebraMap κ R) q) A

theorem exists_curvature {p : ℕ} (hp : p.Prime) (p0 : (p : R) = 0) :
    ∃ (φ : κ[X]) (ψ : Matrix ι ι R[X]), ∀ h, h * ψ = ∇^[p] h - φ.map (algebraMap κ R) • ∇ h := by
  let δ : R[X] →+ R[X] := .mk' (fun f => q.map (algebraMap κ R) * derivative f) (by simp [mul_add])
  have hδ (f) : δ f = q.map (algebraMap κ R) * derivative f := rfl
  have p1 : (p : R[X]) = 0 := by rw [← C_eq_natCast, p0, C_0]
  have mul := iterate_prime δ δ (fun f g => by simp [hδ]; ring) hp p1
  obtain ⟨φ, hφ⟩ : ∃ φ : κ[X], ∀ f, δ^[p] f = φ.map (algebraMap κ R) * δ f := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    have semi : Function.Semiconj (Polynomial.map (algebraMap κ R)) (fun f => q * derivative f) δ := fun f => by simp [hδ]
    refine ⟨derivative ((fun f => q * derivative f)^[k] X), fun f => ?_⟩
    induction f using Polynomial.induction_on with
    | C a => simp [hδ]
    | add f g hf hg => rw [iterate_map_add, hf, hg, map_add, mul_add]
    | monomial n a ih =>
      rw [pow_succ, ← mul_assoc, ← smul_eq_mul _ X, mul, ih, ← derivative_map, semi.iterate_right k, Function.iterate_succ_apply']
      simp only [hδ, smul_eq_mul, map_X, derivative_mul (g := X), derivative_X]
      ring
  let Ψ : Matrix ι ι R[X] →ₗ[R[X]] Matrix ι ι R[X] :=
    { toFun h := (nablaHom (q.map (algebraMap κ R)) A)^[p] h - φ.map (algebraMap κ R) • nablaHom (q.map (algebraMap κ R)) A h
      map_add' g h := by rw [iterate_map_add, map_add, smul_add]; abel
      map_smul' f h := by
        have leibniz (f : R[X]) (h) : nablaHom (q.map (algebraMap κ R)) A (f • h) = δ f • h + f • nablaHom (q.map (algebraMap κ R)) A h := nabla_smul _ A f h
        rw [iterate_prime δ _ leibniz hp p1, leibniz, hφ, RingHom.id_apply]
        module }
  refine ⟨φ, Ψ 1, fun h => show _ = Ψ h from ?_⟩
  induction h using Matrix.induction_on' with
  | h_zero => simp
  | h_add g h hg hh => rw [add_mul, hg, hh, map_add]
  | h_std_basis a b f =>
    have comm : Function.Commute (Matrix.single a b (1 : R[X]) * ·) ∇ := fun h => by
      simp only [nabla, mul_add, mul_assoc, Matrix.mul_smul]
      congr 2
      ext i j : 1
      by_cases hi : i = a <;> simp [hi]
    have one : Matrix.single a b (1 : R[X]) * Ψ 1 = Ψ (Matrix.single a b 1 * 1) := by
      change _ * (∇^[p] 1 - _ • ∇ 1) = ∇^[p] _ - _ • ∇ _
      rw [← comm.iterate_right p 1, ← comm 1, mul_sub, Matrix.mul_smul]
    rw [show Matrix.single a b f = f • Matrix.single a b 1 by simp, map_smul, Matrix.smul_mul, one, mul_one]

noncomputable def lower (G : Matrix ι ι R[X]) (k : ℕ) : AddSubgroup (Matrix ι ι R[X]) :=
  .closure {h | ∃ (f : κ[X]), ∃ i < k, h = f.map (algebraMap κ R) • ∇^[i] G}

variable {q A} {G h : Matrix ι ι R[X]} {i k : ℕ}

theorem lower_le {M : Type*} [AddCommGroup M] (F : Matrix ι ι R[X] →+ M) (N : AddSubgroup M) (hh : h ∈ lower q A G k)
    (gen : ∀ f : κ[X], ∀ i < k, F (f.map (algebraMap κ R) • ∇^[i] G) ∈ N) : F h ∈ N :=
  (AddSubgroup.closure_le (N.comap F)).2 (by rintro _ ⟨f, i, hi, rfl⟩; exact gen f i hi) hh

theorem smul_iterate_mem (f : κ[X]) (hi : i < k) : f.map (algebraMap κ R) • ∇^[i] G ∈ lower q A G k := AddSubgroup.subset_closure ⟨f, i, hi, rfl⟩

theorem iterate_mem (hi : i < k) : ∇^[i] G ∈ lower q A G k := by simpa using smul_iterate_mem (q := q) (A := A) (G := G) 1 hi

theorem smul_mem_lower (f : κ[X]) (hh : h ∈ lower q A G i) (le : i ≤ k) : f.map (algebraMap κ R) • h ∈ lower q A G k :=
  lower_le (DistribSMul.toAddMonoidHom _ (f.map (algebraMap κ R))) _ hh fun g j hj => by
    simpa [mul_smul] using smul_iterate_mem (q := q) (A := A) (G := G) (f * g) (hj.trans_le le)

theorem nabla_mem_lower (hh : h ∈ lower q A G k) (j : ℕ) : ∇^[j] h ∈ lower q A G (k + j) := by
  induction j with
  | zero => exact hh
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    refine lower_le (nablaHom _ A) _ ih fun f i hi => ?_
    change ∇ _ ∈ _
    rw [nabla_smul, derivative_map, ← Polynomial.map_mul, ← Function.iterate_succ_apply' ∇]
    exact add_mem (smul_iterate_mem _ (by omega)) (smul_iterate_mem _ (by omega))

variable (q A) in
theorem exists_powers {p : ℕ} (hp : p.Prime) (p0 : (p : R) = 0) : ∃ ψ : Matrix ι ι R[X], ∀ G k, G * ψ ^ k - ∇^[p * k] G ∈ lower q A G (p * k) := by
  obtain ⟨φ, ψ, hψ⟩ := exists_curvature q A hp p0
  refine ⟨ψ, fun G k => ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have two := hp.two_le
    have := sub_mem (nabla_mem_lower ih p) (add_mem (smul_mem_lower φ (nabla_mem_lower ih 1) (by omega)) (smul_iterate_mem (i := p * k + 1) φ (by omega)))
    have sub (j g h) : ∇^[j] (g - h) = ∇^[j] g - ∇^[j] h := iterate_map_sub (nablaHom _ A) j g h
    rw [sub, sub, ← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm 1, add_comm p] at this
    rw [pow_succ, ← mul_assoc, hψ, mul_add_one]
    convert this using 1
    simp only [Function.iterate_one]
    module

theorem mem_lower_succ (hh : h - ∇^[k] G ∈ lower q A G k) : h ∈ lower q A G (k + 1) := by
  simpa using add_mem (smul_mem_lower 1 hh k.le_succ) (iterate_mem k.lt_succ_self)

theorem exists_sum (hh : h ∈ lower q A G k) : ∃ c : Fin k → κ[X], ∑ i, (c i).map (algebraMap κ R) • ∇^[i] G = h :=
  lower_le (.id _) (AddMonoidHom.mk' (fun c : Fin k → κ[X] => ∑ i, (c i).map (algebraMap κ R) • ∇^[i] G) (by simp [add_smul, sum_add_distrib])).range hh
    fun f i hi => ⟨Pi.single ⟨i, hi⟩ f, by simp [Pi.single_apply, apply_ite (Polynomial.map _)]⟩

end PCurvatureTheory.Zero.Spectral
