module
public import AbcConjecture.NumberFields.Vojta.Cover.Statement
public import AbcConjecture.Preliminaries.WittJets.Carry

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Cover
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

section laws
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {η S : Type} [CommRing S] [Algebra K S]
  (x : η → WittVector p S)

theorem jetSpan_mono : Monotone (jetSpan p K n x) := fun _ _ hab =>
  Submodule.map_mono fun _ hQ => mem_dLe.2 fun d hd => (mem_dLe.1 hQ d hd).trans hab

theorem algebraMap_mem_jetSpan (c : K) : algebraMap K S c ∈ jetSpan p K n x 0 := by
  classical
  refine ⟨C c, mem_dLe.2 fun d hd => ?_, ?_⟩
  · rw [mem_support_iff, coeff_C] at hd
    split_ifs at hd with h
    · subst h
      simp [deg]
    · exact absurd rfl hd
  · simp

theorem one_mem_jetSpan : (1 : S) ∈ jetSpan p K n x 0 := by
  simpa using algebraMap_mem_jetSpan p K n x 1

theorem mul_mem_jetSpan {a b : ℝ} {y z : S} (hy : y ∈ jetSpan p K n x a) (hz : z ∈ jetSpan p K n x b) :
    y * z ∈ jetSpan p K n x (a + b) := by
  obtain ⟨Q, hQ, rfl⟩ := hy
  obtain ⟨R, hR, rfl⟩ := hz
  exact ⟨Q * R, dLe_mul hQ hR, by simp⟩

theorem pow_mem_jetSpan {a : ℝ} {y : S} (hy : y ∈ jetSpan p K n x a) (e : ℕ) :
    y ^ e ∈ jetSpan p K n x (e * a) := by
  induction e with
  | zero => simpa using one_mem_jetSpan p K n x
  | succ e ih =>
    have h := mul_mem_jetSpan p K n x ih hy
    rw [pow_succ]
    convert h using 2
    push_cast
    ring

theorem aeval_mem_jetSpan {σ : Type} (g : σ → S) (u : σ → ℝ) (hg : ∀ v, g v ∈ jetSpan p K n x (u v))
    (P : MvPolynomial σ K) {k : ℝ} (hP : ∀ d ∈ P.support, Finsupp.weight u d ≤ k) :
    aeval g P ∈ jetSpan p K n x k := by
  classical
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (jetSpan_mono p K n x (hP d hd) ?_)
  have ht : ∀ t : Finset σ, ∏ i ∈ t, g i ^ d i ∈ jetSpan p K n x (∑ i ∈ t, (d i : ℝ) * u i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using one_mem_jetSpan p K n x
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact mul_mem_jetSpan p K n x (pow_mem_jetSpan p K n x (hg i) _) ih
  simpa [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul] using ht d.support

omit [Algebra K S] in
theorem X_mem_dLe (v : Var fun _ : η => n) : (X v : O K fun _ : η => n) ∈ weightedDegreeLE p (fun _ : η => n) K 1 (dv p v) :=
  mem_dLe.2 fun d hd => by
    rw [support_X, Finset.mem_singleton] at hd
    subst hd
    simp [deg, Finsupp.weight_single]

theorem inSpan_generator (l : η) : InSpan p K n x 1 (x l) := fun j hj => by
  rw [one_mul]
  exact ⟨X ⟨(l, j), hj⟩, X_mem_dLe p K n ⟨(l, j), hj⟩, aeval_X _ _⟩

theorem inSpan_intCast (m : ℤ) : InSpan p K n x 0 (m : WittVector p S) := fun j _ => by
  rw [← map_intCast (WittVector.map (p := p) (algebraMap K S)) m, WittVector.map_coeff, zero_mul, zero_div]
  exact algebraMap_mem_jetSpan p K n x _

def spanFil : WittJetsTheory.Fil S where
  F z := (jetSpan p K n x ((z : ℝ) / (p : ℝ) ^ (n - 1))).toAddSubgroup
  one := by simpa using one_mem_jetSpan p K n x
  mul := fun ha hb => by
    have h := mul_mem_jetSpan p K n x ha hb
    rwa [← add_div, ← Int.cast_add] at h

theorem inSpan_iff_inFiltration {c : ℕ} {a : WittVector p S} (hn : 0 < n) :
    InSpan p K n x c a ↔ WittJetsTheory.ComponentsInFiltration (spanFil p K n x) (c : ℤ) (n - 1) a := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have key : ∀ j : ℕ, (c : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n =
      (((c : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) / (p : ℝ) ^ (n - 1) := by
    intro j
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    push_cast
    rw [div_eq_div_iff (pow_ne_zero _ hp) (pow_ne_zero _ hp)]
    ring
  constructor
  · intro h j hj
    have h' := h j (by omega)
    rw [key] at h'
    exact h'
  · intro h j hj
    rw [key]
    exact h j (by omega)

end laws

theorem spanLaws : SpanLaws := by
  intro p _ K _ _ n η S _ _ x
  refine ⟨jetSpan_mono p K n x, one_mem_jetSpan p K n x, fun a b y z => mul_mem_jetSpan p K n x,
    inSpan_generator p K n x, inSpan_intCast p K n x, fun c a b ha hb => ?_, fun c c' a b ha hb => ?_,
    fun η' y c k hy => ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    · have ha' := (inSpan_iff_inFiltration p K n x hn).1 ha
      have hb' := (inSpan_iff_inFiltration p K n x hn).1 hb
      exact ⟨(inSpan_iff_inFiltration p K n x hn).2 (ha'.add hb'), (inSpan_iff_inFiltration p K n x hn).2 ha'.neg⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact fun j hj => absurd hj (Nat.not_lt_zero _)
    · have ha' := (inSpan_iff_inFiltration p K n x hn).1 ha
      have hb' := (inSpan_iff_inFiltration p K n x hn).1 hb
      exact (inSpan_iff_inFiltration p K n x hn).2 ((ha'.mul hb').of_eq (Nat.cast_add c c').symm)
  · rintro _ ⟨Q, hQ, rfl⟩
    rw [AlgHom.toLinearMap_apply]
    refine aeval_mem_jetSpan p K n x (fun v : Var fun _ : η' => n => (y v.1.1).coeff v.1.2)
      (fun v => c * dv p v) (fun v => ?_) Q fun d hd => ?_
    · have h := hy v.1.1 v.1.2 v.2
      rw [mul_div_assoc] at h
      exact h
    · have hw : Finsupp.weight (fun v : Var fun _ : η' => n => (c : ℝ) * dv p v) d = c * deg p 1 d := by
        rw [deg, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp only [nsmul_eq_mul, Pi.one_apply, one_mul]
        ring
      rw [hw]
      exact mul_le_mul_of_nonneg_left (mem_dLe.1 hQ d hd) (Nat.cast_nonneg c)

end AbcNumberFields.V.Cover
