import Ising.Shared.Foundations.Prelude

/-!
# Binary sections and binary kernels of coefficient arrays

Stage AL, part 1: `manuscript/cubic_ising_ams.tex`, Definition `mod:def-kernel`
(tex 2427-2446) and Lemma `mod:lem-kernel-operations` (tex 2459-2475).

An array is a function `f : ℕ^d → R`, written `(Fin d → ℕ) → R`; a digit vector is
`ε : Fin d → Fin 2`, standing for `ε ∈ {0,1}^d`.

* `cubAL_section ε f` is the binary section `(Λ_ε f)(n) = f(2n + ε)`.
* `cubAL_kernel f` is the binary kernel
  `K₂(f) = {n ↦ f(2^e n + r) : e ∈ ℕ, r ∈ {0, …, 2^e - 1}^d}`.
* `cubAL_IsAuto f` says that `f` is `2`-automatic, that is `K₂(f)` is finite.
* `cubAL_coeffArray F` is the coefficient array of a multivariate power series `F`, and
  `cubAL_seriesSection ε F` is the coefficient section `Λ_ε F(X) = ∑ f(2n + ε) X^n`; the bridge
  is `cubAL_coeffArray_seriesSection`.

Closure properties (Lemma `mod:lem-kernel-operations`):
* `cubAL_isAuto_comb`: if finitely many arrays `f_j` (`j` in a finite type) are automatic, then so
  is `n ↦ Φ (fun j ↦ f_j n)` for every map `Φ`; this covers finite sums
  (`cubAL_isAuto_finset_sum`), finite products (`cubAL_isAuto_finset_prod`) and maps of the
  output set (`cubAL_isAuto_comp`);
* `cubAL_isAuto_proj`: coordinate projections `n ↦ g (n ∘ π)`;
* `cubAL_isAuto_of_residue`: a function of the residues of its indices modulo `2^a` is automatic.

Sequences (`d = 1`): `cubAL_ofSeq f` views `f : ℕ → R` as an array on `ℕ^1`, and
`cubAL_isAuto_ofSeq_iff` identifies its kernel with `{n ↦ f(2^e n + r) : 0 ≤ r < 2^e}`.

The paper takes the output ring `R` finite; none of these statements needs that hypothesis.
-/

set_option autoImplicit false

namespace Ising3D

/-- The binary section of an array: for a digit vector `ε ∈ {0,1}^d`,
`(Λ_ε f)(n) = f(2n + ε)` (paper, Definition `mod:def-kernel`, tex 2430-2434). -/
def cubAL_section {d : ℕ} {R : Type*} (ε : Fin d → Fin 2) (f : (Fin d → ℕ) → R) :
    (Fin d → ℕ) → R :=
  fun n ↦ f (fun i ↦ 2 * n i + (ε i : ℕ))

/-- The binary kernel of an array `f : ℕ^d → R`:
`K₂(f) = {n ↦ f(2^e n + r) : e ∈ ℕ, r ∈ {0, …, 2^e - 1}^d}`
(paper, Definition `mod:def-kernel`, tex 2435-2440). -/
def cubAL_kernel {d : ℕ} {R : Type*} (f : (Fin d → ℕ) → R) : Set ((Fin d → ℕ) → R) :=
  {g | ∃ e : ℕ, ∃ r : Fin d → ℕ, (∀ i, r i < 2 ^ e) ∧ g = fun n ↦ f (fun i ↦ 2 ^ e * n i + r i)}

/-- An array is `2`-automatic when its binary kernel is finite
(paper, Definition `mod:def-kernel`, tex 2441). -/
def cubAL_IsAuto {d : ℕ} {R : Type*} (f : (Fin d → ℕ) → R) : Prop :=
  (cubAL_kernel f).Finite

/-- The coefficient array `n ↦ [X^n] F` of a multivariate power series in the variables
`X_0, …, X_{d-1}`. -/
noncomputable def cubAL_coeffArray {d : ℕ} {R : Type*} [Semiring R] (F : MvPowerSeries (Fin d) R) :
    (Fin d → ℕ) → R :=
  fun n ↦ MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm n) F

/-- The coefficient section of a power series `F(X) = ∑ f(n) X^n`:
`Λ_ε F(X) = ∑_n f(2n + ε) X^n` (paper, Definition `mod:def-kernel`, tex 2442-2445). -/
noncomputable def cubAL_seriesSection {d : ℕ} {R : Type*} [Semiring R] (ε : Fin d → Fin 2)
    (F : MvPowerSeries (Fin d) R) : MvPowerSeries (Fin d) R :=
  fun m ↦ cubAL_section ε (cubAL_coeffArray F) (Finsupp.equivFunOnFinite m)

/-- The coefficient array of the coefficient section is the binary section of the coefficient
array. -/
theorem cubAL_coeffArray_seriesSection {d : ℕ} {R : Type*} [Semiring R] (ε : Fin d → Fin 2)
    (F : MvPowerSeries (Fin d) R) :
    cubAL_coeffArray (cubAL_seriesSection ε F) = cubAL_section ε (cubAL_coeffArray F) := by
  funext n
  simp only [cubAL_coeffArray, cubAL_seriesSection, MvPowerSeries.coeff_apply,
    Equiv.apply_symm_apply]

/-- A coefficient of the coefficient section, in terms of the coefficient array. -/
theorem cubAL_coeff_seriesSection {d : ℕ} {R : Type*} [Semiring R] (ε : Fin d → Fin 2)
    (F : MvPowerSeries (Fin d) R) (m : Fin d →₀ ℕ) :
    MvPowerSeries.coeff m (cubAL_seriesSection ε F) =
      cubAL_coeffArray F (fun i ↦ 2 * m i + (ε i : ℕ)) := by
  rfl

/-- Two power series with the same coefficient array are equal. -/
theorem cubAL_coeffArray_injective {d : ℕ} {R : Type*} [Semiring R] :
    Function.Injective (cubAL_coeffArray (d := d) (R := R)) := by
  intro F G h
  ext m
  have := congrFun h (Finsupp.equivFunOnFinite m)
  simpa [cubAL_coeffArray] using this

/-- Every array belongs to its own binary kernel (`e = 0`, `r = 0`). -/
theorem cubAL_self_mem_kernel {d : ℕ} {R : Type*} (f : (Fin d → ℕ) → R) :
    f ∈ cubAL_kernel f := by
  refine ⟨0, fun _ ↦ 0, fun _ ↦ by simp, ?_⟩
  funext n
  simp

/-- The binary kernel is closed under the binary sections `Λ_ε`. -/
theorem cubAL_section_mem_kernel {d : ℕ} {R : Type*} {f g : (Fin d → ℕ) → R}
    (ε : Fin d → Fin 2) (hg : g ∈ cubAL_kernel f) : cubAL_section ε g ∈ cubAL_kernel f := by
  obtain ⟨e, r, hr, rfl⟩ := hg
  refine ⟨e + 1, fun i ↦ 2 ^ e * (ε i : ℕ) + r i, fun i ↦ ?_, ?_⟩
  · have h1 : (ε i : ℕ) ≤ 1 := Nat.lt_succ_iff.mp (ε i).isLt
    have h2 := hr i
    rw [pow_succ]
    nlinarith
  · funext n
    simp only [cubAL_section]
    congr 1
    funext i
    rw [pow_succ]
    ring

/-- The binary kernel of a kernel element is contained in the binary kernel. -/
theorem cubAL_kernel_subset {d : ℕ} {R : Type*} {f g : (Fin d → ℕ) → R}
    (hg : g ∈ cubAL_kernel f) : cubAL_kernel g ⊆ cubAL_kernel f := by
  obtain ⟨e, r, hr, rfl⟩ := hg
  rintro h ⟨e', r', hr', rfl⟩
  refine ⟨e + e', fun i ↦ 2 ^ e * r' i + r i, fun i ↦ ?_, ?_⟩
  · have h1 := hr i
    have h2 := hr' i
    have h3 : 2 ^ e * r' i + r i < 2 ^ e * (r' i + 1) := by nlinarith
    calc 2 ^ e * r' i + r i < 2 ^ e * (r' i + 1) := h3
      _ ≤ 2 ^ e * 2 ^ e' := Nat.mul_le_mul_left _ h2
      _ = 2 ^ (e + e') := (pow_add _ _ _).symm
  · funext n
    simp only
    congr 1
    funext i
    rw [pow_add]
    ring

/-- A kernel element of an automatic array is automatic. -/
theorem cubAL_isAuto_of_mem_kernel {d : ℕ} {R : Type*} {f g : (Fin d → ℕ) → R}
    (hf : cubAL_IsAuto f) (hg : g ∈ cubAL_kernel f) : cubAL_IsAuto g :=
  hf.subset (cubAL_kernel_subset hg)

/-- Finite combinations: if the arrays `f_j`, `j` in a finite type `ι`, are `2`-automatic, then
so is `n ↦ Φ (fun j ↦ f_j n)` for every map `Φ : (ι → R) → R'`
(paper, Lemma `mod:lem-kernel-operations`, proof, tex 2468-2471: the same digit vector acts on every
component). -/
theorem cubAL_isAuto_comb {d : ℕ} {ι R R' : Type*} [Finite ι] (f : ι → (Fin d → ℕ) → R)
    (Φ : (ι → R) → R') (hf : ∀ j, cubAL_IsAuto (f j)) :
    cubAL_IsAuto (fun n ↦ Φ (fun j ↦ f j n)) := by
  have hpi : (Set.univ.pi fun j ↦ cubAL_kernel (f j)).Finite := Set.Finite.pi hf
  refine (hpi.image fun g n ↦ Φ (fun j ↦ g j n)).subset ?_
  rintro k ⟨e, r, hr, rfl⟩
  refine ⟨fun j n ↦ f j (fun i ↦ 2 ^ e * n i + r i), ?_, rfl⟩
  intro j _
  exact ⟨e, r, hr, rfl⟩

/-- Maps of the output set: if `f` is `2`-automatic, so is `φ ∘ f`. -/
theorem cubAL_isAuto_comp {d : ℕ} {R R' : Type*} (φ : R → R') {f : (Fin d → ℕ) → R}
    (hf : cubAL_IsAuto f) : cubAL_IsAuto (fun n ↦ φ (f n)) :=
  cubAL_isAuto_comb (ι := Unit) (fun _ ↦ f) (fun x ↦ φ (x ())) (fun _ ↦ hf)

/-- Two automatic arrays combine to an automatic array under any binary operation. -/
theorem cubAL_isAuto_map₂ {d : ℕ} {R₁ R₂ R' : Type*} (φ : R₁ → R₂ → R')
    {f : (Fin d → ℕ) → R₁} {g : (Fin d → ℕ) → R₂} (hf : cubAL_IsAuto f)
    (hg : cubAL_IsAuto g) : cubAL_IsAuto (fun n ↦ φ (f n) (g n)) := by
  have hpr : (cubAL_kernel f ×ˢ cubAL_kernel g).Finite := hf.prod hg
  refine (hpr.image fun x n ↦ φ (x.1 n) (x.2 n)).subset ?_
  rintro k ⟨e, r, hr, rfl⟩
  exact ⟨(fun n ↦ f (fun i ↦ 2 ^ e * n i + r i), fun n ↦ g (fun i ↦ 2 ^ e * n i + r i)),
    ⟨⟨e, r, hr, rfl⟩, ⟨e, r, hr, rfl⟩⟩, rfl⟩

/-- Constant arrays are `2`-automatic. -/
theorem cubAL_isAuto_const {d : ℕ} {R : Type*} (c : R) :
    cubAL_IsAuto (fun _ : Fin d → ℕ ↦ c) := by
  refine (Set.finite_singleton (fun _ : Fin d → ℕ ↦ c)).subset ?_
  rintro k ⟨e, r, _, rfl⟩
  rfl

/-- Finite sums of `2`-automatic arrays are `2`-automatic. -/
theorem cubAL_isAuto_finset_sum {d : ℕ} {ι R : Type*} [AddCommMonoid R] (s : Finset ι)
    (f : ι → (Fin d → ℕ) → R) (hf : ∀ j ∈ s, cubAL_IsAuto (f j)) :
    cubAL_IsAuto (∑ j ∈ s, f j) := by
  have h := cubAL_isAuto_comb (ι := s) (fun j ↦ f j) (fun x ↦ ∑ j : s, x j)
    (fun j ↦ hf j j.2)
  convert h using 1
  funext n
  rw [Finset.sum_apply, ← Finset.sum_coe_sort s]

/-- Finite products of `2`-automatic arrays are `2`-automatic. -/
theorem cubAL_isAuto_finset_prod {d : ℕ} {ι R : Type*} [CommMonoid R] (s : Finset ι)
    (f : ι → (Fin d → ℕ) → R) (hf : ∀ j ∈ s, cubAL_IsAuto (f j)) :
    cubAL_IsAuto (∏ j ∈ s, f j) := by
  have h := cubAL_isAuto_comb (ι := s) (fun j ↦ f j) (fun x ↦ ∏ j : s, x j)
    (fun j ↦ hf j j.2)
  convert h using 1
  funext n
  rw [Finset.prod_apply, ← Finset.prod_coe_sort s]

/-- Coordinate projections: if `g : ℕ^{d'} → R` is `2`-automatic and `π : Fin d' → Fin d`, then
`n ↦ g (n ∘ π)` on `ℕ^d` is `2`-automatic (ignored coordinates do not affect the kernel). -/
theorem cubAL_isAuto_proj {d d' : ℕ} {R : Type*} (π : Fin d' → Fin d)
    {g : (Fin d' → ℕ) → R} (hg : cubAL_IsAuto g) :
    cubAL_IsAuto (fun n : Fin d → ℕ ↦ g (fun j ↦ n (π j))) := by
  refine (hg.image fun h (n : Fin d → ℕ) ↦ h (fun j ↦ n (π j))).subset ?_
  rintro k ⟨e, r, hr, rfl⟩
  exact ⟨fun n ↦ g (fun j ↦ 2 ^ e * n j + r (π j)), ⟨e, fun j ↦ r (π j), fun j ↦ hr _, rfl⟩,
    rfl⟩

/-- If `f(n)` depends only on the residues of the indices modulo `2^a`, then every kernel element
is `n ↦ f(2^e n + r)` with `e ≤ a` and `r ∈ {0, …, 2^a - 1}^d`. -/
theorem cubAL_kernel_subset_residue {d : ℕ} {R : Type*} (a : ℕ) (f : (Fin d → ℕ) → R)
    (hf : ∀ n m : Fin d → ℕ, (∀ i, n i % 2 ^ a = m i % 2 ^ a) → f n = f m) :
    cubAL_kernel f ⊆ Set.range fun x : Fin (a + 1) × (Fin d → Fin (2 ^ a)) ↦
      fun n ↦ f (fun i ↦ 2 ^ (x.1 : ℕ) * n i + (x.2 i : ℕ)) := by
  rintro k ⟨e, r, hr, rfl⟩
  by_cases hea : e ≤ a
  · refine ⟨(⟨e, Nat.lt_succ_of_le hea⟩, fun i ↦ ⟨r i, ?_⟩), rfl⟩
    exact lt_of_lt_of_le (hr i) (Nat.pow_le_pow_right (by norm_num) hea)
  · push Not at hea
    refine ⟨(⟨a, Nat.lt_succ_self a⟩, fun i ↦ ⟨r i % 2 ^ a, Nat.mod_lt _ (by positivity)⟩), ?_⟩
    funext n
    apply hf
    intro i
    have hdvd : 2 ^ a ∣ 2 ^ e := pow_dvd_pow 2 hea.le
    obtain ⟨c, hc⟩ := hdvd
    simp only
    rw [hc, mul_assoc, Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_mod]

/-- Residue-periodic arrays are `2`-automatic: if `f(n)` depends only on the residues of the
indices `n_i` modulo `2^a`, then `f` has a finite binary kernel
(paper, Lemma `mod:lem-kernel-operations`, tex 2463-2465). -/
theorem cubAL_isAuto_of_residue {d : ℕ} {R : Type*} (a : ℕ) (f : (Fin d → ℕ) → R)
    (hf : ∀ n m : Fin d → ℕ, (∀ i, n i % 2 ^ a = m i % 2 ^ a) → f n = f m) :
    cubAL_IsAuto f :=
  (Set.finite_range _).subset (cubAL_kernel_subset_residue a f hf)

/-! ### Sequences (`d = 1`) -/

/-- A sequence `f : ℕ → R` viewed as an array on `ℕ^1`. -/
def cubAL_ofSeq {R : Type*} (f : ℕ → R) : (Fin 1 → ℕ) → R :=
  fun n ↦ f (n 0)

/-- The binary kernel of a sequence: `{n ↦ f(2^e n + r) : e ∈ ℕ, 0 ≤ r < 2^e}`. -/
def cubAL_seqKernel {R : Type*} (f : ℕ → R) : Set (ℕ → R) :=
  {g | ∃ e : ℕ, ∃ r : ℕ, r < 2 ^ e ∧ g = fun n ↦ f (2 ^ e * n + r)}

/-- Viewing sequences as arrays on `ℕ^1` is injective. -/
theorem cubAL_ofSeq_injective {R : Type*} : Function.Injective (cubAL_ofSeq (R := R)) := by
  intro g g' h
  funext m
  exact congrFun h fun _ ↦ m

/-- The binary kernel of a sequence, viewed on `ℕ^1`, is the image of its sequence kernel. -/
theorem cubAL_kernel_ofSeq {R : Type*} (f : ℕ → R) :
    cubAL_kernel (cubAL_ofSeq f) = cubAL_ofSeq '' cubAL_seqKernel f := by
  ext k
  constructor
  · rintro ⟨e, r, hr, rfl⟩
    exact ⟨fun m ↦ f (2 ^ e * m + r 0), ⟨e, r 0, hr 0, rfl⟩, rfl⟩
  · rintro ⟨g, ⟨e, r, hr, rfl⟩, rfl⟩
    exact ⟨e, fun _ ↦ r, fun _ ↦ hr, rfl⟩

/-- A sequence is `2`-automatic (as an array on `ℕ^1`) if and only if its sequence kernel
`{n ↦ f(2^e n + r) : 0 ≤ r < 2^e}` is finite. -/
theorem cubAL_isAuto_ofSeq_iff {R : Type*} (f : ℕ → R) :
    cubAL_IsAuto (cubAL_ofSeq f) ↔ (cubAL_seqKernel f).Finite := by
  rw [cubAL_IsAuto, cubAL_kernel_ofSeq]
  exact Set.finite_image_iff cubAL_ofSeq_injective.injOn

end Ising3D
