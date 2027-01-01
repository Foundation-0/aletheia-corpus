import Ising.PaperII.Automata.TransitionSystems.StateSys

/-!
# Explicit operations on finite transition systems

Stage AL, part 5: the constructions in the proof of Lemma `mod:lem-kernel-operations`
(`manuscript/cubic_ising_ams.tex`, tex 2466-2475), on the level of explicit transition systems.

* `cubAL_combSys sys Φ`: the Cartesian product of a family of systems, acting on every component
  by the same digit vector, with output `Φ` of the component outputs (finite sums, products and
  output maps); `cubAL_combSys_gen`, `cubAL_combSys_padInv`, `cubAL_combSys_card`.
* `cubAL_pairSys sys₁ sys₂ Φ`: the same for two systems (with different output types).
* `cubAL_projSys π sys`: ignored coordinates (a system on `ℕ^{d'}` read on `ℕ^d` through
  `π : Fin d' → Fin d`); `cubAL_projSys_gen`, `cubAL_projSys_padInv`.
* `cubAL_mapSys φ sys`: a map of the output set.
* `cubAL_kernel_ncard_comb_le`: the kernel of a finite combination has at most
  `∏_j |K₂(f_j)|` elements.
* `cubAL_kernel_ncard_residue_le`: a function of the residues of its indices modulo `2^a` has a
  binary kernel with at most `(a + 1) (2^a)^d` elements; with `cubAL_kernelSys` this is an
  explicit finite system with a proved cardinality bound.
-/

set_option autoImplicit false

namespace Ising3D

universe u v w

/-- The product of a family of transition systems: every component reads the same digit vector,
and the output is `Φ` of the component outputs (proof of Lemma `mod:lem-kernel-operations`,
tex 2468-2471). -/
def cubAL_combSys {d : ℕ} {ι : Type w} {S : ι → Type u} {R : ι → Type v} {R' : Type*}
    (sys : ∀ j, cubAL_StateSys d (S j) (R j)) (Φ : (∀ j, R j) → R') :
    cubAL_StateSys d (∀ j, S j) R' where
  trans ε s j := (sys j).trans ε (s j)
  out s := Φ fun j ↦ (sys j).out (s j)

/-- The product system runs componentwise. -/
theorem cubAL_combSys_run {d : ℕ} {ι : Type w} {S : ι → Type u} {R : ι → Type v} {R' : Type*}
    (sys : ∀ j, cubAL_StateSys d (S j) (R j)) (Φ : (∀ j, R j) → R') (ℓ : ℕ) (n : Fin d → ℕ)
    (s : ∀ j, S j) :
    cubAL_run (cubAL_combSys sys Φ).trans ℓ n s = fun j ↦ cubAL_run (sys j).trans ℓ n (s j) := by
  induction ℓ generalizing n s with
  | zero => rfl
  | succ ℓ ih =>
    rw [cubAL_run, ih]
    rfl

/-- If the component systems started at `s j` produce `f j`, then the product system started at
`s` produces `n ↦ Φ (fun j ↦ f j n)`. -/
theorem cubAL_combSys_gen {d : ℕ} {ι : Type w} {S : ι → Type u} {R : ι → Type v} {R' : Type*}
    (sys : ∀ j, cubAL_StateSys d (S j) (R j)) (Φ : (∀ j, R j) → R') (s : ∀ j, S j)
    (f : ∀ j, (Fin d → ℕ) → R j) (hf : ∀ j, cubAL_Gen (sys j) (s j) (f j)) :
    cubAL_Gen (cubAL_combSys sys Φ) s (fun n ↦ Φ fun j ↦ f j n) := by
  intro ℓ n hn
  rw [cubAL_combSys_run]
  exact congrArg Φ (funext fun j ↦ hf j ℓ n hn)

/-- The product of padding-invariant systems is padding-invariant. -/
theorem cubAL_combSys_padInv {d : ℕ} {ι : Type w} {S : ι → Type u} {R : ι → Type v}
    {R' : Type*} (sys : ∀ j, cubAL_StateSys d (S j) (R j)) (Φ : (∀ j, R j) → R')
    (h : ∀ j, cubAL_PadInv (sys j)) : cubAL_PadInv (cubAL_combSys sys Φ) := by
  intro s
  exact congrArg Φ (funext fun j ↦ h j (s j))

/-- The product state set has `∏_j |S_j|` elements. -/
theorem cubAL_combSys_card {ι : Type w} [Fintype ι] {S : ι → Type u} :
    Nat.card (∀ j, S j) = ∏ j, Nat.card (S j) :=
  Nat.card_pi

/-- The product of two transition systems with output `Φ` of the two outputs. -/
def cubAL_pairSys {d : ℕ} {S₁ S₂ R₁ R₂ R' : Type*} (sys₁ : cubAL_StateSys d S₁ R₁)
    (sys₂ : cubAL_StateSys d S₂ R₂) (Φ : R₁ → R₂ → R') : cubAL_StateSys d (S₁ × S₂) R' where
  trans ε s := (sys₁.trans ε s.1, sys₂.trans ε s.2)
  out s := Φ (sys₁.out s.1) (sys₂.out s.2)

/-- The pair system runs componentwise. -/
theorem cubAL_pairSys_run {d : ℕ} {S₁ S₂ R₁ R₂ R' : Type*} (sys₁ : cubAL_StateSys d S₁ R₁)
    (sys₂ : cubAL_StateSys d S₂ R₂) (Φ : R₁ → R₂ → R') (ℓ : ℕ) (n : Fin d → ℕ) (s : S₁ × S₂) :
    cubAL_run (cubAL_pairSys sys₁ sys₂ Φ).trans ℓ n s =
      (cubAL_run sys₁.trans ℓ n s.1, cubAL_run sys₂.trans ℓ n s.2) := by
  induction ℓ generalizing n s with
  | zero => rfl
  | succ ℓ ih =>
    rw [cubAL_run, ih]
    rfl

/-- The pair system produces `n ↦ Φ (f₁ n) (f₂ n)`. -/
theorem cubAL_pairSys_gen {d : ℕ} {S₁ S₂ R₁ R₂ R' : Type*} (sys₁ : cubAL_StateSys d S₁ R₁)
    (sys₂ : cubAL_StateSys d S₂ R₂) (Φ : R₁ → R₂ → R') (s₁ : S₁) (s₂ : S₂)
    {f₁ : (Fin d → ℕ) → R₁} {f₂ : (Fin d → ℕ) → R₂} (h₁ : cubAL_Gen sys₁ s₁ f₁)
    (h₂ : cubAL_Gen sys₂ s₂ f₂) :
    cubAL_Gen (cubAL_pairSys sys₁ sys₂ Φ) (s₁, s₂) (fun n ↦ Φ (f₁ n) (f₂ n)) := by
  intro ℓ n hn
  rw [cubAL_pairSys_run]
  exact congrArg₂ Φ (h₁ ℓ n hn) (h₂ ℓ n hn)

/-- The product of two padding-invariant systems is padding-invariant. -/
theorem cubAL_pairSys_padInv {d : ℕ} {S₁ S₂ R₁ R₂ R' : Type*} (sys₁ : cubAL_StateSys d S₁ R₁)
    (sys₂ : cubAL_StateSys d S₂ R₂) (Φ : R₁ → R₂ → R') (h₁ : cubAL_PadInv sys₁)
    (h₂ : cubAL_PadInv sys₂) : cubAL_PadInv (cubAL_pairSys sys₁ sys₂ Φ) := by
  intro s
  exact congrArg₂ Φ (h₁ s.1) (h₂ s.2)

/-- A system on `ℕ^{d'}` read on `ℕ^d` through `π : Fin d' → Fin d`: the digit vector `ε` acts
as `ε ∘ π` (ignored coordinates leave the transitions unchanged). -/
def cubAL_projSys {d d' : ℕ} {S : Type u} {R : Type v} (π : Fin d' → Fin d)
    (sys : cubAL_StateSys d' S R) : cubAL_StateSys d S R where
  trans ε := sys.trans fun j ↦ ε (π j)
  out := sys.out

/-- Running the projected system on `n` is running the system on `n ∘ π`. -/
theorem cubAL_projSys_run {d d' : ℕ} {S : Type u} {R : Type v} (π : Fin d' → Fin d)
    (sys : cubAL_StateSys d' S R) (ℓ : ℕ) (n : Fin d → ℕ) (s : S) :
    cubAL_run (cubAL_projSys π sys).trans ℓ n s =
      cubAL_run sys.trans ℓ (fun j ↦ n (π j)) s := by
  induction ℓ generalizing n s with
  | zero => rfl
  | succ ℓ ih =>
    rw [cubAL_run, ih, cubAL_run]
    rfl

/-- If `sys` started at `s` produces `g`, the projected system produces `n ↦ g (n ∘ π)`. -/
theorem cubAL_projSys_gen {d d' : ℕ} {S : Type u} {R : Type v} (π : Fin d' → Fin d)
    (sys : cubAL_StateSys d' S R) (s : S) {g : (Fin d' → ℕ) → R} (hg : cubAL_Gen sys s g) :
    cubAL_Gen (cubAL_projSys π sys) s (fun n ↦ g fun j ↦ n (π j)) := by
  intro ℓ n hn
  rw [cubAL_projSys_run]
  exact hg ℓ _ fun j ↦ hn (π j)

/-- Projection preserves padding invariance. -/
theorem cubAL_projSys_padInv {d d' : ℕ} {S : Type u} {R : Type v} (π : Fin d' → Fin d)
    (sys : cubAL_StateSys d' S R) (h : cubAL_PadInv sys) :
    cubAL_PadInv (cubAL_projSys π sys) :=
  fun s ↦ h s

/-- A map `φ` of the output set. -/
def cubAL_mapSys {d : ℕ} {S : Type u} {R : Type v} {R' : Type*} (φ : R → R')
    (sys : cubAL_StateSys d S R) : cubAL_StateSys d S R' where
  trans := sys.trans
  out s := φ (sys.out s)

/-- The output-mapped system produces `φ ∘ f`. -/
theorem cubAL_mapSys_gen {d : ℕ} {S : Type u} {R : Type v} {R' : Type*} (φ : R → R')
    (sys : cubAL_StateSys d S R) (s : S) {f : (Fin d → ℕ) → R} (hf : cubAL_Gen sys s f) :
    cubAL_Gen (cubAL_mapSys φ sys) s (fun n ↦ φ (f n)) :=
  fun ℓ n hn ↦ congrArg φ (hf ℓ n hn)

/-- Mapping the output preserves padding invariance. -/
theorem cubAL_mapSys_padInv {d : ℕ} {S : Type u} {R : Type v} {R' : Type*} (φ : R → R')
    (sys : cubAL_StateSys d S R) (h : cubAL_PadInv sys) : cubAL_PadInv (cubAL_mapSys φ sys) :=
  fun s ↦ congrArg φ (h s)

/-- The binary kernel of a finite combination `n ↦ Φ (fun j ↦ f_j n)` has at most
`∏_j |K₂(f_j)|` elements. -/
theorem cubAL_kernel_ncard_comb_le {d : ℕ} {ι : Type w} [Fintype ι] {R : Type v} {R' : Type*}
    (f : ι → (Fin d → ℕ) → R) (Φ : (ι → R) → R') (hf : ∀ j, cubAL_IsAuto (f j)) :
    (cubAL_kernel fun n ↦ Φ fun j ↦ f j n).ncard ≤ ∏ j, (cubAL_kernel (f j)).ncard := by
  have : ∀ j, Finite (cubAL_kernel (f j)) := fun j ↦ (hf j).to_subtype
  have h := cubAL_kernel_ncard_le (cubAL_combSys (fun j ↦ cubAL_kernelSys (f j)) Φ)
    (fun j ↦ ⟨f j, cubAL_self_mem_kernel (f j)⟩)
    (cubAL_combSys_gen _ Φ _ f fun j ↦ cubAL_kernelSys_gen (f j) _)
  rw [cubAL_combSys_card] at h
  simpa [Nat.card_coe_set_eq] using h

/-- A function of the residues of its indices modulo `2^a` has a binary kernel with at most
`(a + 1) (2^a)^d` elements (the kernel elements are `n ↦ f(2^e n + r)` with `e ≤ a`). -/
theorem cubAL_kernel_ncard_residue_le {d : ℕ} {R : Type*} (a : ℕ) (f : (Fin d → ℕ) → R)
    (hf : ∀ n m : Fin d → ℕ, (∀ i, n i % 2 ^ a = m i % 2 ^ a) → f n = f m) :
    (cubAL_kernel f).ncard ≤ (a + 1) * (2 ^ a) ^ d := by
  have hsub : cubAL_kernel f ⊆ Set.range fun x : Fin (a + 1) × (Fin d → Fin (2 ^ a)) ↦
      fun n ↦ f (fun i ↦ 2 ^ (x.1 : ℕ) * n i + (x.2 i : ℕ)) :=
    cubAL_kernel_subset_residue a f hf
  refine (Set.ncard_le_ncard hsub (Set.finite_range _)).trans ?_
  rw [← Set.image_univ]
  refine (Set.ncard_image_le Set.finite_univ).trans (le_of_eq ?_)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

end Ising3D
