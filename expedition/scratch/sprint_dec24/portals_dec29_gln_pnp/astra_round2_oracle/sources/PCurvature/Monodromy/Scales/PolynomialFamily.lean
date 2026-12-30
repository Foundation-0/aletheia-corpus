import PCurvature.Hull.Use.Combo
import PCurvature.Hull.Use.Field
import PCurvature.Monodromy.Scales.Defs
import Mathlib.Algebra.MvPolynomial.Funext

noncomputable section
namespace PCurvatureTheory.Monodromy.Scales
open Hull Real MvPolynomial
open Filter hiding map
variable {F ξ : Type} [Field F] [NumberField F] (ι : F →+* ℂ) (𝒰 : Ultrafilter ℕ) [top : Fact ((𝒰 : Filter ℕ) ≤ atTop)] {d ν : ℕ}

abbrev Mat (d ν : ℕ) (K : Type) [CommRing K] := Matrix (Fin ν) (Fin ν) (MvPolynomial (Fin d) K)

def term (N : ℕ) : smallRing F top.1 →+* ℂ := ι.comp ((Pi.evalRingHom (fun _ => F) N).comp (Subring.subtype _))

def const : F →+* FN ι 𝒰 := (FN.mk ι).comp ((Pi.constRingHom ℕ F).codRestrict _ (Small.const top.1))

variable {ι 𝒰}

theorem term_eq {a b : smallRing F top.1} (h : FN.mk ι a = FN.mk ι b) : ∀ᶠ N in 𝒰, term ι 𝒰 N a = term ι 𝒰 N b :=
  ((mk_toModerate_eq ι).1 (congrArg Subtype.val h)).mono fun _ => congrArg ι

theorem matrix_eq {a b : Mat d ν (smallRing F top.1)} (h : (map (FN.mk ι)).mapMatrix a = (map (FN.mk ι)).mapMatrix b) :
    ∀ᶠ N in 𝒰, (map (term ι 𝒰 N)).mapMatrix a = (map (term ι 𝒰 N)).mapMatrix b := by
  simp only [← Matrix.ext_iff, eventually_all, RingHom.mapMatrix_apply, Matrix.map_apply, MvPolynomial.ext_iff, coeff_map] at h ⊢
  intro i j
  filter_upwards [(a i j - b i j).support.eventually_all.2 fun α _ => term_eq (h i j α)] with N h α
  by_contra ne
  exact ne (h α (by simpa [sub_eq_zero] using mt (congrArg _) ne))

open scoped IsMulCommutative in
theorem exists_algHom {A : Type} [Ring A] [Algebra ℂ A] (m : ξ → A) (h : ∀ s t, m s * m t = m t * m s) :
    ∃ ζ : MvPolynomial ξ ℂ →ₐ[ℂ] A, ∀ s, ζ (X s) = m s := by
  have := Algebra.isMulCommutative_adjoin ℂ (s := .range m) (by rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ _; exact h s t)
  exact ⟨(Algebra.adjoin ℂ (.range m)).val.comp (aeval fun s => ⟨m s, Algebra.subset_adjoin ⟨s, rfl⟩⟩), by simp⟩

theorem combo_of_ker {X T : Type} [Fintype X] (v : T → X → smallRing F top.1) (q : X → smallRing F top.1)
    (h : ∀ a : X → FN ι 𝒰, (∀ t, ∑ x, a x * FN.mk ι (v t x) = 0) → ∑ x, a x * FN.mk ι (q x) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in 𝒰, ∀ S, (∀ t, term ι 𝒰 N ∘ v t ∈ S) → Combo S (exp (ε * N)) (term ι 𝒰 N ∘ q) := by
  classical
  have mem : FN.mk ι ∘ q ∈ Submodule.span (FN ι 𝒰) (.range (FN.mk ι ∘ v ·)) := by
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff ..).1 fun f hf => ?_
    obtain ⟨a, rfl⟩ := (dotProductEquiv _ X).surjective f
    exact h a fun t => (Submodule.mem_dualAnnihilator _).1 hf _ (Submodule.subset_span ⟨t, rfl⟩)
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 mem
  choose γ hγ using fun t => FN.mk_surjective (c t)
  have eq (x) : FN.mk ι (∑ t ∈ c.support, γ t * v t x) = FN.mk ι (q x) := by simpa [Finsupp.sum, hγ] using congr($hc x)
  filter_upwards [eventually_all.2 fun x => term_eq (eq x), c.support.eventually_all.2 fun t _ => Small.norm_le top.1 (γ t).2 ι (half_pos hε),
    const_le_exp 𝒰 c.support.card (half_pos hε)] with N eq le card S hS
  convert (Combo.sum c.support fun t _ => (Combo.mem (hS t)).smul (term ι 𝒰 N (γ t))).mono ?_ using 1
  · ext x; simp [← eq]
  · simp only [mul_one]
    refine (Finset.sum_le_card_nsmul _ _ _ le).trans ?_
    grw [nsmul_eq_mul, card, ← exp_add, ← add_mul, add_halves]

theorem exists_degree [Fintype ξ] (ζ : MvPolynomial ξ (FN ι 𝒰) →ₐ[FN ι 𝒰] Mat d ν (FN ι 𝒰)) : ∃ B : ℕ,
    ∀ {X Λ : Type} [Fintype X] [Fintype Λ] (p : X → MvPolynomial ξ F) (rel : Finset (MvPolynomial ξ F)) (Q : Λ → X → smallRing F top.1),
    (∀ h ∈ rel, ζ (map (const ι 𝒰) h) = 0) →
    (∀ a : X → FN ι 𝒰, ζ (∑ x, a x • map (const ι 𝒰) (p x)) = 0 → ∀ l, ∑ x, a x * FN.mk ι (Q l x) = 0) → ∀ ε > 0,
    ∀ᶠ N : ℕ in 𝒰, FromFamily (fun x => map ι (p x)) (map ι '' rel) d ν B (exp (ε * N)) fun l x => ι ((Q l x).1 N) := by
  let cl : Mat d ν (smallRing F top.1) →+* Mat d ν (FN ι 𝒰) := (map (FN.mk ι)).mapMatrix
  let e N : Mat d ν (smallRing F top.1) →+* Mat d ν ℂ := (map (term ι 𝒰 N)).mapMatrix
  have onto : Function.Surjective cl := (map_surjective _ FN.mk_surjective).comp_left.comp_left
  choose Z hZ using fun f => onto (ζ (map (const ι 𝒰) f))
  obtain ⟨B, hB⟩ := Finite.exists_le fun q : ξ × Fin ν × Fin ν => (Z (X q.1) q.2.1 q.2.2).totalDegree
  have comm (s t) : ∀ᶠ N in 𝒰, e N (Z (X s) * Z (X t)) = e N (Z (X t) * Z (X s)) :=
    matrix_eq (show cl _ = cl _ by rw [map_mul, map_mul, hZ, hZ, ← map_mul, mul_comm, map_mul])
  have : Nonempty (MvPolynomial ξ ℂ →ₐ[ℂ] Mat d ν ℂ) := ⟨(Algebra.ofId ℂ _).comp (aeval 0)⟩
  obtain ⟨ζ', gen⟩ := ((eventually_all.2 fun s => eventually_all.2 (comm s)).mono fun N h =>
    exists_algHom (fun s => e N (Z (X s))) (by simpa only [map_mul] using h)).choice
  have lift (f) : ∀ᶠ N in 𝒰, ζ' N (map ι f) = e N (Z f) := by
    induction f using MvPolynomial.induction_on with
    | C a =>
      filter_upwards [matrix_eq (show cl (algebraMap (smallRing F top.1) _ ⟨_, Small.const top.1 a⟩) = cl (Z (C a)) by
        rw [hZ]; simp [cl, Matrix.algebraMap_eq_diagonal]; intro; rfl)] with N h
      exact .trans (by simp [Matrix.algebraMap_eq_diagonal, term]) h
    | add f g hf hg =>
      filter_upwards [hf, hg, matrix_eq (show cl (Z f + Z g) = cl (Z (f + g)) by simp only [map_add, hZ])] with N hf hg h
      simpa only [map_add, hf, hg] using h
    | mul_X f s hf =>
      filter_upwards [hf, gen, matrix_eq (show cl (Z f * Z (X s)) = cl (Z (f * X s)) by simp only [map_mul, hZ])] with N hf hg h
      simpa only [map_mul, map_X, hf, hg] using h
  refine ⟨B, fun p rel Q hrel hQ ε hε => ?_⟩
  let pt (n : ℕ) : smallRing F top.1 := ⟨_, Small.const top.1 (n : F)⁻¹⟩
  have combo (l) := combo_of_ker (ι := ι) (fun (t : (Fin d → ℕ) × Fin ν × Fin ν) x => eval (pt ∘ t.1) (Z (p x) t.2.1 t.2.2)) (Q l) (fun a h => by
    refine hQ a (Matrix.ext fun i j => funext_set (fun _ => .range (FN.mk ι ∘ pt))
      (fun _ => Set.infinite_range_of_injective ((const ι 𝒰).injective.comp (inv_injective.comp Nat.cast_injective))) fun t ht => ?_) l
    choose n hn using fun s => ht s trivial
    obtain rfl : FN.mk ι ∘ pt ∘ n = t := funext hn
    simpa [← hZ, cl, Matrix.sum_apply, eval₂_comp] using h (n, i, j)) hε
  filter_upwards [gen, eventually_all.2 fun x => lift (p x), eventually_all.2 combo,
    rel.eventually_all.2 fun f h => (lift f).and (matrix_eq (show cl (Z f) = cl 0 by rw [hZ, hrel f h, map_zero])),
    eventually_all.2 fun q : ξ × Fin ν × Fin ν => (Z (X q.1) q.2.1 q.2.2).support.eventually_all.2 fun α _ =>
      Small.norm_le top.1 ((Z (X q.1) q.2.1 q.2.2).coeff α).2 ι hε] with N gen hp combo hrel le
  refine ⟨ζ' N, Set.forall_mem_image.2 fun f h => by rw [(hrel f h).1, (hrel f h).2, map_zero], fun s i j => ?_, fun l => combo l _ fun (n, i, j) => ?_⟩
  · rw [gen]
    refine ⟨(Finset.sup_mono (support_map_subset ..)).trans (hB (s, i, j)), fun α => ?_⟩
    simp only [e, RingHom.mapMatrix_apply, Matrix.map_apply, coeff_map]
    by_cases h : α ∈ (Z (X s) i j).support
    · exact le (s, i, j) α h
    · simp [notMem_support_iff.1 h, exp_nonneg]
  · refine ⟨term ι 𝒰 N ∘ pt ∘ n, (pi_norm_le_iff_of_nonneg zero_le_one).2 fun s => by simp [term, pt, Nat.cast_inv_le_one], i, j, funext fun x => ?_⟩
    simp [hp, e, eval₂_comp]

end PCurvatureTheory.Monodromy.Scales
