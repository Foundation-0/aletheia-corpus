import Ising.Shared.Theta.HasseDerivatives.Definitions

/-!
# Stage AP, part 2: Frobenius systems are algebraic and separable (tex 3148-3225)

Lemma `mod:lem-frobenius-algebraic` of `manuscript/cubic_ising_ams.tex`: if
`f ∈ F₂((z))^d` satisfies `f = M f^{[2]}` with `M ∈ M_d(F₂(z))` (componentwise squaring), then
every `f_i` is algebraic over `K = F₂(z)` and `K(f_1, …, f_d)/K` is finite separable.

The proof is the paper's, carried out over an arbitrary field `k` of characteristic two and an
arbitrary field extension `L` of `k` (the generic form is reused over an algebraic closure in
`CubAPGalois.lean`, as the paper says "the separability argument applies verbatim over `K̄`").

* Algebraicity (`cubAP_frob_isAlgebraic`): `V = span_k {f_i}` is contained in the span of the
  squares of a basis of `V`, which has dimension at most `dim V`; hence `V` is closed under
  squaring, the `r + 1` elements `f_i, f_i², …, f_i^{2^r}` of `V` are dependent, and
  `Σ a_k T^{2^k}` is a nonzero annihilating polynomial.
* Separability: for algebraic `α`, the minimal polynomial is `Q(T^{2^a})` with `Q` separable
  (`Irreducible.hasSeparableContraction`), so `α^{2^a}` is separable
  (`cubAP_exists_isSeparable_pow`); iterating `f = M f^{[2]}` gives
  `f_i ∈ k(f_1^{2^a}, …, f_d^{2^a})` (`cubAP_frob_mem_adjoin_pow`), a separable extension.

Final statement: `cubAP_lem_frobenius_algebraic` (I81) for `F₂((z)) = LaurentSeries (ZMod 2)`
over `RatFunc (ZMod 2)` (algebra structure `hasseObsLaurentAlgebra 2`).
-/

set_option autoImplicit false

namespace Ising3D

open Polynomial
open scoped Matrix

section Generic

/-- A field extension of a field of characteristic two has characteristic two. -/
theorem cubAP_charP_two (k L : Type*) [Field k] [Field L] [Algebra k L] [CharP k 2] :
    CharP L 2 :=
  charP_of_injective_algebraMap (algebraMap k L).injective 2

variable {k L : Type*} [Field k] [Field L] [Algebra k L] [CharP k 2]

/-- In characteristic two, the square of an element of the `k`-span of a family `v` lies in the
`k`-span of the squares `v_l²`. -/
theorem cubAP_sq_mem_span_sq {κ : Type*} (v : κ → L) {g : L}
    (hg : g ∈ Submodule.span k (Set.range v)) :
    g ^ 2 ∈ Submodule.span k (Set.range fun l ↦ v l ^ 2) := by
  have := cubAP_charP_two k L
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    exact Submodule.subset_span ⟨l, rfl⟩
  | zero => simp
  | add x y _ _ hx hy =>
    rw [add_pow_char]
    exact add_mem hx hy
  | smul a x _ hx =>
    rw [_root_.smul_pow]
    exact Submodule.smul_mem _ _ hx

omit [CharP k 2] in
/-- The `i`-th row of a Frobenius system: `f_i = Σ_j M_{ij} f_j²`. -/
theorem cubAP_frob_row {ι : Type*} [Fintype ι] {M : Matrix ι ι k} {f : ι → L}
    (hf : f = M.map (algebraMap k L) *ᵥ f ^ 2) (i : ι) :
    f i = ∑ j, algebraMap k L (M i j) * f j ^ 2 := by
  conv_lhs => rw [hf]
  simp [Matrix.mulVec, dotProduct]

/-- **Algebraicity** (Lemma `mod:lem-frobenius-algebraic`, first part): every coordinate of a
solution of `f = M f^{[2]}`, `M ∈ M_ι(k)`, in a field extension `L` of a field `k` of
characteristic two is algebraic over `k`. -/
theorem cubAP_frob_isAlgebraic {ι : Type*} [Fintype ι] (M : Matrix ι ι k) (f : ι → L)
    (hf : f = M.map (algebraMap k L) *ᵥ f ^ 2) (i : ι) : IsAlgebraic k (f i) := by
  have := cubAP_charP_two k L
  set V : Submodule k L := Submodule.span k (Set.range f) with hV
  have : FiniteDimensional k V := FiniteDimensional.span_of_finite k (Set.finite_range f)
  set r := Module.finrank k V with hr
  let b := Module.finBasis k V
  let w : Fin r → L := fun l ↦ (b l : L)
  have hVw : V = Submodule.span k (Set.range w) := by
    have h1 : Submodule.map V.subtype (Submodule.span k (Set.range b)) =
        Submodule.span k (Set.range w) := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [← h1, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  set W : Submodule k L := Submodule.span k (Set.range fun l ↦ w l ^ 2) with hW
  have hsq : ∀ g ∈ V, g ^ 2 ∈ W := fun g hg ↦ cubAP_sq_mem_span_sq w (hVw ▸ hg)
  have hVW : V ≤ W := by
    rw [hV, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [cubAP_frob_row hf j]
    refine Submodule.sum_mem _ fun l _ ↦ ?_
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (hsq _ (Submodule.subset_span ⟨l, rfl⟩))
  have : FiniteDimensional k W := FiniteDimensional.span_of_finite k (Set.finite_range _)
  have hWr : Module.finrank k W ≤ r := (finrank_range_le_card _).trans (by simp)
  have hVeqW : V = W := Submodule.eq_of_le_of_finrank_le hVW hWr
  have hclosed : ∀ g ∈ V, g ^ 2 ∈ V := fun g hg ↦ hVeqW ▸ hsq g hg
  have hpow : ∀ m : ℕ, f i ^ 2 ^ m ∈ V := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero, pow_one]
      exact Submodule.subset_span (Set.mem_range_self i)
    | succ m ih =>
      rw [pow_succ, pow_mul]
      exact hclosed _ ih
  let v : Fin (r + 1) → V := fun m ↦ ⟨f i ^ 2 ^ (m : ℕ), hpow m⟩
  have hnli : ¬ LinearIndependent k v := fun h ↦ by
    have := h.fintype_card_le_finrank
    simp [hr] at this
  obtain ⟨g, hg, m₀, hm₀⟩ := Fintype.not_linearIndependent_iff.mp hnli
  refine ⟨∑ m : Fin (r + 1), C (g m) * X ^ 2 ^ (m : ℕ), ?_, ?_⟩
  · intro h0
    have hc := congrArg (fun P : k[X] ↦ P.coeff (2 ^ (m₀ : ℕ))) h0
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at hc
    rw [Finset.sum_eq_single m₀] at hc
    · simp at hc
      exact hm₀ hc
    · intro m _ hm
      have hne : 2 ^ (m₀ : ℕ) ≠ 2 ^ (m : ℕ) := by
        intro h
        exact hm (Fin.ext (Nat.pow_right_injective le_rfl h).symm)
      simp only [hne, ↓reduceIte, mul_zero]
    · simp
  · have h1 := congrArg Subtype.val hg
    simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero, v] at h1
    simp only [map_sum, map_mul, aeval_C, map_pow, aeval_X]
    rw [← h1]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Algebra.smul_def]

/-- For an algebraic element `α` of an extension of a field of characteristic two, some power
`α^{2^a}` is separable: the minimal polynomial is `Q(T^{2^a})` with `Q` separable. -/
theorem cubAP_exists_isSeparable_pow {x : L} (hx : IsAlgebraic k x) :
    ∃ m : ℕ, IsSeparable k (x ^ 2 ^ m) := by
  obtain ⟨g, hgsep, m, hgm⟩ := (minpoly.irreducible hx.isIntegral).hasSeparableContraction 2
  refine ⟨m, ?_⟩
  have hroot : aeval (x ^ 2 ^ m) g = 0 := by
    rw [← expand_aeval, hgm, minpoly.aeval]
  exact hgsep.of_dvd (minpoly.dvd k _ hroot)

/-- **Iterated Frobenius system** (equation `mod:eq-frobenius-iterate`, field form): for every
`a`, each coordinate of a solution of `f = M f^{[2]}` lies in `k(f_1^{2^a}, …, f_d^{2^a})`. -/
theorem cubAP_frob_mem_adjoin_pow {ι : Type*} [Fintype ι] (M : Matrix ι ι k) (f : ι → L)
    (hf : f = M.map (algebraMap k L) *ᵥ f ^ 2) (a : ℕ) (i : ι) :
    f i ∈ IntermediateField.adjoin k (Set.range fun j ↦ f j ^ 2 ^ a) := by
  have := cubAP_charP_two k L
  induction a generalizing i with
  | zero =>
    have h1 : f i = f i ^ 2 ^ 0 := by rw [pow_zero, pow_one]
    rw [h1]
    exact IntermediateField.subset_adjoin k (Set.range fun j ↦ f j ^ 2 ^ 0)
      (Set.mem_range_self i)
  | succ a ih =>
    refine (IntermediateField.adjoin_le_iff.mpr ?_) (ih i)
    rintro _ ⟨j, rfl⟩
    show f j ^ 2 ^ a ∈ _
    rw [cubAP_frob_row hf j, sum_pow_char_pow]
    refine IntermediateField.sum_mem _ fun l _ ↦ ?_
    rw [mul_pow, ← pow_mul, ← pow_succ']
    exact mul_mem (pow_mem (IntermediateField.algebraMap_mem _ _) _)
      (IntermediateField.subset_adjoin k (Set.range fun j ↦ f j ^ 2 ^ (a + 1))
        (Set.mem_range_self l))

/-- **Separability** (Lemma `mod:lem-frobenius-algebraic`, second part): every coordinate of a
solution of `f = M f^{[2]}` is separable over `k`. -/
theorem cubAP_frob_isSeparable {ι : Type*} [Fintype ι] (M : Matrix ι ι k) (f : ι → L)
    (hf : f = M.map (algebraMap k L) *ᵥ f ^ 2) (i : ι) : IsSeparable k (f i) := by
  classical
  have halg := cubAP_frob_isAlgebraic M f hf
  choose m hm using fun j ↦ cubAP_exists_isSeparable_pow (halg j)
  set a := Finset.univ.sup m with ha
  set E := IntermediateField.adjoin k (Set.range fun j ↦ f j ^ 2 ^ m j) with hE
  have hEsep : Algebra.IsSeparable k E := by
    rw [hE, IntermediateField.isSeparable_adjoin_iff_isSeparable]
    rintro _ ⟨j, rfl⟩
    exact hm j
  have hle : IntermediateField.adjoin k (Set.range fun j ↦ f j ^ 2 ^ a) ≤ E := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    have hj : m j ≤ a := Finset.le_sup (Finset.mem_univ j)
    have h2 : f j ^ 2 ^ a = (f j ^ 2 ^ m j) ^ 2 ^ (a - m j) := by
      rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hj]
    show f j ^ 2 ^ a ∈ E
    rw [h2]
    exact pow_mem (IntermediateField.subset_adjoin k (Set.range fun j ↦ f j ^ 2 ^ m j)
      (Set.mem_range_self j)) _
  have hfi : f i ∈ E := hle (cubAP_frob_mem_adjoin_pow M f hf a i)
  have hs := Algebra.IsSeparable.isSeparable k (⟨f i, hfi⟩ : E)
  rwa [IsSeparable, IntermediateField.minpoly_eq] at hs

/-- **Lemma `mod:lem-frobenius-algebraic`, generic form**: the coordinates of a solution of
`f = M f^{[2]}` generate a finite separable extension of `k`. -/
theorem cubAP_frob_adjoin {ι : Type*} [Fintype ι] (M : Matrix ι ι k) (f : ι → L)
    (hf : f = M.map (algebraMap k L) *ᵥ f ^ 2) :
    FiniteDimensional k (IntermediateField.adjoin k (Set.range f)) ∧
      Algebra.IsSeparable k (IntermediateField.adjoin k (Set.range f)) := by
  refine ⟨?_, ?_⟩
  · refine IntermediateField.finiteDimensional_adjoin ?_
    rintro _ ⟨i, rfl⟩
    exact (cubAP_frob_isAlgebraic M f hf i).isIntegral
  · rw [IntermediateField.isSeparable_adjoin_iff_isSeparable]
    rintro _ ⟨i, rfl⟩
    exact cubAP_frob_isSeparable M f hf i

omit [CharP k 2] in
/-- A `k`-algebra homomorphism maps solutions of `f = M f^{[2]}` to solutions. -/
theorem cubAP_frob_map {ι : Type*} [Fintype ι] {L' : Type*} [CommRing L'] [Algebra k L']
    {A : Type*} [CommRing A] [Algebra k A] (φ : A →ₐ[k] L') (M : Matrix ι ι k) (f : ι → A)
    (hf : f = M.map (algebraMap k A) *ᵥ f ^ 2) :
    (fun i ↦ φ (f i)) = M.map (algebraMap k L') *ᵥ (fun i ↦ φ (f i)) ^ 2 := by
  funext i
  have h := congrArg φ (congrFun hf i)
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.pow_apply, map_sum, map_mul,
    map_pow, AlgHom.commutes] at h
  simpa [Matrix.mulVec, dotProduct] using h

omit [CharP k 2] in
/-- An injective `k`-algebra homomorphism reflects solutions of `f = M f^{[2]}`. -/
theorem cubAP_frob_of_map {ι : Type*} [Fintype ι] {L' : Type*} [CommRing L'] [Algebra k L']
    {A : Type*} [CommRing A] [Algebra k A] (φ : A →ₐ[k] L') (hφ : Function.Injective φ)
    (M : Matrix ι ι k) (f : ι → A)
    (hf : (fun i ↦ φ (f i)) = M.map (algebraMap k L') *ᵥ (fun i ↦ φ (f i)) ^ 2) :
    f = M.map (algebraMap k A) *ᵥ f ^ 2 := by
  funext i
  apply hφ
  have h := congrFun hf i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.pow_apply] at h
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.pow_apply, map_sum, map_mul,
    map_pow, AlgHom.commutes]
  exact h

end Generic

/-! ## Final statement -/

/-- **Lemma `mod:lem-frobenius-algebraic` (I81, tex 3148-3225).** Let `M ∈ M_d(K)`,
`K = F₂(z)`, and let `f = (f_1, …, f_d) ∈ F₂((z))^d` satisfy `f = M f^{[2]}` (equation
`mod:eq-general-frobenius`, componentwise squaring). Then every `f_i` is algebraic over `K`, and
`K(f_1, …, f_d)/K` is a finite separable extension. (The paper assumes `d ≥ 1`; the statement
holds for `d = 0` as well, so that hypothesis is omitted.) -/
theorem cubAP_lem_frobenius_algebraic (d : ℕ) (M : Matrix (Fin d) (Fin d) (RatFunc (ZMod 2)))
    (f : Fin d → LaurentSeries (ZMod 2))
    (hf : f = M.map (algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))) *ᵥ f ^ 2) :
    (∀ i, IsAlgebraic (RatFunc (ZMod 2)) (f i)) ∧
    FiniteDimensional (RatFunc (ZMod 2))
      (IntermediateField.adjoin (RatFunc (ZMod 2)) (Set.range f)) ∧
    Algebra.IsSeparable (RatFunc (ZMod 2))
      (IntermediateField.adjoin (RatFunc (ZMod 2)) (Set.range f)) :=
  ⟨cubAP_frob_isAlgebraic M f hf, cubAP_frob_adjoin M f hf⟩

end Ising3D
