import Ising.PaperII.Automata.Frobenius.Frobenius

/-!
# Stage AP, part 3: the solution space of a Frobenius system and its Galois group
(tex 3227-3359, clauses (1)-(3))

Theorem `mod:galois` of `manuscript/cubic_ising_ams.tex`. For `M ∈ M_d(K)`, `K = F₂(z)`, and an
algebraic closure `K̄` of `K`, let `S_M = {x ∈ K̄^d : x = M x^{[2]}}` (`cubAP_SolSet`) and let
`N_M` be the field generated over `K` by all coordinates of all elements of `S_M`
(`cubAP_NM`). Then
1. `S_M` is a finite `F₂`-vector space of dimension `r ≤ d` (`|S_M| = 2^r`);
2. for `x ∈ S_M`, `K(x)/K` is separable of degree `≤ 2^r ≤ 2^d`;
3. `N_M/K` is finite Galois, `Gal(N_M/K)` acts faithfully and `F₂`-linearly on `S_M`
   (`cubAP_galRep`), the matrices of this action in an `F₂`-basis give an injective
   homomorphism `Gal(N_M/K) → GL_r(F₂)` (`cubAP_galMatrix`), `[N_M : K] ≤ ∏_{i<r} (2^r - 2^i)`,
   and `N_M = K` when `r = 0`.

Everything is proved for an arbitrary field `k` of characteristic two in place of `F₂(z)` and an
arbitrary finite index type `ι` in place of `{1, …, d}`; the `F₂`-vector space structure of
`K̄` is any `Module (ZMod 2) K̄` instance (such a structure is unique:
`ZMod.instSubsingletonModule`). Clause (1) holds in every field extension of `k`, clause (2) in
every algebraically closed one.

For clause (4) (stage AQ) the file also provides `cubAP_embed_mem_SolSet` and
`cubAP_embed_mem_NM`: a `k`-embedding into `K̄` of a field containing the coordinates of a
solution (for example in `F₂((z))`) maps the solution into `S_M` and its coordinates into
`N_M`.

Final statement: `cubAP_thm_galois` (I82, clauses (1)-(3)).
-/

set_option autoImplicit false

namespace Ising3D

open scoped Matrix

section Galois

/-- Componentwise squaring of vectors over a field of characteristic two is additive. -/
theorem cubAP_sq_add_vec (k Kbar : Type*) [Field k] [CharP k 2] [Field Kbar] [Algebra k Kbar]
    {ι : Type*} (x y : ι → Kbar) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have := cubAP_charP_two k Kbar
  funext i
  simp only [Pi.pow_apply, Pi.add_apply]
  exact add_pow_char (x i) (y i) 2

/-- Squaring a `K̄`-linear combination: `(Σ c_u u)^{[2]} = Σ c_u² u^{[2]}`. -/
theorem cubAP_sq_sum_smul (k Kbar : Type*) [Field k] [CharP k 2] [Field Kbar] [Algebra k Kbar]
    {ι κ : Type*} (s : Finset κ) (c : κ → Kbar) (u : κ → ι → Kbar) :
    (∑ j ∈ s, c j • u j) ^ 2 = ∑ j ∈ s, c j ^ 2 • u j ^ 2 := by
  have := cubAP_charP_two k Kbar
  funext i
  simp only [Pi.pow_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [sum_pow_char]
  simp only [mul_pow]

/-- Every element of `F₂` is `0` or `1`. -/
theorem cubAP_zmod_two_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c
  decide

variable (k : Type*) [Field k] [CharP k 2] (Kbar : Type*) [Field Kbar] [Algebra k Kbar]
  [Module (ZMod 2) Kbar] {ι : Type*} [Fintype ι]

/-- The solution set `S_M = {x ∈ K̄^ι : x = M x^{[2]}}` of the Frobenius system of
`M ∈ M_ι(k)` (Theorem `mod:galois`, tex 3227-3236), as an `F₂`-subspace of `K̄^ι`. -/
def cubAP_SolSet (M : Matrix ι ι k) : Submodule (ZMod 2) (ι → Kbar) where
  carrier := {x | x = M.map (algebraMap k Kbar) *ᵥ x ^ 2}
  add_mem' := by
    intro x y hx hy
    change x = _ at hx
    change y = _ at hy
    change x + y = _
    rw [cubAP_sq_add_vec k Kbar, Matrix.mulVec_add, ← hx, ← hy]
  zero_mem' := by
    change (0 : ι → Kbar) = _
    simp
  smul_mem' := by
    intro c x hx
    change x = _ at hx
    change c • x = _
    rcases cubAP_zmod_two_cases c with rfl | rfl
    · simp
    · simpa using hx

/-- Membership in `S_M`. -/
theorem cubAP_mem_SolSet (M : Matrix ι ι k) (x : ι → Kbar) :
    x ∈ cubAP_SolSet k Kbar M ↔ x = M.map (algebraMap k Kbar) *ᵥ x ^ 2 :=
  Iff.rfl

/-- The dimension `r = dim_{F₂} S_M`. -/
noncomputable abbrev cubAP_solDim (M : Matrix ι ι k) : ℕ :=
  Module.finrank (ZMod 2) (cubAP_SolSet k Kbar M)

/-- The field `N_M` generated over `k` by all coordinates of all elements of `S_M`
(Theorem `mod:galois` (3), tex 3245-3248). -/
noncomputable def cubAP_NM (M : Matrix ι ι k) : IntermediateField k Kbar :=
  IntermediateField.adjoin k
    (Set.range fun q : cubAP_SolSet k Kbar M × ι ↦ (q.1 : ι → Kbar) q.2)

/-- Every coordinate of every element of `S_M` lies in `N_M`. -/
theorem cubAP_coord_mem_NM (M : Matrix ι ι k) (x : cubAP_SolSet k Kbar M) (i : ι) :
    (x : ι → Kbar) i ∈ cubAP_NM k Kbar M :=
  IntermediateField.subset_adjoin k _ ⟨(x, i), rfl⟩

/-- **Finiteness of `S_M`** (proof of Theorem `mod:galois` (1)): if `u_1, …, u_s ∈ S_M` form a
basis of the `K̄`-span of `S_M` (so `s ≤ |ι|`), every `x = Σ a_i u_i ∈ S_M` has `a_i² = a_i`,
hence `a_i ∈ F₂`; so `S_M` is finite with at most `2^{|ι|}` elements. -/
theorem cubAP_SolSet_card_le (M : Matrix ι ι k) :
    Finite (cubAP_SolSet k Kbar M) ∧ Nat.card (cubAP_SolSet k Kbar M) ≤ 2 ^ Fintype.card ι := by
  classical
  set T : Set (ι → Kbar) := (cubAP_SolSet k Kbar M : Set (ι → Kbar)) with hT
  obtain ⟨b, hbT, hspan, hli⟩ := exists_linearIndependent Kbar T
  have hbfin : b.Finite := hli.setFinite
  have : Fintype b := hbfin.fintype
  have hcard : Fintype.card b ≤ Fintype.card ι := by
    have := hli.fintype_card_le_finrank
    simpa using this
  have key : ∀ x ∈ T, ∃ ε : b → ZMod 2, ∑ u, ε u • (u : ι → Kbar) = x := by
    intro x hx
    have hx' : x ∈ Submodule.span Kbar (Set.range (Subtype.val : b → ι → Kbar)) := by
      rw [Subtype.range_coe, hspan]
      exact Submodule.subset_span hx
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Kbar).mp hx'
    have hxeq : x = M.map (algebraMap k Kbar) *ᵥ x ^ 2 := hx
    have hx2 : x = ∑ u, c u ^ 2 • (u : ι → Kbar) := by
      conv_lhs => rw [hxeq, ← hc, cubAP_sq_sum_smul k Kbar, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Matrix.mulVec_smul, ← (hbT u.2 : (u : ι → Kbar) = _)]
    have hzero : ∑ u, (c u - c u ^ 2) • (u : ι → Kbar) = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [hc, ← hx2, sub_self]
    have hcu := Fintype.linearIndependent_iff.mp hli _ hzero
    refine ⟨fun u ↦ if c u = 0 then 0 else 1, ?_⟩
    rw [← hc]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases h : c u = 0
    · simp [h]
    · have h1 : c u = 1 := by
        have h2 : c u * (1 - c u) = 0 := by
          have := hcu u
          linear_combination this
        rcases mul_eq_zero.mp h2 with h3 | h3
        · exact absurd h3 h
        · linear_combination -h3
      simp [h1]
  let Φ : (b → ZMod 2) → cubAP_SolSet k Kbar M := fun ε ↦
    ⟨∑ u, ε u • (u : ι → Kbar),
      Submodule.sum_mem _ fun u _ ↦ Submodule.smul_mem _ _ (hbT u.2)⟩
  have hΦ : Function.Surjective Φ := by
    rintro ⟨x, hx⟩
    obtain ⟨ε, hε⟩ := key x hx
    exact ⟨ε, Subtype.ext hε⟩
  refine ⟨Finite.of_surjective Φ hΦ, ?_⟩
  calc Nat.card (cubAP_SolSet k Kbar M) ≤ Nat.card (b → ZMod 2) :=
        Nat.card_le_card_of_surjective Φ hΦ
    _ = 2 ^ Fintype.card b := by rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card]
    _ ≤ 2 ^ Fintype.card ι := Nat.pow_le_pow_right two_pos hcard

/-- **Theorem `mod:galois` (1), generic form**: `S_M` is a finite `F₂`-vector space with
`|S_M| = 2^r`, `r = dim_{F₂} S_M ≤ |ι|`. -/
theorem cubAP_SolSet_dim (M : Matrix ι ι k) :
    Finite (cubAP_SolSet k Kbar M) ∧ FiniteDimensional (ZMod 2) (cubAP_SolSet k Kbar M) ∧
    Nat.card (cubAP_SolSet k Kbar M) = 2 ^ cubAP_solDim k Kbar M ∧
    cubAP_solDim k Kbar M ≤ Fintype.card ι := by
  obtain ⟨hfin, hcard⟩ := cubAP_SolSet_card_le k Kbar M
  have hfd : FiniteDimensional (ZMod 2) (cubAP_SolSet k Kbar M) := Module.Finite.of_finite
  have heq : Nat.card (cubAP_SolSet k Kbar M) = 2 ^ cubAP_solDim k Kbar M := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  refine ⟨hfin, hfd, heq, ?_⟩
  rw [heq] at hcard
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp hcard

omit [CharP k 2] in
/-- A solution with coordinates in an intermediate field `E` is a solution in `E`. -/
theorem cubAP_frob_restrict {L : Type*} [Field L] [Algebra k L] (E : IntermediateField k L)
    (M : Matrix ι ι k) (f : ι → L) (hfE : ∀ i, f i ∈ E)
    (hf : f = M.map (algebraMap k L) *ᵥ f ^ 2) :
    (fun i ↦ (⟨f i, hfE i⟩ : E)) = M.map (algebraMap k E) *ᵥ (fun i ↦ (⟨f i, hfE i⟩ : E)) ^ 2 :=
  cubAP_frob_of_map E.val Subtype.val_injective M _ hf

/-- **Embeddings preserve `S_M`** (proof of Theorem `mod:galois` (2) and (4)): a `k`-algebra
homomorphism `φ : E → K̄` from an intermediate field `E` of `L/k` containing the coordinates of
a solution `f ∈ L^ι` of `f = M f^{[2]}` maps `f` into `S_M`. -/
theorem cubAP_embed_mem_SolSet {L : Type*} [Field L] [Algebra k L] (E : IntermediateField k L)
    (φ : E →ₐ[k] Kbar) (M : Matrix ι ι k) (f : ι → L) (hfE : ∀ i, f i ∈ E)
    (hf : f = M.map (algebraMap k L) *ᵥ f ^ 2) :
    (fun i ↦ φ ⟨f i, hfE i⟩) ∈ cubAP_SolSet k Kbar M :=
  cubAP_frob_map φ M _ (cubAP_frob_restrict k E M f hfE hf)

/-- Under such an embedding the coordinates of the solution land in `N_M`. -/
theorem cubAP_embed_mem_NM {L : Type*} [Field L] [Algebra k L] (E : IntermediateField k L)
    (φ : E →ₐ[k] Kbar) (M : Matrix ι ι k) (f : ι → L) (hfE : ∀ i, f i ∈ E)
    (hf : f = M.map (algebraMap k L) *ᵥ f ^ 2) (i : ι) :
    φ ⟨f i, hfE i⟩ ∈ cubAP_NM k Kbar M :=
  cubAP_coord_mem_NM k Kbar M ⟨_, cubAP_embed_mem_SolSet k Kbar E φ M f hfE hf⟩ i

/-- **Theorem `mod:galois` (2), generic form**: for `x ∈ S_M` in an algebraically closed `K̄`,
`k(x)/k` is finite separable and `[k(x) : k] ≤ |S_M|`: each `k`-embedding of `k(x)` into `K̄`
sends `x` to an element of `S_M`, and distinct embeddings give distinct images. -/
theorem cubAP_SolSet_degree [IsAlgClosed Kbar] (M : Matrix ι ι k) (x : ι → Kbar)
    (hx : x ∈ cubAP_SolSet k Kbar M) :
    FiniteDimensional k (IntermediateField.adjoin k (Set.range x)) ∧
    Algebra.IsSeparable k (IntermediateField.adjoin k (Set.range x)) ∧
    Module.finrank k (IntermediateField.adjoin k (Set.range x)) ≤
      Nat.card (cubAP_SolSet k Kbar M) := by
  obtain ⟨hfd, hsep⟩ := cubAP_frob_adjoin M x hx
  refine ⟨hfd, hsep, ?_⟩
  have := (cubAP_SolSet_card_le k Kbar M).1
  set E := IntermediateField.adjoin k (Set.range x) with hE
  have hxE : ∀ i, x i ∈ E := fun i ↦ IntermediateField.subset_adjoin k _ (Set.mem_range_self i)
  rw [← AlgHom.card k E Kbar, ← Nat.card_eq_fintype_card]
  let Φ : (E →ₐ[k] Kbar) → cubAP_SolSet k Kbar M := fun τ ↦
    ⟨fun i ↦ τ ⟨x i, hxE i⟩, cubAP_embed_mem_SolSet k Kbar E τ M x hxE hx⟩
  refine Nat.card_le_card_of_injective Φ fun τ₁ τ₂ h ↦ ?_
  refine IntermediateField.algHom_ext_of_eq_adjoin k hE ?_
  rintro _ ⟨i, rfl⟩
  exact congrFun (congrArg Subtype.val h) i

/-- The coordinates of `N_M`'s generators are algebraic and separable; `N_M/k` is finite and
separable (proof of Theorem `mod:galois` (3)). -/
theorem cubAP_NM_finite_separable (M : Matrix ι ι k) :
    FiniteDimensional k (cubAP_NM k Kbar M) ∧ Algebra.IsSeparable k (cubAP_NM k Kbar M) := by
  have := (cubAP_SolSet_card_le k Kbar M).1
  refine ⟨IntermediateField.finiteDimensional_adjoin ?_, ?_⟩
  · rintro _ ⟨⟨⟨x, hx⟩, i⟩, rfl⟩
    exact (cubAP_frob_isAlgebraic M x hx i).isIntegral
  · rw [cubAP_NM, IntermediateField.isSeparable_adjoin_iff_isSeparable]
    rintro _ ⟨⟨⟨x, hx⟩, i⟩, rfl⟩
    exact cubAP_frob_isSeparable M x hx i

/-- **Normality of `N_M`** (proof of Theorem `mod:galois` (3)): every `k`-automorphism of the
algebraic closure maps `S_M` into itself, hence maps `N_M` into itself. -/
theorem cubAP_NM_normal [IsAlgClosure k Kbar] (M : Matrix ι ι k) :
    Normal k (cubAP_NM k Kbar M) := by
  have := IsAlgClosure.normal k Kbar
  rw [IntermediateField.normal_iff_forall_map_le]
  intro σ
  rw [cubAP_NM, IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
  rintro _ ⟨_, ⟨⟨⟨x, hx⟩, i⟩, rfl⟩, rfl⟩
  have hσ : (fun j ↦ σ (x j)) ∈ cubAP_SolSet k Kbar M := cubAP_frob_map σ M x hx
  exact IntermediateField.subset_adjoin k _ ⟨(⟨_, hσ⟩, i), rfl⟩

/-- `N_M/k` is a finite Galois extension (Theorem `mod:galois` (3)). -/
theorem cubAP_NM_isGalois [IsAlgClosure k Kbar] (M : Matrix ι ι k) :
    IsGalois k (cubAP_NM k Kbar M) :=
  isGalois_iff.mpr ⟨(cubAP_NM_finite_separable k Kbar M).2, cubAP_NM_normal k Kbar M⟩

/-- The coordinate vector of `x ∈ S_M` as a vector over `N_M`. -/
def cubAP_coordNM (M : Matrix ι ι k) (x : cubAP_SolSet k Kbar M) : ι → cubAP_NM k Kbar M :=
  fun i ↦ ⟨(x : ι → Kbar) i, cubAP_coord_mem_NM k Kbar M x i⟩

/-- The action of `σ ∈ Gal(N_M/k)` on `S_M`: `(σ x)_i = σ(x_i)`; the result lies in `S_M`. -/
theorem cubAP_galVec_mem (M : Matrix ι ι k)
    (σ : cubAP_NM k Kbar M ≃ₐ[k] cubAP_NM k Kbar M) (x : cubAP_SolSet k Kbar M) :
    (fun i ↦ ((σ (cubAP_coordNM k Kbar M x i) : cubAP_NM k Kbar M) : Kbar)) ∈
      cubAP_SolSet k Kbar M :=
  cubAP_frob_map ((cubAP_NM k Kbar M).val.comp σ.toAlgHom) M _
    (cubAP_frob_restrict k (cubAP_NM k Kbar M) M _ (cubAP_coord_mem_NM k Kbar M x) x.2)

/-- The `F₂`-linear automorphism of `S_M` induced by `σ ∈ Gal(N_M/k)`. -/
noncomputable def cubAP_galLin (M : Matrix ι ι k)
    (σ : cubAP_NM k Kbar M ≃ₐ[k] cubAP_NM k Kbar M) :
    cubAP_SolSet k Kbar M ≃ₗ[ZMod 2] cubAP_SolSet k Kbar M where
  toFun x := ⟨_, cubAP_galVec_mem k Kbar M σ x⟩
  invFun x := ⟨_, cubAP_galVec_mem k Kbar M σ.symm x⟩
  map_add' x y := by
    apply Subtype.ext
    funext i
    have h : cubAP_coordNM k Kbar M (x + y) i =
        cubAP_coordNM k Kbar M x i + cubAP_coordNM k Kbar M y i := rfl
    simp only [h, map_add, Submodule.coe_add, Pi.add_apply, IntermediateField.coe_add]
  map_smul' c x := by
    rcases cubAP_zmod_two_cases c with rfl | rfl
    · rw [zero_smul, RingHom.id_apply, zero_smul]
      apply Subtype.ext
      funext i
      have h : cubAP_coordNM k Kbar M 0 i = 0 := rfl
      simp [h]
    · rw [one_smul, RingHom.id_apply, one_smul]
  left_inv x := by
    apply Subtype.ext
    funext i
    simp [cubAP_coordNM]
  right_inv x := by
    apply Subtype.ext
    funext i
    simp [cubAP_coordNM]

/-- The `i`-th coordinate of `σ · x`. -/
theorem cubAP_galLin_apply (M : Matrix ι ι k)
    (σ : cubAP_NM k Kbar M ≃ₐ[k] cubAP_NM k Kbar M) (x : cubAP_SolSet k Kbar M) (i : ι) :
    ((cubAP_galLin k Kbar M σ x : cubAP_SolSet k Kbar M) : ι → Kbar) i =
      ((σ (cubAP_coordNM k Kbar M x i) : cubAP_NM k Kbar M) : Kbar) :=
  rfl

/-- **The Galois action on `S_M`** (Theorem `mod:galois` (3)): the homomorphism
`Gal(N_M/k) → Aut_{F₂}(S_M)`, `σ ↦ (x ↦ (σ(x_i))_i)`. -/
noncomputable def cubAP_galRep (M : Matrix ι ι k) :
    (cubAP_NM k Kbar M ≃ₐ[k] cubAP_NM k Kbar M) →*
      (cubAP_SolSet k Kbar M ≃ₗ[ZMod 2] cubAP_SolSet k Kbar M) where
  toFun := cubAP_galLin k Kbar M
  map_one' := by
    apply LinearEquiv.ext
    intro x
    apply Subtype.ext
    funext i
    rfl
  map_mul' σ τ := by
    apply LinearEquiv.ext
    intro x
    apply Subtype.ext
    funext i
    rfl

/-- **Faithfulness** (Theorem `mod:galois` (3)): an automorphism of `N_M/k` acting trivially on
`S_M` fixes all generators of `N_M`, so the action is faithful. -/
theorem cubAP_galRep_injective (M : Matrix ι ι k) :
    Function.Injective (cubAP_galRep k Kbar M) := by
  intro σ τ h
  apply AlgEquiv.coe_toAlgHom_injective
  refine IntermediateField.algHom_ext_of_eq_adjoin k (S := cubAP_NM k Kbar M) rfl ?_
  rintro _ ⟨⟨x, i⟩, rfl⟩
  have h1 := congrArg (fun g ↦ ((g x : cubAP_SolSet k Kbar M) : ι → Kbar) i) h
  exact Subtype.ext h1

/-- **The matrix representation** `Gal(N_M/k) → GL_r(F₂)`: the matrix of the action of `σ` in
an `F₂`-basis `b` of `S_M` (Theorem `mod:galois` (3)). -/
noncomputable def cubAP_galMatrix (M : Matrix ι ι k) {r : ℕ}
    (b : Module.Basis (Fin r) (ZMod 2) (cubAP_SolSet k Kbar M)) :
    (cubAP_NM k Kbar M ≃ₐ[k] cubAP_NM k Kbar M) →* GL (Fin r) (ZMod 2) :=
  (Units.map (LinearMap.toMatrixAlgEquiv b).toRingEquiv.toMonoidHom).comp
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2)
      (cubAP_SolSet k Kbar M)).symm.toMonoidHom.comp (cubAP_galRep k Kbar M))

/-- The matrix representation is injective. -/
theorem cubAP_galMatrix_injective (M : Matrix ι ι k) {r : ℕ}
    (b : Module.Basis (Fin r) (ZMod 2) (cubAP_SolSet k Kbar M)) :
    Function.Injective (cubAP_galMatrix k Kbar M b) := by
  intro σ τ h
  apply cubAP_galRep_injective k Kbar M
  have h1 := Units.map_injective (f := (LinearMap.toMatrixAlgEquiv b).toRingEquiv.toMonoidHom)
    (LinearMap.toMatrixAlgEquiv b).injective h
  exact (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2)
    (cubAP_SolSet k Kbar M)).symm.injective h1

/-- **The group-order bound** (Theorem `mod:galois` (3)): `[N_M : k] ≤ ∏_{i<r} (2^r - 2^i)`,
the order of `GL_r(F₂)`; and `N_M = k` when `r = 0`. -/
theorem cubAP_NM_finrank_le [IsAlgClosure k Kbar] (M : Matrix ι ι k) :
    Module.finrank k (cubAP_NM k Kbar M) ≤
      ∏ i ∈ Finset.range (cubAP_solDim k Kbar M), (2 ^ cubAP_solDim k Kbar M - 2 ^ i) ∧
    (cubAP_solDim k Kbar M = 0 → cubAP_NM k Kbar M = ⊥) := by
  obtain ⟨hfd, -⟩ := cubAP_NM_finite_separable k Kbar M
  have := (cubAP_SolSet_dim k Kbar M).2.1
  have := cubAP_NM_isGalois k Kbar M
  have hle : Module.finrank k (cubAP_NM k Kbar M) ≤
      ∏ i ∈ Finset.range (cubAP_solDim k Kbar M), (2 ^ cubAP_solDim k Kbar M - 2 ^ i) := by
    rw [← IsGalois.card_aut_eq_finrank]
    calc Nat.card (cubAP_NM k Kbar M ≃ₐ[k] cubAP_NM k Kbar M)
        ≤ Nat.card (GL (Fin (cubAP_solDim k Kbar M)) (ZMod 2)) :=
          Nat.card_le_card_of_injective _
            (cubAP_galMatrix_injective k Kbar M (Module.finBasis (ZMod 2) _))
      _ = _ := by
          rw [Matrix.card_GL_field, ZMod.card,
            Fin.prod_univ_eq_prod_range (fun i ↦ 2 ^ cubAP_solDim k Kbar M - 2 ^ i)]
  refine ⟨hle, fun h0 ↦ ?_⟩
  rw [h0, Finset.range_zero, Finset.prod_empty] at hle
  have hpos := Module.finrank_pos (R := k) (M := cubAP_NM k Kbar M)
  exact IntermediateField.finrank_eq_one_iff.mp (by omega)

end Galois

/-! ## Final statement -/

/-- **Theorem `mod:galois`, clauses (1)-(3) (I82, tex 3227-3359).** Let `K = F₂(z)`,
`M ∈ M_d(K)`, `K̄` an algebraic closure of `K`, `S_M = {x ∈ K̄^d : x = M x^{[2]}}`
(`cubAP_SolSet`), `r = dim_{F₂} S_M` (`cubAP_solDim`) and `N_M` the field generated over `K` by
all coordinates of all elements of `S_M` (`cubAP_NM`). Then
1. `S_M` is a finite `F₂`-vector space, `|S_M| = 2^r`, `r ≤ d`;
2. for every `x ∈ S_M`, `K(x)/K` is finite separable and `[K(x) : K] ≤ 2^r ≤ 2^d`;
3. `N_M/K` is finite Galois; `Gal(N_M/K)` acts faithfully on `S_M` by `F₂`-linear maps
   (`cubAP_galRep` is injective); for every `F₂`-basis of `S_M` the matrix representation
   `Gal(N_M/K) → GL_r(F₂)` is an injective homomorphism (`cubAP_galMatrix`);
   `[N_M : K] ≤ ∏_{i=0}^{r-1} (2^r - 2^i)` (for every `r`; the paper states it for `r > 0`);
   and `N_M = K` when `r = 0`.
The `F₂`-vector space structure is given by any `Module (ZMod 2) K̄` instance (it is unique). -/
theorem cubAP_thm_galois (d : ℕ) (M : Matrix (Fin d) (Fin d) (RatFunc (ZMod 2)))
    (Kbar : Type*) [Field Kbar] [Algebra (RatFunc (ZMod 2)) Kbar]
    [IsAlgClosure (RatFunc (ZMod 2)) Kbar] [Module (ZMod 2) Kbar] :
    (Finite (cubAP_SolSet (RatFunc (ZMod 2)) Kbar M) ∧
      Nat.card (cubAP_SolSet (RatFunc (ZMod 2)) Kbar M) =
        2 ^ cubAP_solDim (RatFunc (ZMod 2)) Kbar M ∧
      cubAP_solDim (RatFunc (ZMod 2)) Kbar M ≤ d) ∧
    (∀ x ∈ cubAP_SolSet (RatFunc (ZMod 2)) Kbar M,
      Algebra.IsSeparable (RatFunc (ZMod 2))
        (IntermediateField.adjoin (RatFunc (ZMod 2)) (Set.range x)) ∧
      FiniteDimensional (RatFunc (ZMod 2))
        (IntermediateField.adjoin (RatFunc (ZMod 2)) (Set.range x)) ∧
      Module.finrank (RatFunc (ZMod 2))
          (IntermediateField.adjoin (RatFunc (ZMod 2)) (Set.range x)) ≤
        2 ^ cubAP_solDim (RatFunc (ZMod 2)) Kbar M ∧
      2 ^ cubAP_solDim (RatFunc (ZMod 2)) Kbar M ≤ 2 ^ d) ∧
    (FiniteDimensional (RatFunc (ZMod 2)) (cubAP_NM (RatFunc (ZMod 2)) Kbar M) ∧
      IsGalois (RatFunc (ZMod 2)) (cubAP_NM (RatFunc (ZMod 2)) Kbar M) ∧
      Function.Injective (cubAP_galRep (RatFunc (ZMod 2)) Kbar M) ∧
      (∀ b : Module.Basis (Fin (cubAP_solDim (RatFunc (ZMod 2)) Kbar M)) (ZMod 2)
          (cubAP_SolSet (RatFunc (ZMod 2)) Kbar M),
        Function.Injective (cubAP_galMatrix (RatFunc (ZMod 2)) Kbar M b)) ∧
      Module.finrank (RatFunc (ZMod 2)) (cubAP_NM (RatFunc (ZMod 2)) Kbar M) ≤
        ∏ i ∈ Finset.range (cubAP_solDim (RatFunc (ZMod 2)) Kbar M),
          (2 ^ cubAP_solDim (RatFunc (ZMod 2)) Kbar M - 2 ^ i) ∧
      (cubAP_solDim (RatFunc (ZMod 2)) Kbar M = 0 →
        cubAP_NM (RatFunc (ZMod 2)) Kbar M = ⊥)) := by
  have := IsAlgClosure.isAlgClosed (RatFunc (ZMod 2)) (K := Kbar)
  obtain ⟨hfin, -, hcard, hdim⟩ := cubAP_SolSet_dim (RatFunc (ZMod 2)) Kbar M
  refine ⟨⟨hfin, hcard, by simpa using hdim⟩, fun x hx ↦ ?_, ?_⟩
  · obtain ⟨hfd, hsep, hdeg⟩ := cubAP_SolSet_degree (RatFunc (ZMod 2)) Kbar M x hx
    refine ⟨hsep, hfd, hcard ▸ hdeg, Nat.pow_le_pow_right two_pos (by simpa using hdim)⟩
  · obtain ⟨hfd, -⟩ := cubAP_NM_finite_separable (RatFunc (ZMod 2)) Kbar M
    exact ⟨hfd, cubAP_NM_isGalois _ _ M, cubAP_galRep_injective _ _ M,
      fun b ↦ cubAP_galMatrix_injective _ _ M b, cubAP_NM_finrank_le _ _ M⟩

end Ising3D
