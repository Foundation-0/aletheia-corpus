import Ising.PaperII.DifferentialAlgebra.Closure.Formal

set_option autoImplicit false

/-!
# Paper II, stage P2W: the angular field of the formal convention is an iterated Laurent field

App. I l.341-354: "In the formal case we use a common iterated Laurent series field in the angular
variables, with `ξ`-powers bounded below. Residues are then taken coefficientwise in `ξ`." Stage
P2R encodes the iterated Laurent series field `E((z_{m-1}))⋯((z_0))` as the field of Hahn series
on `ℤ^m` with the lexicographic order (`p2R_lexRes`, `p2R_formalInt`). This file proves that the
two are the same.

* `p2W_iterAlg`: for linearly ordered abelian groups `Γ`, `Γ'` the series over `Γ` with
  coefficients in the series over `Γ'` are the series over `Γ ×ₗ Γ'`, as an isomorphism of
  algebras (Mathlib has the bijection `HahnSeries.iterateEquiv`);
* `p2W_lexCons m`: `ℤ^{m+1} = ℤ ×ₗ ℤ^m` for the lexicographic orders, first coordinate first;
* `p2W_laurentStep E m`: the isomorphism of `E`-algebras between the Hahn series on `ℤ^{m+1}` and
  the Laurent series in the outer variable `z_0` with coefficients in the Hahn series on `ℤ^m` in
  the variables `z_1, …, z_m`; it sends variables to variables (`p2W_laurentStep_var`), is given by
  regrouping of coefficients, and respects the residues and the partial derivatives
  (`p2W_laurentStep_spec`). The first variable `z_0` is the outermost one;
* `p2W_tower E m`: the field `E((z_{m-1}))⋯((z_0))` defined by recursion on `m`, with its
  variables `p2W_towerVar` and coefficients `p2W_towerCoeff`;
* `p2W_lexTower`: **the isomorphism of `E`-algebras between the Hahn series on lexicographic `ℤ^m`
  and the `m`-fold iterated Laurent series field**; it preserves all coefficients and sends the
  variables to the variables (`p2W_iterated_laurent`).
-/

namespace Ising3D

noncomputable section

universe u

attribute [-instance] HahnSeries.powerSeriesAlgebra

/-! ### Series over a lexicographic product -/

section Iterate

variable {Γ Γ' : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ']
  {E R : Type*} [CommRing E] [CommRing R] [Algebra E R]

/-- Regrouping the coefficients of a series over `Γ ×ₗ Γ'` is multiplicative. -/
theorem p2W_toIterate_mul (f h : HahnSeries (Γ ×ₗ Γ') R) :
    HahnSeries.toIterate (f * h) = HahnSeries.toIterate f * HahnSeries.toIterate h := by
  ext a a'
  have hne : ∀ (f : HahnSeries (Γ ×ₗ Γ') R) (x : Γ) (x' : Γ'), f.coeff (toLex (x, x')) ≠ 0 →
      (HahnSeries.toIterate f).coeff x ≠ 0 := by
    intro f x x' hx h0
    exact hx (congrArg (fun s : HahnSeries Γ' R ↦ s.coeff x') h0)
  rw [HahnSeries.coeff_mul, HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_mul]
  rw [Finset.sum_sigma']
  change (f * h).coeff (toLex (a, a')) = _
  rw [HahnSeries.coeff_mul]
  symm
  refine Finset.sum_nbij'
    (fun q ↦ (toLex (q.1.1, q.2.1), toLex (q.1.2, q.2.2)))
    (fun p ↦ ⟨((ofLex p.1).1, (ofLex p.2).1), ((ofLex p.1).2, (ofLex p.2).2)⟩)
    ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · rintro ⟨⟨x, y⟩, ⟨x', y'⟩⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, HahnSeries.mem_support] at hq ⊢
    refine ⟨hq.2.1, hq.2.2.1, ?_⟩
    rw [← toLex_add, Prod.mk_add_mk, hq.1.2.2, hq.2.2.2]
  · rintro ⟨p, q⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, HahnSeries.mem_support] at hp ⊢
    obtain ⟨h1, h2, h3⟩ := hp
    have h4 := congrArg ofLex h3
    rw [ofLex_add, ofLex_toLex] at h4
    exact ⟨⟨hne f _ _ h1, hne h _ _ h2, congrArg Prod.fst h4⟩, h1, h2, congrArg Prod.snd h4⟩

/-- **Iterated Hahn series are Hahn series over the lexicographic product**, as an isomorphism of
`E`-algebras: `R⟦Γ ×ₗ Γ'⟧ = R⟦Γ'⟧⟦Γ⟧`, `[x^a y^{a'}] f = [y^{a'}] [x^a] f`. -/
def p2W_iterAlg (E : Type*) [CommRing E] [Algebra E R] :
    HahnSeries (Γ ×ₗ Γ') R ≃ₐ[E] HahnSeries Γ (HahnSeries Γ' R) :=
  AlgEquiv.ofCommutes
    ({ HahnSeries.iterateEquiv.symm with
      map_mul' := p2W_toIterate_mul
      map_add' := fun f h ↦ by
        ext a a'
        rfl } : HahnSeries (Γ ×ₗ Γ') R ≃+* HahnSeries Γ (HahnSeries Γ' R))
    (by
      intro r
      ext a a'
      change (algebraMap E (HahnSeries (Γ ×ₗ Γ') R) r).coeff (toLex (a, a')) = _
      rw [HahnSeries.algebraMap_apply, HahnSeries.algebraMap_apply, HahnSeries.algebraMap_apply,
        HahnSeries.C_apply, HahnSeries.C_apply, HahnSeries.C_apply]
      by_cases ha : a = 0
      · subst ha
        rw [HahnSeries.coeff_single_same]
        by_cases ha' : a' = 0
        · subst ha'
          rw [HahnSeries.coeff_single_same]
          exact HahnSeries.coeff_single_same _ _
        · rw [HahnSeries.coeff_single_of_ne ha']
          exact HahnSeries.coeff_single_of_ne fun h ↦ ha' (congrArg (fun p ↦ (ofLex p).2) h)
      · rw [HahnSeries.coeff_single_of_ne ha]
        exact HahnSeries.coeff_single_of_ne fun h ↦ ha (congrArg (fun p ↦ (ofLex p).1) h))

/-- The coefficients of the regrouped series. -/
@[simp]
theorem p2W_iterAlg_coeff (f : HahnSeries (Γ ×ₗ Γ') R) (a : Γ) (a' : Γ') :
    ((p2W_iterAlg E f).coeff a).coeff a' = f.coeff (toLex (a, a')) :=
  rfl

/-- Regrouping a monomial: `x^a y^{a'} ↦ (y^{a'}) x^a`. -/
theorem p2W_iterAlg_single (a : Γ) (a' : Γ') (r : R) :
    p2W_iterAlg E (HahnSeries.single (toLex (a, a') : Γ ×ₗ Γ') r) =
      HahnSeries.single a (HahnSeries.single a' r) := by
  ext b b'
  rw [p2W_iterAlg_coeff]
  by_cases hb : b = a
  · subst hb
    rw [HahnSeries.coeff_single_same]
    by_cases hb' : b' = a'
    · subst hb'
      rw [HahnSeries.coeff_single_same, HahnSeries.coeff_single_same]
    · rw [HahnSeries.coeff_single_of_ne hb']
      exact HahnSeries.coeff_single_of_ne fun h ↦ hb' (congrArg (fun p ↦ (ofLex p).2) h)
  · rw [HahnSeries.coeff_single_of_ne hb]
    exact HahnSeries.coeff_single_of_ne fun h ↦ hb (congrArg (fun p ↦ (ofLex p).1) h)

end Iterate

/-! ### Change of the exponent group and of the coefficients -/

section Reindex

variable {Γ₁ Γ₂ : Type*} [AddCommGroup Γ₁] [LinearOrder Γ₁] [IsOrderedAddMonoid Γ₁]
  [AddCommGroup Γ₂] [LinearOrder Γ₂] [IsOrderedAddMonoid Γ₂]
  {E R : Type*} [CommRing E] [CommRing R] [Algebra E R]

/-- An isomorphism of ordered groups of exponents induces an isomorphism of the algebras of Hahn
series. -/
def p2W_reindex (E : Type*) [CommRing E] [Algebra E R] (ρ : Γ₁ ≃+o Γ₂) :
    HahnSeries Γ₁ R ≃ₐ[E] HahnSeries Γ₂ R :=
  AlgEquiv.ofAlgHom
    (HahnSeries.embDomainAlgHom (ρ : Γ₁ →+ Γ₂) ρ.injective fun _ _ ↦ map_le_map_iff ρ)
    (HahnSeries.embDomainAlgHom (ρ.symm : Γ₂ →+ Γ₁) ρ.symm.injective
      fun _ _ ↦ map_le_map_iff ρ.symm)
    (AlgHom.ext fun f ↦ by
      ext g
      obtain ⟨g, rfl⟩ := ρ.surjective g
      refine (HahnSeries.embDomain_mk_coeff (f := (ρ : Γ₁ →+ Γ₂)) _ _).trans ?_
      have h := HahnSeries.embDomain_mk_coeff (f := (ρ.symm : Γ₂ →+ Γ₁)) ρ.symm.injective
        (fun _ _ ↦ map_le_map_iff ρ.symm) (x := f) (a := ρ g)
      have h1 : (ρ.symm : Γ₂ →+ Γ₁) (ρ g) = g := ρ.symm_apply_apply g
      rw [h1] at h
      exact h)
    (AlgHom.ext fun f ↦ by
      ext g
      obtain ⟨g, rfl⟩ := ρ.symm.surjective g
      refine (HahnSeries.embDomain_mk_coeff (f := (ρ.symm : Γ₂ →+ Γ₁)) _ _).trans ?_
      have h := HahnSeries.embDomain_mk_coeff (f := (ρ : Γ₁ →+ Γ₂)) ρ.injective
        (fun _ _ ↦ map_le_map_iff ρ) (x := f) (a := ρ.symm g)
      have h1 : (ρ : Γ₁ →+ Γ₂) (ρ.symm g) = g := ρ.apply_symm_apply g
      rw [h1] at h
      exact h)

/-- The coefficients after a change of the exponent group. -/
theorem p2W_reindex_coeff (ρ : Γ₁ ≃+o Γ₂) (f : HahnSeries Γ₁ R) (g : Γ₁) :
    (p2W_reindex E ρ f).coeff (ρ g) = f.coeff g :=
  HahnSeries.embDomain_mk_coeff (f := (ρ : Γ₁ →+ Γ₂)) ρ.injective
    (fun _ _ ↦ map_le_map_iff ρ)

/-- The image of a monomial under a change of the exponent group. -/
theorem p2W_reindex_single (ρ : Γ₁ ≃+o Γ₂) (g : Γ₁) (r : R) :
    p2W_reindex E ρ (HahnSeries.single g r) = HahnSeries.single (ρ g) r :=
  HahnSeries.embDomain_single

/-- An isomorphism of the algebras of coefficients induces an isomorphism of the algebras of Hahn
series. -/
def p2W_coeffEquiv (Γ : Type*) [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    {A B : Type*} [CommRing A] [CommRing B] [Algebra E A] [Algebra E B] (φ : A ≃ₐ[E] B) :
    HahnSeries Γ A ≃ₐ[E] HahnSeries Γ B :=
  AlgEquiv.ofCommutes
    ({ toFun := fun f ↦ f.map φ
       invFun := fun f ↦ f.map φ.symm
       left_inv := fun f ↦ by
        ext g
        exact φ.symm_apply_apply _
       right_inv := fun f ↦ by
        ext g
        exact φ.apply_symm_apply _
       map_mul' := fun f h ↦ by
        ext g
        rw [HahnSeries.map_coeff, HahnSeries.coeff_mul, HahnSeries.coeff_mul, map_sum]
        refine Finset.sum_congr ?_ fun p _ ↦ map_mul φ _ _
        ext p
        simp
       map_add' := fun f h ↦ by
        ext g
        exact map_add φ _ _ } : HahnSeries Γ A ≃+* HahnSeries Γ B)
    (by
      intro r
      ext g
      change φ ((algebraMap E (HahnSeries Γ A) r).coeff g) = _
      rw [HahnSeries.algebraMap_apply, HahnSeries.algebraMap_apply, HahnSeries.C_apply,
        HahnSeries.C_apply]
      by_cases hg : g = 0
      · subst hg
        rw [HahnSeries.coeff_single_same, HahnSeries.coeff_single_same, φ.commutes]
      · rw [HahnSeries.coeff_single_of_ne hg, HahnSeries.coeff_single_of_ne hg, map_zero])

/-- The coefficients after a change of the algebra of coefficients. -/
@[simp]
theorem p2W_coeffEquiv_coeff (Γ : Type*) [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    {A B : Type*} [CommRing A] [CommRing B] [Algebra E A] [Algebra E B] (φ : A ≃ₐ[E] B)
    (f : HahnSeries Γ A) (g : Γ) : (p2W_coeffEquiv Γ φ f).coeff g = φ (f.coeff g) :=
  rfl

end Reindex

/-! ### `ℤ^{m+1}` is the lexicographic product of `ℤ` and `ℤ^m` -/

/-- `ℤ^{m+1} = ℤ ×ₗ ℤ^m` as ordered groups for the lexicographic orders: the first coordinate is
compared first. -/
def p2W_lexCons (m : ℕ) : Lex (Fin (m + 1) → ℤ) ≃+o ℤ ×ₗ Lex (Fin m → ℤ) where
  toFun g := toLex (ofLex g 0, toLex fun j ↦ ofLex g j.succ)
  invFun p := toLex (Fin.cons (ofLex p).1 (ofLex (ofLex p).2))
  left_inv g := by
    change toLex (Fin.cons (ofLex g 0) (Fin.tail (ofLex g))) = g
    rw [Fin.cons_self_tail]
    rfl
  right_inv p := rfl
  map_add' g h := rfl
  map_le_map_iff' := by
    have hmono : StrictMono fun g : Lex (Fin (m + 1) → ℤ) ↦
        (toLex (ofLex g 0, toLex fun j ↦ ofLex g j.succ) : ℤ ×ₗ Lex (Fin m → ℤ)) := by
      rintro a b ⟨i, hi, hlt⟩
      rw [Prod.Lex.toLex_lt_toLex]
      refine Fin.cases (fun hi hlt ↦ Or.inl hlt) (fun i hi hlt ↦ Or.inr ⟨hi 0 i.succ_pos, ?_⟩) i hi
        hlt
      exact ⟨i, fun j hj ↦ hi j.succ (Fin.succ_lt_succ_iff.2 hj), hlt⟩
    exact fun {a b} ↦ hmono.le_iff_le

/-! ### One variable at a time -/

/-- **`E((z_m, …, z_0)) = E((z_m, …, z_1))((z_0))`.** The isomorphism of `E`-algebras between the
Hahn series on `ℤ^{m+1}` (lexicographic order) and the Laurent series in the variable `z_0` whose
coefficients are Hahn series on `ℤ^m` in the variables `z_1, …, z_m`. -/
def p2W_laurentStep (E : Type*) [Field E] (m : ℕ) :
    HahnSeries (Lex (Fin (m + 1) → ℤ)) E ≃ₐ[E] LaurentSeries (HahnSeries (Lex (Fin m → ℤ)) E) :=
  (p2W_reindex E (p2W_lexCons m)).trans (p2W_iterAlg E)

/-- The isomorphism regroups the coefficients:
`[z_1^{g_1} ⋯ z_m^{g_m}] [z_0^n] f = [z_0^n z_1^{g_1} ⋯ z_m^{g_m}] f`. -/
theorem p2W_laurentStep_coeff (E : Type*) [Field E] (m : ℕ)
    (f : HahnSeries (Lex (Fin (m + 1) → ℤ)) E) (n : ℤ) (g : Lex (Fin m → ℤ)) :
    ((p2W_laurentStep E m f).coeff n).coeff g = f.coeff (toLex (Fin.cons n (ofLex g))) :=
  p2W_reindex_coeff (E := E) (p2W_lexCons m) f (toLex (Fin.cons n (ofLex g)))

/-- The isomorphism sends the variables to the variables: the first variable `z_0` becomes the
outer variable of the Laurent series, and `z_{j+1}` becomes the constant `z_{j+1}`. -/
theorem p2W_laurentStep_var (E : Type*) [Field E] (m : ℕ) :
    p2W_laurentStep E m (HahnSeries.single (p2R_lexUnit 0) 1) = HahnSeries.single 1 1 ∧
      ∀ j : Fin m, p2W_laurentStep E m (HahnSeries.single (p2R_lexUnit j.succ) 1) =
        HahnSeries.C (HahnSeries.single (p2R_lexUnit j) 1) := by
  have h0 : p2W_lexCons m (p2R_lexUnit 0) = toLex (1, 0) := by
    refine congrArg toLex (Prod.ext ?_ ?_)
    · exact (p2R_lexCoord_unit 0 0).trans (by simp)
    · funext j
      refine (p2R_lexCoord_unit j.succ 0).trans ?_
      simp only [Fin.succ_ne_zero, ↓reduceIte]
      rfl
  have h1 : ∀ j : Fin m, p2W_lexCons m (p2R_lexUnit j.succ) = toLex (0, p2R_lexUnit j) := by
    intro j
    refine congrArg toLex (Prod.ext ?_ ?_)
    · exact (p2R_lexCoord_unit 0 j.succ).trans (by simp [(Fin.succ_ne_zero j).symm])
    · funext i
      refine (p2R_lexCoord_unit i.succ j.succ).trans (Eq.trans ?_ (p2R_lexCoord_unit i j).symm)
      simp only [Fin.succ_inj]
  constructor
  · rw [p2W_laurentStep, AlgEquiv.trans_apply, p2W_reindex_single, h0, p2W_iterAlg_single]
    rfl
  · intro j
    rw [p2W_laurentStep, AlgEquiv.trans_apply, p2W_reindex_single, h1, p2W_iterAlg_single,
      HahnSeries.C_apply]

/-- **The formal convention one variable at a time.** Under `p2W_laurentStep E m`:

1. the residue `[z_0⁻¹ ⋯ z_m⁻¹]` of stage P2R is the residue in `z_1, …, z_m` of the residue
   `[z_0⁻¹]` of the Laurent series in `z_0`;
2. `∂/∂z_0` becomes the derivative of Laurent series in `z_0`;
3. `∂/∂z_{j+1}` acts on the coefficients. -/
theorem p2W_laurentStep_spec (E : Type u) [Field E] (m : ℕ)
    (f : HahnSeries (Lex (Fin (m + 1) → ℤ)) E) :
    p2R_lexRes E (m + 1) f = p2R_lexRes E m ((p2W_laurentStep E m f).coeff (-1)) ∧
      p2W_laurentStep E m (p2R_hahnD (E := E) (p2R_lexCoord 0) (p2R_lexUnit 0) f) =
        p2R_lsD E (HahnSeries (Lex (Fin m → ℤ)) E) (p2W_laurentStep E m f) ∧
      ∀ j : Fin m, p2W_laurentStep E m
          (p2R_hahnD (E := E) (p2R_lexCoord j.succ) (p2R_lexUnit j.succ) f) =
        p2R_coeffDer (p2R_hahnD (E := E) (p2R_lexCoord j) (p2R_lexUnit j))
          (p2W_laurentStep E m f) := by
  have hc : ∀ (n k : ℤ) (g e : Lex (Fin m → ℤ)),
      (toLex (Fin.cons n (ofLex g)) + toLex (Fin.cons k (ofLex e)) : Lex (Fin (m + 1) → ℤ)) =
        toLex (Fin.cons (n + k) (ofLex (g + e))) := by
    intro n k g e
    refine congrArg toLex (funext fun i ↦ ?_)
    refine Fin.cases rfl (fun i ↦ rfl) i
  have h0 : (p2R_lexUnit 0 : Lex (Fin (m + 1) → ℤ)) =
      toLex (Fin.cons 1 (ofLex (0 : Lex (Fin m → ℤ)))) := by
    refine congrArg toLex (funext fun i ↦ ?_)
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · refine (p2R_lexCoord_unit (m := m + 1) 0 0).trans ?_
      simp only [↓reduceIte]
      rfl
    · refine (p2R_lexCoord_unit (m := m + 1) i.succ 0).trans ?_
      simp only [Fin.succ_ne_zero, ↓reduceIte]
      rfl
  have h1 : ∀ j : Fin m, (p2R_lexUnit j.succ : Lex (Fin (m + 1) → ℤ)) =
      toLex (Fin.cons 0 (ofLex (p2R_lexUnit j))) := by
    intro j
    refine congrArg toLex (funext fun i ↦ ?_)
    refine Fin.cases ((p2R_lexCoord_unit 0 j.succ).trans
      (by simp [(Fin.succ_ne_zero j).symm])) (fun i ↦ ?_) i
    refine (p2R_lexCoord_unit i.succ j.succ).trans (Eq.trans ?_ (p2R_lexCoord_unit i j).symm)
    simp only [Fin.succ_inj]
  refine ⟨?_, ?_, fun j ↦ ?_⟩
  · change f.coeff _ = ((p2W_laurentStep E m f).coeff (-1)).coeff _
    rw [p2W_laurentStep_coeff]
    refine congrArg f.coeff (congrArg toLex (funext fun i ↦ ?_))
    refine Fin.cases rfl (fun i ↦ rfl) i
  · ext n g
    rw [p2W_laurentStep_coeff, p2R_hahnD_coeff, h0, hc, add_zero, p2R_lsD_coeff,
      HahnSeries.coeff_smul, p2W_laurentStep_coeff]
    rfl
  · ext n g
    rw [p2W_laurentStep_coeff, p2R_hahnD_coeff, h1, hc, add_zero, p2R_coeffDer_coeff,
      p2R_hahnD_coeff, p2W_laurentStep_coeff]
    rfl

/-! ### The iterated Laurent series field -/

/-- A field with an algebra structure over `E` (used for the recursion over the variables). -/
structure p2W_AlgField (E : Type u) [Field E] where
  /-- The field. -/
  K : Type u
  /-- The field structure. -/
  [field : Field K]
  /-- The algebra structure over `E`. -/
  [alg : Algebra E K]

attribute [instance] p2W_AlgField.field p2W_AlgField.alg

/-- **The `m`-fold iterated Laurent series field** over `E`, by recursion on the number of
variables: `E` for `m = 0`, and the Laurent series field `K_m((z))` over the field `K_m` in `m`
variables for `m + 1`; so it is `E((z_{m-1}))⋯((z_1))((z_0))`, the variable `z_0` being the
outermost one. -/
def p2W_tower (E : Type u) [Field E] : ℕ → p2W_AlgField E
  | 0 => ⟨E⟩
  | m + 1 => ⟨LaurentSeries (p2W_tower E m).K⟩

/-- The variables `z_0, …, z_{m-1}` of the iterated Laurent series field: `z_0` is the variable of
the outer Laurent series, `z_{j+1}` the constant series with value the `j`-th variable of the field
of coefficients. -/
def p2W_towerVar (E : Type u) [Field E] : (m : ℕ) → Fin m → (p2W_tower E m).K
  | 0 => fun j ↦ j.elim0
  | m + 1 => Fin.cases (HahnSeries.single (1 : ℤ) (1 : (p2W_tower E m).K) :
      LaurentSeries (p2W_tower E m).K)
      fun j ↦ (HahnSeries.C (p2W_towerVar E m j) : LaurentSeries (p2W_tower E m).K)

/-- The coefficients of an iterated Laurent series:
`[z_0^{g_0} ⋯ z_{m-1}^{g_{m-1}}] f = [z_1^{g_1} ⋯ z_{m-1}^{g_{m-1}}] ([z_0^{g_0}] f)`. -/
def p2W_towerCoeff (E : Type u) [Field E] : (m : ℕ) → (p2W_tower E m).K → (Fin m → ℤ) → E
  | 0 => fun f _ ↦ f
  | m + 1 => fun f g ↦ p2W_towerCoeff E m
      (HahnSeries.coeff (f : LaurentSeries (p2W_tower E m).K) (g 0)) fun j ↦ g j.succ

/-- An iterated Laurent series is determined by its coefficients. -/
theorem p2W_towerCoeff_injective (E : Type u) [Field E] :
    ∀ m : ℕ, Function.Injective (p2W_towerCoeff E m)
  | 0 => fun _ _ h ↦ congrFun h 0
  | m + 1 => fun f h hfh ↦ by
    refine HahnSeries.ext (funext fun n ↦ p2W_towerCoeff_injective E m (funext fun g ↦ ?_))
    exact congrFun hfh (Fin.cons n g)

/-- Hahn series in no variable are constants. -/
def p2W_lexZero (E : Type u) [Field E] : HahnSeries (Lex (Fin 0 → ℤ)) E ≃ₐ[E] E :=
  (AlgEquiv.ofBijective (Algebra.ofId E (HahnSeries (Lex (Fin 0 → ℤ)) E))
    ⟨(algebraMap E (HahnSeries (Lex (Fin 0 → ℤ)) E)).injective, fun f ↦ ⟨f.coeff 0, by
      ext g
      obtain rfl : g = 0 := Subsingleton.elim _ _
      change (algebraMap E (HahnSeries (Lex (Fin 0 → ℤ)) E) _).coeff 0 = _
      rw [HahnSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single_same]
      rfl⟩⟩).symm

/-- The isomorphism `p2W_lexZero` is the constant term. -/
theorem p2W_lexZero_apply (E : Type u) [Field E] (f : HahnSeries (Lex (Fin 0 → ℤ)) E) :
    p2W_lexZero E f = f.coeff 0 := by
  rw [p2W_lexZero, AlgEquiv.symm_apply_eq]
  ext g
  obtain rfl : g = 0 := Subsingleton.elim _ _
  change _ = (algebraMap E (HahnSeries (Lex (Fin 0 → ℤ)) E) _).coeff 0
  rw [HahnSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single_same]
  rfl

/-- **The Hahn series on `ℤ^m` with the lexicographic order are the `m`-fold iterated Laurent
series**, as an isomorphism of `E`-algebras. -/
def p2W_lexTower (E : Type u) [Field E] :
    (m : ℕ) → HahnSeries (Lex (Fin m → ℤ)) E ≃ₐ[E] (p2W_tower E m).K
  | 0 => p2W_lexZero E
  | m + 1 => (p2W_laurentStep E m).trans (p2W_coeffEquiv ℤ (p2W_lexTower E m))

/-- The isomorphism preserves all coefficients. -/
theorem p2W_lexTower_coeff (E : Type u) [Field E] :
    ∀ (m : ℕ) (f : HahnSeries (Lex (Fin m → ℤ)) E) (g : Fin m → ℤ),
      p2W_towerCoeff E m (p2W_lexTower E m f) g = f.coeff (toLex g)
  | 0, f, g => by
    refine (p2W_lexZero_apply E f).trans (congrArg f.coeff ?_)
    exact Subsingleton.elim _ _
  | m + 1, f, g => by
    refine (p2W_lexTower_coeff E m ((p2W_laurentStep E m f).coeff (g 0))
      fun j ↦ g j.succ).trans ?_
    rw [p2W_laurentStep_coeff]
    exact congrArg f.coeff (congrArg toLex (Fin.cons_self_tail g))

/-- The isomorphism sends the variables to the variables. -/
theorem p2W_lexTower_var (E : Type u) [Field E] :
    ∀ (m : ℕ) (j : Fin m),
      p2W_lexTower E m (HahnSeries.single (p2R_lexUnit j) 1) = p2W_towerVar E m j
  | 0, j => j.elim0
  | m + 1, j => by
    have hC : ∀ (n : ℤ) (a : HahnSeries (Lex (Fin m → ℤ)) E),
        p2W_coeffEquiv ℤ (p2W_lexTower E m) (HahnSeries.single n a) =
          HahnSeries.single n (p2W_lexTower E m a) := by
      intro n a
      ext k
      rw [p2W_coeffEquiv_coeff]
      by_cases hk : k = n
      · subst hk
        rw [HahnSeries.coeff_single_same, HahnSeries.coeff_single_same]
      · rw [HahnSeries.coeff_single_of_ne hk, HahnSeries.coeff_single_of_ne hk, map_zero]
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · change p2W_coeffEquiv ℤ (p2W_lexTower E m) (p2W_laurentStep E m _) = _
      rw [(p2W_laurentStep_var E m).1, hC, map_one]
      rfl
    · change p2W_coeffEquiv ℤ (p2W_lexTower E m) (p2W_laurentStep E m _) = _
      rw [(p2W_laurentStep_var E m).2 j, HahnSeries.C_apply, hC, p2W_lexTower_var E m j]
      rfl

/-- **The angular ring of the formal convention is the iterated Laurent series field**
(App. I l.348-354). For every field `E` and every `m`, the Hahn series on `ℤ^m` with the
lexicographic order (stage P2R) are isomorphic as an `E`-algebra to the field
`E((z_{m-1}))⋯((z_0))` obtained by adjoining Laurent series `m` times, by an isomorphism that

1. preserves the coefficient of every monomial `z_0^{g_0} ⋯ z_{m-1}^{g_{m-1}}`,
2. sends the variables to the variables, and
3. is the only map with property 1.

The variable `z_0` (compared first in the lexicographic order) is the outermost one. -/
theorem p2W_iterated_laurent (E : Type u) [Field E] (m : ℕ) :
    ∃ Φ : HahnSeries (Lex (Fin m → ℤ)) E ≃ₐ[E] (p2W_tower E m).K,
      (∀ f g, p2W_towerCoeff E m (Φ f) g = f.coeff (toLex g)) ∧
      (∀ j, Φ (HahnSeries.single (p2R_lexUnit j) 1) = p2W_towerVar E m j) ∧
      ∀ Ψ : HahnSeries (Lex (Fin m → ℤ)) E → (p2W_tower E m).K,
        (∀ f g, p2W_towerCoeff E m (Ψ f) g = f.coeff (toLex g)) → ∀ f, Ψ f = Φ f :=
  ⟨p2W_lexTower E m, p2W_lexTower_coeff E m, p2W_lexTower_var E m, fun Ψ hΨ f ↦
    p2W_towerCoeff_injective E m (funext fun g ↦ by rw [hΨ, p2W_lexTower_coeff])⟩

/-- **The integrands of the formal convention** `E((z))((ξ - c))` are the Laurent series in `ξ - c`
over the iterated Laurent series field in the angular variables, and the angular integral is the
constant term in `z_0, …, z_{m-1}`, coefficientwise in `ξ - c`:
`[(ξ-c)^n] ⟨Φ⟩_m = [z_0^0 ⋯ z_{m-1}^0] [(ξ-c)^n] Φ`. -/
theorem p2W_formal_mean_tower {E : Type u} [Field E] {m : ℕ} (c : E)
    (f : LaurentSeries (p2W_tower E m).K) (n : ℤ) :
    HahnSeries.coeff (p2R_mean (p2R_formalInt E m c)
        (p2R_toFormal c ((p2W_coeffEquiv ℤ (p2W_lexTower E m)).symm f)) : HahnSeries ℤ E) n =
      p2W_towerCoeff E m (f.coeff n) 0 := by
  rw [p2R_formal_mean_coeff]
  have h := p2W_lexTower_coeff E m (((p2W_coeffEquiv ℤ (p2W_lexTower E m)).symm f).coeff n) 0
  rw [← p2W_coeffEquiv_coeff, AlgEquiv.apply_symm_apply] at h
  exact h.symm

end

end Ising3D
