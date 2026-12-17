/- Reading edition
Uses coprime ideals of scalar-stable elements over a complete base and faithfully flat
descent to obtain simultaneous approximation modulo pairwise generating subalgebras.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace chinese_remainder_holds

section complete

variable {O F E : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field F]
  [Algebra O F] [IsFractionRing O F] [CommRing E] [Algebra F E] [Algebra O E]
  [IsScalarTower O F E]

def scalarStableIdeal (F : Type) [Field F] [Algebra O F] [IsFractionRing O F] [Algebra F E]
    [IsScalarTower O F E] (C : Subalgebra O E) (hC : ∀ e : E, ∃ a : O, a ≠ 0 ∧ a • e ∈ C) :
    Ideal E where
  carrier := {x | ∀ c : F, c • x ∈ C}
  add_mem' {x y} hx hy c := by simpa [smul_add] using C.add_mem (hx c) (hy c)
  zero_mem' c := by simp
  smul_mem' e x hx c := by
    obtain ⟨a, ha, hae⟩ := hC e
    have ha' : algebraMap O F a ≠ 0 := by
      intro h0; exact ha (IsFractionRing.injective O F (by rw [h0, map_zero]))
    have hm := C.mul_mem hae (hx (c / algebraMap O F a))
    rw [← algebraMap_smul F a e, smul_mul_smul_comm, mul_div_cancel₀ c ha'] at hm
    simpa [smul_eq_mul] using hm

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem mem_of_mem_scalarStableIdeal (C : Subalgebra O E) (hC : ∀ e : E, ∃ a : O, a ≠ 0 ∧ a • e ∈ C) {x : E}
    (hx : x ∈ scalarStableIdeal F C hC) : x ∈ C := by
  simpa using hx 1

theorem isIntegral_mod_scalarStableIdeal (hB : Bounded2) (hO : IsAdicComplete (IsLocalRing.maximalIdeal O) O)
    [FiniteDimensional F E] (C : Subalgebra O E) (hC : ∀ e : E, ∃ a : O, a ≠ 0 ∧ a • e ∈ C)
    (x : E) (hx : x ∈ C) : IsIntegral O (Ideal.Quotient.mk (scalarStableIdeal F C hC) x) := by
  set I := scalarStableIdeal F C hC
  have : FiniteDimensional F (E ⧸ I) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ F I).toLinearMap Ideal.Quotient.mk_surjective
  have hfg := hB O F hO (E ⧸ I) (Subalgebra.toSubmodule (C.map (Ideal.Quotient.mkₐ O I))) ?_
  · exact IsIntegral.of_mem_of_fg _ hfg _ ⟨x, hx, rfl⟩
  · intro q hq
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [Ideal.Quotient.eq_zero_iff_mem]
    intro c
    obtain ⟨z, hz, hIdeal⟩ := hq c
    have h1 : Ideal.Quotient.mk I (c • y) = Ideal.Quotient.mk I z := by
      rw [← Ideal.Quotient.mkₐ_eq_mk F, map_smul]
      simpa using hIdeal.symm
    have h2 : c • y - z ∈ I := Ideal.Quotient.eq.mp h1
    simpa using C.add_mem (mem_of_mem_scalarStableIdeal C hC h2) hz

theorem scalarStableIdeal_coprime_of_sup_top (hB : Bounded2) (hO : IsAdicComplete (IsLocalRing.maximalIdeal O) O)
    [FiniteDimensional F E]
    (C C' : Subalgebra O E) (hC : ∀ e : E, ∃ a : O, a ≠ 0 ∧ a • e ∈ C)
    (hC' : ∀ e : E, ∃ a : O, a ≠ 0 ∧ a • e ∈ C') (h : C ⊔ C' = ⊤) :
    IsCoprime (scalarStableIdeal F C hC) (scalarStableIdeal F C' hC') := by
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra hNonzero
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hNonzero
  let _ : Field (E ⧸ m) := Ideal.Quotient.field m
  have key : ∀ (D : Subalgebra O E) (hD : ∀ e : E, ∃ a : O, a ≠ 0 ∧ a • e ∈ D),
      scalarStableIdeal F D hD ≤ m → D ≤ (integralClosure O (E ⧸ m)).comap (Ideal.Quotient.mkₐ O m) := by
    intro D hD hImageNeZero y hy
    have := (isIntegral_mod_scalarStableIdeal hB hO D hD y hy).map (Ideal.Quotient.factorₐ O hImageNeZero)
    exact (mem_integralClosure_iff O _).mpr (by simpa using this)
  have hAllMem5 := sup_le (key C hC (le_sup_left.trans hle)) (key C' hC' (le_sup_right.trans hle))
  rw [h] at hAllMem5
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hIrreducible : algebraMap O F ϖ ≠ 0 := by
    intro h0; exact hϖ.ne_zero (IsFractionRing.injective O F (by rw [h0, map_zero]))
  have hx : IsIntegral O (algebraMap F (E ⧸ m) (algebraMap O F ϖ)⁻¹) := by
    have := hAllMem5 (Algebra.mem_top : algebraMap F E (algebraMap O F ϖ)⁻¹ ∈ ⊤)
    exact (mem_integralClosure_iff O _).mp (by simpa using this)
  have hx' : IsIntegral O (algebraMap O F ϖ)⁻¹ :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom O F (E ⧸ m))
      (algebraMap F (E ⧸ m)).injective).mp hx
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hx'
  apply hϖ.not_isUnit
  refine isUnit_iff_exists_inv.mpr ⟨y, IsFractionRing.injective O F ?_⟩
  rw [map_mul, hy, map_one, mul_inv_cancel₀ hIrreducible]

theorem simultaneous_approximation_of_complete (hB : Bounded2) (hO : IsAdicComplete (IsLocalRing.maximalIdeal O) O)
    [FiniteDimensional F E]
    {ι : Type} [Finite ι] (C : ι → Subalgebra O E)
    (hC : ∀ i (e : E), ∃ a : O, a ≠ 0 ∧ a • e ∈ C i)
    (hp : Pairwise fun i j => C i ⊔ C j = ⊤) (e : ι → E) : ∃ b, ∀ i, b - e i ∈ C i := by
  obtain ⟨b, hb⟩ := Ideal.exists_forall_sub_mem_ideal (I := fun i => scalarStableIdeal F (C i) (hC i))
    (fun i j hij => scalarStableIdeal_coprime_of_sup_top hB hO (C i) (C j) (hC i) (hC j) (hp hij)) e
  exact ⟨b, fun i => mem_of_mem_scalarStableIdeal _ _ (hb i)⟩

end complete

section AuxLemmas16

open TensorProduct

variable {O F E : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field F]
  [Algebra O F] [IsFractionRing O F] [CommRing E] [Algebra F E] [Algebra O E]
  [IsScalarTower O F E]
variable {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O']

omit [IsDomain O] [IsDiscreteValuationRing O]
  [IsDomain O'] [IsDiscreteValuationRing O'] in
theorem mul_mem_baseChange (C : Subalgebra O E) {x y : O' ⊗[O] E}
    (hx : x ∈ (Subalgebra.toSubmodule C).baseChange O')
    (hy : y ∈ (Subalgebra.toSubmodule C).baseChange O') :
    x * y ∈ (Subalgebra.toSubmodule C).baseChange O' := by
  rw [Submodule.baseChange_eq_span] at hx hy ⊢
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨c, hc, rfl⟩ := hx
      obtain ⟨d, hd, rfl⟩ := hy
      apply Submodule.subset_span
      refine ⟨c * d, C.mul_mem hc hd, ?_⟩
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    | zero => simp
    | add y z _ _ h1 h2 => rw [mul_add]; exact Submodule.add_mem _ h1 h2
    | smul r y _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h
  | zero => simp
  | add x z _ _ h1 h2 => rw [add_mul]; exact Submodule.add_mem _ h1 h2
  | smul r x _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h

omit [IsDomain O'] [IsDiscreteValuationRing O'] in
omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem tmul_mem_baseChange (C : Subalgebra O E) (y : O') {c : E} (hc : c ∈ C) :
    y ⊗ₜ[O] c ∈ (Subalgebra.toSubmodule C).baseChange O' := by
  have h : y ⊗ₜ[O] c = y • ((1 : O') ⊗ₜ[O] c) := by rw [smul_tmul', smul_eq_mul, mul_one]
  rw [h, Submodule.baseChange_eq_span]
  exact Submodule.smul_mem _ y (Submodule.subset_span ⟨c, hc, rfl⟩)

variable (O') in
def ext (C : Subalgebra O E) : Subalgebra O' (O' ⊗[O] E) :=
  Submodule.toSubalgebra ((Subalgebra.toSubmodule C).baseChange O')
    (by rw [Algebra.TensorProduct.one_def]; exact tmul_mem_baseChange C 1 C.one_mem)
    (fun _ _ hx hy => mul_mem_baseChange C hx hy)

omit [IsDomain O] [IsDiscreteValuationRing O]
  [IsDomain O'] [IsDiscreteValuationRing O'] in
theorem tmul_mem_ext (C : Subalgebra O E) (y : O') {c : E} (hc : c ∈ C) :
    y ⊗ₜ[O] c ∈ ext O' C :=
  tmul_mem_baseChange C y hc

omit [IsDomain O] [IsDiscreteValuationRing O]
  [IsDomain O'] [IsDiscreteValuationRing O'] in
theorem mem_of_one_tmul_mem_ext [Module.FaithfullyFlat O O'] (C : Subalgebra O E) {x : E}
    (hx : (1 : O') ⊗ₜ[O] x ∈ ext O' C) : x ∈ C := by
  have h : (Submodule.span O {x}).baseChange O' ≤ (Subalgebra.toSubmodule C).baseChange O' := by
    rw [Submodule.baseChange_span, Submodule.span_le]
    rintro _ ⟨y, rfl, rfl⟩
    exact hx
  exact Submodule.baseChange_le_iff.mp h (Submodule.mem_span_singleton_self x)

omit [IsDomain O] [IsDiscreteValuationRing O] [IsDiscreteValuationRing O'] in
theorem exists_nonzero_smul_mem_ext (hinj : Function.Injective (algebraMap O O')) (C : Subalgebra O E)
    (hC : ∀ e : E, ∃ a : O, a ≠ 0 ∧ a • e ∈ C) (z : O' ⊗[O] E) :
    ∃ a : O', a ≠ 0 ∧ a • z ∈ ext O' C := by
  induction z using TensorProduct.inductionOn with
  | tmul y e =>
    obtain ⟨a, ha, hae⟩ := hC e
    refine ⟨algebraMap O O' a, (map_ne_zero_iff _ hinj).mpr ha, ?_⟩
    rw [algebraMap_smul, ← tmul_smul]
    exact tmul_mem_ext C y hae
  | add x z hx hz =>
    obtain ⟨a, ha, hax⟩ := hx
    obtain ⟨b, hb, hbz⟩ := hz
    refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
    have h1 : (a * b) • x = b • (a • x) := by rw [mul_comm, mul_smul]
    have h2 : (a * b) • z = a • (b • z) := mul_smul _ _ _
    rw [smul_add, h1, h2]
    exact add_mem (Subalgebra.smul_mem _ hax b) (Subalgebra.smul_mem _ hbz a)

omit [IsDomain O] [IsDiscreteValuationRing O]
  [IsDomain O'] [IsDiscreteValuationRing O'] in
theorem ext_sup_eq_top_of_sup_eq_top (C C' : Subalgebra O E) (h : C ⊔ C' = ⊤) : ext O' C ⊔ ext O' C' = ⊤ := by
  set S := ext O' C ⊔ ext O' C'
  have hle : C ⊔ C' ≤ (S.restrictScalars O).comap Algebra.TensorProduct.includeRight := by
    refine sup_le (fun c hc => ?_) (fun c hc => ?_)
    · simp only [Subalgebra.mem_comap, Subalgebra.mem_restrictScalars,
        Algebra.TensorProduct.includeRight_apply]
      exact (le_sup_left : ext O' C ≤ S) (tmul_mem_ext C 1 hc)
    · simp only [Subalgebra.mem_comap, Subalgebra.mem_restrictScalars,
        Algebra.TensorProduct.includeRight_apply]
      exact (le_sup_right : ext O' C' ≤ S) (tmul_mem_ext C' 1 hc)
  rw [h] at hle
  have key : ∀ e : E, (1 : O') ⊗ₜ[O] e ∈ S := by
    intro e
    have := hle (Algebra.mem_top : e ∈ (⊤ : Subalgebra O E))
    simpa only [Subalgebra.mem_comap, Subalgebra.mem_restrictScalars,
      Algebra.TensorProduct.includeRight_apply] using this
  have hAllMem5 : ∀ z : O' ⊗[O] E, z ∈ S := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul y e =>
      have := S.smul_mem (key e) y
      rwa [smul_tmul', smul_eq_mul, mul_one] at this
    | add x z hx hz => exact add_mem hx hz
  exact eq_top_iff.mpr fun z _ => hAllMem5 z

theorem inj (hmax : (IsLocalRing.maximalIdeal O).map (algebraMap O O') =
    IsLocalRing.maximalIdeal O') : Function.Injective (algebraMap O O') := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra ha0
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha0 hϖ
  have h0 : algebraMap O O' ϖ ^ n = 0 := by rw [← map_pow, ← hu, map_mul, ha, zero_mul]
  have h1 : algebraMap O O' ϖ = 0 := pow_eq_zero_iff'.mp h0 |>.1
  apply IsDiscreteValuationRing.not_a_field O'
  rw [← hmax, (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ, Ideal.map_span,
    Set.image_singleton, h1, Ideal.span_singleton_eq_bot]

include F in
variable (O E) in
theorem scaleParameter (hmax : (IsLocalRing.maximalIdeal O).map (algebraMap O O') =
    IsLocalRing.maximalIdeal O') {s : O'} (hs : s ≠ 0) :
    IsUnit (algebraMap O' (O' ⊗[O] E) s) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hIsUnit : Irreducible (algebraMap O O' ϖ) := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer, ← hmax,
      (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ, Ideal.map_span,
      Set.image_singleton]
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hs hIsUnit
  have htNeZero : IsUnit (algebraMap O' (O' ⊗[O] E) (algebraMap O O' ϖ)) := by
    rw [← IsScalarTower.algebraMap_apply,
      ← (Algebra.TensorProduct.includeRight : E →ₐ[O] O' ⊗[O] E).commutes]
    refine IsUnit.map _ ?_
    rw [IsScalarTower.algebraMap_apply O F E]
    refine IsUnit.map _ (Ne.isUnit ?_)
    intro h0
    exact hϖ.ne_zero (IsFractionRing.injective O F (by rw [h0, map_zero]))
  have : IsUnit (algebraMap O' (O' ⊗[O] E) (s * u)) := by rw [hu, map_pow]; exact htNeZero.pow n
  rw [map_mul] at this
  exact isUnit_of_mul_isUnit_left this

omit [IsDomain O'] [IsDiscreteValuationRing O'] in
theorem finite_dimensional_tensor_of_fraction_ring (hinj : Function.Injective (algebraMap O O')) [FiniteDimensional F E] (F' : Type)
    [Field F'] [Algebra O' F'] [IsFractionRing O' F'] [Algebra F' (O' ⊗[O] E)]
    [IsScalarTower O' F' (O' ⊗[O] E)] : FiniteDimensional F' (O' ⊗[O] E) := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := F) (M := E)
  refine ⟨⟨s.image (fun v => (1 : O') ⊗ₜ[O] v), ?_⟩⟩
  set V := Submodule.span F' (↑(s.image fun v => (1 : O') ⊗ₜ[O] v) : Set (O' ⊗[O] E))
  have hO : ∀ (a : O) (z : O' ⊗[O] E), a • z = algebraMap O' F' (algebraMap O O' a) • z := by
    intro a z
    rw [algebraMap_smul, algebraMap_smul]
  let P : Submodule F E :=
    { carrier := {e | (1 : O') ⊗ₜ[O] e ∈ V}
      add_mem' := fun {x y} hx hy => by
        simpa only [Set.mem_ofPred_eq, tmul_add] using V.add_mem hx hy
      zero_mem' := by simp only [Set.mem_ofPred_eq, tmul_zero]; exact V.zero_mem
      smul_mem' := fun c e he => by
        obtain ⟨o, t, ht, hc⟩ := IsFractionRing.div_surjective O c
        have hvMem : t ≠ 0 := nonZeroDivisors.ne_zero ht
        have htF : algebraMap O F t ≠ 0 := by
          intro h0; exact hvMem (IsFractionRing.injective O F (by rw [h0, map_zero]))
        have ht' : algebraMap O' F' (algebraMap O O' t) ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective O' F')).mpr
            ((map_ne_zero_iff _ hinj).mpr hvMem)
        have hE : t • (c • e) = o • e := by
          rw [← algebraMap_smul F t (c • e), smul_smul, ← hc, mul_div_cancel₀ _ htF,
            algebraMap_smul]
        have h2 : t • ((1 : O') ⊗ₜ[O] (c • e)) = o • ((1 : O') ⊗ₜ[O] e) := by
          rw [← tmul_smul, ← tmul_smul, hE]
        have h3 : (1 : O') ⊗ₜ[O] (c • e) = (algebraMap O' F' (algebraMap O O' t))⁻¹ •
            (algebraMap O' F' (algebraMap O O' o) • ((1 : O') ⊗ₜ[O] e)) := by
          rw [← hO, ← h2, hO, smul_smul, inv_mul_cancel₀ ht', one_smul]
        show (1 : O') ⊗ₜ[O] (c • e) ∈ V
        rw [h3]
        exact V.smul_mem _ (V.smul_mem _ he) }
  have hP : ∀ e, e ∈ P := by
    intro e
    have hsP : Submodule.span F (s : Set E) ≤ P := by
      rw [Submodule.span_le]
      intro v hMaxIdeal
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hMaxIdeal))
    rw [hs] at hsP
    exact hsP Submodule.mem_top
  rw [eq_top_iff]
  intro z _
  induction z using TensorProduct.inductionOn with
  | tmul y e =>
    have he : (1 : O') ⊗ₜ[O] e ∈ V := hP e
    have h : y ⊗ₜ[O] e = algebraMap O' F' y • ((1 : O') ⊗ₜ[O] e) := by
      rw [algebraMap_smul, smul_tmul', smul_eq_mul, mul_one]
    rw [h]
    exact V.smul_mem _ he
  | add x z hx hz => exact V.add_mem (hx trivial) (hz trivial)

theorem exists_simultaneous_tensor_approximation (hmax : (IsLocalRing.maximalIdeal O).map (algebraMap O O') =
    IsLocalRing.maximalIdeal O')
    (hDense2 : ∀ (n : ℕ) (y : O'), ∃ x, y - algebraMap O O' x ∈ IsLocalRing.maximalIdeal O' ^ n)
    {ι : Type} [Finite ι] (C : ι → Subalgebra O E)
    (hC : ∀ i (e : E), ∃ a : O, a ≠ 0 ∧ a • e ∈ C i) (z : O' ⊗[O] E) :
    ∃ b : E, ∀ i, z - (1 : O') ⊗ₜ[O] b ∈ ext O' (C i) := by
  classical
  cases nonempty_fintype ι
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hProdMem : IsLocalRing.maximalIdeal O' = Ideal.span {algebraMap O O' ϖ} := by
    rw [← hmax, (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ, Ideal.map_span,
      Set.image_singleton]
  induction z using TensorProduct.inductionOn with
  | tmul y e =>
    choose a ha hae using fun i => hC i e
    have b1_2 : ∀ i, (∏ j, a j) • e ∈ C i := by
      intro i
      rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i), mul_comm, mul_smul]
      exact (C i).smul_mem (hae i) _
    have hNonzero : (∏ j, a j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => ha j
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hNonzero hϖ
    obtain ⟨x, hx⟩ := hDense2 n y
    rw [hProdMem, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hx
    obtain ⟨w, hw⟩ := hx
    refine ⟨x • e, fun i => ?_⟩
    have h1 : (1 : O') ⊗ₜ[O] (x • e) = algebraMap O O' x ⊗ₜ[O] e := by
      rw [tmul_smul, smul_tmul', Algebra.smul_def, mul_one]
    have h2 : (w * algebraMap O O' ↑u) ⊗ₜ[O] ((∏ j, a j) • e) =
        (w * algebraMap O O' (ϖ ^ n)) ⊗ₜ[O] e := by
      rw [tmul_smul, smul_tmul', Algebra.smul_def, ← hu, map_mul]
      congr 1
      ring
    have h3 : y ⊗ₜ[O] e - (1 : O') ⊗ₜ[O] (x • e) =
        (w * algebraMap O O' ↑u) ⊗ₜ[O] ((∏ j, a j) • e) := by
      rw [h1, h2, ← sub_tmul, map_pow, hw]
    rw [h3]
    exact tmul_mem_ext (C i) _ (b1_2 i)
  | add hConstReduction hProductReduction h1 h2 =>
    obtain ⟨b2_2, hb1⟩ := h1
    obtain ⟨hExt, hb2⟩ := h2
    refine ⟨b2_2 + hExt, fun i => ?_⟩
    convert add_mem (hb1 i) (hb2 i) using 1
    rw [tmul_add]
    abel

end AuxLemmas16

end chinese_remainder_holds

open TensorProduct

theorem chinese_remainder_holds : ValuationPowerOfCompletionBounds := by
  intro hInvariant hB O F _ _ _ _ _ _ E ι _ _ _ _ _ _ C hC hp e
  obtain ⟨O', _, _, _, _, hcomp, hmax, _, hDense2⟩ := hInvariant O
  have hinj := chinese_remainder_holds.inj (O' := O') hmax
  let g : FractionRing O' →+* O' ⊗[O] E := IsLocalization.lift (M := nonZeroDivisors O')
    (g := algebraMap O' (O' ⊗[O] E))
    fun s => chinese_remainder_holds.scaleParameter O E (F := F) hmax (nonZeroDivisors.ne_zero s.2)
  let _ : Algebra (FractionRing O') (O' ⊗[O] E) := g.toAlgebra
  have _ : IsScalarTower O' (FractionRing O') (O' ⊗[O] E) :=
    IsScalarTower.of_algebraMap_eq fun x => (IsLocalization.lift_eq _ x).symm
  have := chinese_remainder_holds.finite_dimensional_tensor_of_fraction_ring (F := F) (E := E) hinj (FractionRing O')
  obtain ⟨b', hb'⟩ := chinese_remainder_holds.simultaneous_approximation_of_complete (F := FractionRing O') hB hcomp
    (fun i => chinese_remainder_holds.ext O' (C i)) (fun i => chinese_remainder_holds.exists_nonzero_smul_mem_ext hinj (C i) (hC i))
    (fun i j hij => chinese_remainder_holds.ext_sup_eq_top_of_sup_eq_top _ _ (hp hij)) (fun i => (1 : O') ⊗ₜ[O] e i)
  obtain ⟨b, hb⟩ := chinese_remainder_holds.exists_simultaneous_tensor_approximation hmax hDense2 C hC b'
  refine ⟨b, fun i => chinese_remainder_holds.mem_of_one_tmul_mem_ext (O' := O') (C i) ?_⟩
  convert sub_mem (hb' i) (hb i) using 1
  rw [TensorProduct.tmul_sub]
  abel

end ArithmeticCore.SmoothCurveData
