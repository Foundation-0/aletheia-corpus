module

public import AbcConjecture.Foundations.HadamardValuedLattices.ScalarExtension.Descent

@[expose] public section

open scoped BigOperators TensorProduct ENNReal
noncomputable section
namespace AbcFoundations.ScalarExt
open PP FiniteLengthSystem
universe u

variable {K K' : Type} [Field K] [Field K'] [Algebra K K'] {ι κ : Type}

theorem exists_field [Algebra.IsAlgebraic K K'] [Finite ι] [Finite κ] (t : Matrix κ ι K')
    (F₀ : IntermediateField K K') [FiniteDimensional K F₀] :
    ∃ (F : IntermediateField K K') (_ : FiniteDimensional K F) (s : Matrix κ ι F), F₀ ≤ F ∧ s.map F.val = t := by
  let T : Set K' := Set.range fun p : κ × ι => t p.1 p.2
  have : FiniteDimensional K (IntermediateField.adjoin K T) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have mem : ∀ k i, t k i ∈ F₀ ⊔ IntermediateField.adjoin K T := fun k i =>
    (le_sup_right : _ ≤ F₀ ⊔ _) (IntermediateField.subset_adjoin K T ⟨(k, i), rfl⟩)
  exact ⟨F₀ ⊔ .adjoin K T, inferInstance, Matrix.of fun k i => ⟨t k i, mem k i⟩, le_sup_left, rfl⟩

def Defined (M : PP.{u} K) (S : Submodule K' (ι → K' ⊗[K] M.W)) : Prop :=
  ∃ (F : IntermediateField K K') (n : Type) (_ : Fintype n) (_ : DecidableEq n) (b : Module.Basis n K F)
    (X : M.Sub (ι × n)), Descends b S X

theorem Descends.defined {M : PP.{u} K} {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n]
    {b : Module.Basis n K F} {S : Submodule K' (ι → K' ⊗[K] M.W)} {X : M.Sub (ι × n)} (h : Descends b S X) :
    Defined M S := ⟨F, n, _, inferInstance, b, X, h⟩

variable {M : FiniteLengthSystem.{u} K} [Fintype ι] [Fintype κ]

theorem card_pos {F n : Type} [Field F] [Algebra K F] [Fintype n] (b : Module.Basis n K F) :
    (0 : ℝ) < Fintype.card n := by
  have := b.index_nonempty
  exact_mod_cast Fintype.card_pos

theorem exists_len (S : Submodule K' (ι → K' ⊗[K] M.W)) : ∃ r : ℝ,
    ∀ (F : IntermediateField K K') (n : Type) [Fintype n] [DecidableEq n] (b : Module.Basis n K F)
      (X : M.Sub (ι × n)), Descends b S X → lg X = Fintype.card n * r := by
  by_cases hS : Defined M.toPP S
  swap
  · exact ⟨0, fun _ _ _ _ _ _ h => (hS h.defined).elim⟩
  obtain ⟨F₀, n₀, _, _, b₀, X₀, h₀⟩ := hS
  refine ⟨lg (M := M) X₀ / Fintype.card n₀, fun F n _ _ b X h => ?_⟩
  have : FiniteDimensional K F₀ := .of_basis b₀
  have : FiniteDimensional K F := .of_basis b
  let c := Module.finBasis K (F₀ ⊔ F : IntermediateField K K')
  obtain ⟨Y₀, k₀, e₀⟩ := h₀.up (IntermediateField.inclusion le_sup_left) (fun _ => rfl) c
  obtain ⟨Y, k, e⟩ := h.up (IntermediateField.inclusion le_sup_right) (fun _ => rfl) c
  cases k₀.right_unique k
  have := card_pos b₀
  rw [← mul_div_assoc, eq_div_iff this.ne']
  refine mul_left_cancel₀ (card_pos c).ne' ?_
  linear_combination Fintype.card n * e₀ - Fintype.card n₀ * e

def len (S : Submodule K' (ι → K' ⊗[K] M.W)) : ℝ := (exists_len S).choose

theorem Descends.lg_eq {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n] {b : Module.Basis n K F}
    {S : Submodule K' (ι → K' ⊗[K] M.W)} {X : M.Sub (ι × n)} (h : Descends b S X) :
    lg X = Fintype.card n * len S := (exists_len S).choose_spec F n b X h

variable [Algebra.IsAlgebraic K K']

theorem exists_common {S : Submodule K' (ι → K' ⊗[K] M.W)} {T : Submodule K' (κ → K' ⊗[K] M.W)}
    (hS : Defined M.toPP S) (hT : Defined M.toPP T) (t : Matrix κ ι K') :
    ∃ (F : IntermediateField K K') (n : Type) (_ : Fintype n) (_ : DecidableEq n) (b : Module.Basis n K F)
      (X : M.Sub (ι × n)) (Y : M.Sub (κ × n)) (s : Matrix κ ι F),
      Descends b S X ∧ Descends b T Y ∧ s.map (algebraMap F K') = t := by
  obtain ⟨F₁, n₁, _, _, b₁, X₁, h₁⟩ := hS
  obtain ⟨F₂, n₂, _, _, b₂, X₂, h₂⟩ := hT
  have : FiniteDimensional K F₁ := .of_basis b₁
  have : FiniteDimensional K F₂ := .of_basis b₂
  obtain ⟨F, _, s, le, e⟩ := exists_field t (F₁ ⊔ F₂)
  let c := Module.finBasis K F
  obtain ⟨X, hX, -⟩ := h₁.up (IntermediateField.inclusion (le_sup_left.trans le)) (fun _ => rfl) c
  obtain ⟨Y, hY, -⟩ := h₂.up (IntermediateField.inclusion (le_sup_right.trans le)) (fun _ => rfl) c
  exact ⟨F, _, _, inferInstance, c, X, Y, s, hX, hY, e⟩

omit [Algebra.IsAlgebraic K K'] in
theorem defined_baseChange {M : PP.{u} K} (A : M.Sub ι) : Defined M (bc K' A.1) :=
  (Descends.bc (Module.finBasis K (⊥ : IntermediateField K K')) A).defined

theorem isDefinableSystem_scalarExtension (M : FiniteLengthSystem.{u} K) : IsPositivePrimitiveSystem K' (K' ⊗[K] M.W) fun _ => {S | Defined M.toPP S} where
  bot_mem _ _ := (Descends.bot (Module.finBasis K (⊥ : IntermediateField K K'))).defined
  inf_mem hA hB := by
    obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := exists_common hA hB 0
    exact (hX.inf hY).defined
  sup_mem hA hB := by
    obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := exists_common hA hB 0
    exact (hX.sup hY).defined
  map_mem t _ hA := by
    obtain ⟨F, n, _, _, b, X, -, s, hX, -, rfl⟩ := exists_common hA (defined_baseChange ⊥) t
    exact (hX.map s).defined
  comap_mem t _ hB := by
    obtain ⟨F, n, _, _, b, -, Y, s, -, hY, rfl⟩ := exists_common (defined_baseChange ⊥) hB t
    exact (hY.comap s).defined

variable (K') in
def scalarExtensionSystem (M : FiniteLengthSystem.{u} K) : PP.{u} K' := PP.of (K' ⊗[K] M.W) (fun _ => {S | Defined M.toPP S}) (isDefinableSystem_scalarExtension M)

theorem len_mono {S T : (scalarExtensionSystem K' M).Sub ι} (h : S ≤ T) : len (M := M) S.1 ≤ len (M := M) T.1 := by
  obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := exists_common S.2 T.2 0
  have := length_mono₂ ((hX.le_iff hY).1 h)
  rw [hX.lg_eq, hY.lg_eq] at this
  exact le_of_mul_le_mul_left this (card_pos b)

theorem len_map (t : Matrix κ ι K') (S : (scalarExtensionSystem K' M).Sub ι) (T : (scalarExtensionSystem K' M).Sub κ) :
    len (M := M) (S.map t ⊔ T).1 - len (M := M) T.1 = len (M := M) S.1 - len (M := M) (S ⊓ T.comap t).1 := by
  obtain ⟨F, n, _, _, b, X, Y, s, hX, hY, rfl⟩ := exists_common S.2 T.2 t
  have e := congrArg ENNReal.toReal (M.rel_map (regularRepMatrix₂ b s) X Y)
  rw [toReal_rel_of_le le_sup_right, ← M.rel_inf, toReal_rel_of_le inf_le_left, ((hX.map s).sup hY).lg_eq,
    (hX.inf (hY.comap s)).lg_eq, hX.lg_eq, hY.lg_eq, ← mul_sub, ← mul_sub] at e
  exact mul_left_cancel₀ (card_pos b).ne' e

theorem isPreLen_ext (M : FiniteLengthSystem.{u} K) : IsPreLen (scalarExtensionSystem K' M)
    fun S T => ENNReal.ofReal (len (M := M) S.1 - len (M := M) (S ⊓ T).1) where
  rel_of_le h := by rw [inf_eq_left.2 h, sub_self, ENNReal.ofReal_zero]
  rel_inf A B := by rw [← inf_assoc, inf_idem]
  rel_add h h' := by
    rw [inf_eq_right.2 h, inf_eq_right.2 h', inf_eq_right.2 (h.trans h'),
      ← ENNReal.ofReal_add (sub_nonneg.2 (len_mono h')) (sub_nonneg.2 (len_mono h)), sub_add_sub_cancel]
  rel_map t A B := by rw [inf_eq_right.2 le_sup_right, len_map]

variable (K') in
def extPre (M : FiniteLengthSystem.{u} K) : PreLen.{u} K' :=
  PreLen.of (scalarExtensionSystem K' M) (fun S T => ENNReal.ofReal (len (M := M) S.1 - len (M := M) (S ⊓ T).1)) (isPreLen_ext M)

variable (K') in
def bcHom (M : FiniteLengthSystem.{u} K) (ι : Type) [Fintype ι] : BoundedLatticeHom (M.Sub ι) ((extPre K' M).toPP.Sub ι) where
  toFun A := ⟨bc K' A.1, defined_baseChange A⟩
  map_sup' A B := Subtype.ext (baseChange_sub_sup A B)
  map_inf' A B := Subtype.ext (baseChange_inf A B)
  map_top' := Subtype.ext (baseChange_sub_top (M := M.toPP))
  map_bot' := Subtype.ext (baseChange_sub_bot (M := M.toPP))

theorem bcHom_map (t : Matrix κ ι K) (A : M.Sub ι) :
    bcHom K' M κ (A.map t) = (bcHom K' M ι A).map (t.map (algebraMap K K')) := Subtype.ext (baseChange_map₂ t A)

theorem bcHom_comap (t : Matrix κ ι K) (B : M.Sub κ) :
    bcHom K' M ι (B.comap t) = (bcHom K' M κ B).comap (t.map (algebraMap K K')) := Subtype.ext (baseChange_sub_comap t B)

theorem card_mul_rel {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n] {b : Module.Basis n K F}
    {S : (extPre K' M).toPP.Sub ι} {X : M.Sub (ι × n)} (h : Descends b S.1 X) :
    Fintype.card n * ((extPre K' M).rel S ⊥).toReal = lg X := by
  have h₀ : len (M := M) (⊥ : (scalarExtensionSystem K' M).Sub ι).1 = 0 :=
    (mul_eq_zero.1 ((Descends.bot b).lg_eq.symm.trans length_bot₂)).resolve_left (card_pos b).ne'
  have h₁ : len (M := M) (⊥ : (scalarExtensionSystem K' M).Sub ι).1 ≤ len (M := M) S.1 := len_mono (bot_le (a := S))
  rw [h.lg_eq]
  change _ * (ENNReal.ofReal (len (M := M) S.1 - len (M := M) (S ⊓ ⊥).1)).toReal = _
  rw [inf_bot_eq]
  exact congrArg _ ((ENNReal.toReal_ofReal (sub_nonneg.2 h₁)).trans (by rw [h₀, sub_zero]))

theorem rel_bcHom_map {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n] (b : Module.Basis n K F)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    Fintype.card n * ((extPre K' M).rel ((bcHom K' M ι A).map (t.map F.val)) ⊥).toReal =
      lg (M := M) ((Sub.pi fun _ : n => A).map (regularRepMatrix₂ b t)) := card_mul_rel ((Descends.bc b A).map t)

theorem rel_bcHom (A : M.Sub ι) : ((extPre K' M).rel (bcHom K' M ι A) ⊥).toReal = lg A := by
  let b := Module.finBasis K (⊥ : IntermediateField K K')
  refine mul_left_cancel₀ (card_pos b).ne' ?_
  rw [card_mul_rel (S := bcHom K' M ι A) (Descends.bc b A), length_pi₂]
  simp

theorem exists_eq_map (S : (extPre K' M).toPP.Sub ι) :
    ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ) (t : Matrix ι κ K'), S = (bcHom K' M κ A).map t := by
  classical
  obtain ⟨F, n, _, _, b, X, h⟩ := S.2
  exact ⟨ι × n, inferInstance, X, _, Subtype.ext h.eq_map⟩

theorem rel_ne_top (S T : (extPre K' M).toPP.Sub ι) : (extPre K' M).rel S T ≠ ∞ := ENNReal.ofReal_ne_top

end AbcFoundations.ScalarExt
