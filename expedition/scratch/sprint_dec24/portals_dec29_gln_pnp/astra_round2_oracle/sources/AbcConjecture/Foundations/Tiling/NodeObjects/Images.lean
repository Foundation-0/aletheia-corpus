module

public import AbcConjecture.Foundations.Tiling.NodeObjects.Defs
public import AbcConjecture.Foundations.Tiling.NodeObjects.LocalKernels

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling.NodeObjects
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' Z'' W'' V'' : Type} {X : V → Type} {X' : V' → Type} {X'' : V'' → Type}

def glue (a : ∀ v, X v) (b : ∀ v, X' v) : ∀ p, legs X X' p
  | .inl v => a v
  | .inr v => b v

@[simp] theorem glue_inl (a : ∀ v, X v) (b : ∀ v, X' v) (v : V) : glue a b (.inl v) = a v := rfl
@[simp] theorem glue_inr (a : ∀ v, X v) (b : ∀ v, X' v) (v : V') : glue a b (.inr v) = b v := rfl

def glueEquiv (X : V → Type) (X' : V' → Type) : (∀ v, X v) × (∀ v, X' v) ≃ ∀ p, legs X X' p where
  toFun a := glue a.1 a.2
  invFun x := (fun v => x (.inl v), fun v => x (.inr v))
  left_inv _ := rfl
  right_inv x := by funext p; cases p <;> rfl

theorem sum_legs {R : Type} [AddCommMonoid R] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype V']
    [DecidableEq V'] [∀ v, Fintype (X' v)] (H : (∀ p, legs X X' p) → R) :
    ∑ x, H x = ∑ a, ∑ b, H (glue a b) := by
  rw [← (glueEquiv X X').sum_comp, Fintype.sum_prod_type]; rfl

def tens (S : (∀ v, X v) → ℚ) (T : (∀ v, X' v) → ℚ) (x : ∀ p, legs X X' p) : ℚ :=
  S (fun v => x (.inl v)) * T fun v => x (.inr v)

def familyTensor (S : Fam B Z W V X) (T : Fam B Z' W' V' X') : Fam B (Z × Z') (W × W') (V ⊕ V') (legs X X') :=
  fun z w => tens (S (fun b => (z b).1) fun b => (w b).1) (T (fun b => (z b).2) fun b => (w b).2)

theorem fam_ne_zero {T : Fam B Z W V X} : T ≠ 0 ↔ ∃ z w x, T z w x ≠ 0 := by
  simp only [Function.ne_iff, Pi.zero_apply]

theorem tens_ne_zero {S : (∀ v, X v) → ℚ} {T : (∀ v, X' v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) : tens S T ≠ 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hS
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨glue a b, mul_ne_zero ha hb⟩

theorem familyTensor_ne_zero {S : Fam B Z W V X} {T : Fam B Z' W' V' X'} (hS : S ≠ 0) (hT : T ≠ 0) : familyTensor S T ≠ 0 := by
  obtain ⟨z, w, a, ha⟩ := fam_ne_zero.1 hS
  obtain ⟨z', w', b, hb⟩ := fam_ne_zero.1 hT
  exact fam_ne_zero.2 ⟨fun n => (z n, z' n), fun n => (w n, w' n), glue a b, mul_ne_zero ha hb⟩

theorem ofTen_ne_zero {T : (∀ v, X v) → ℚ} : Fam.ofTen B T ≠ 0 ↔ T ≠ 0 := by
  rw [fam_ne_zero, Function.ne_iff]
  exact ⟨fun ⟨_, _, x, h⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨default, default, x, h⟩⟩

theorem ofTen_zero : Fam.ofTen B (0 : (∀ v, X v) → ℚ) = 0 := rfl

variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype Z'] [Fintype Z'']

def stepBy (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (T : Fam B Z W V X) :
    Fam B Z'' W' V X := fun z' w' x => open Classical in
  ∑ z : B → Z, if ∀ b, f b (z b) = z' b then
    (∏ b, c b (z b) (w' b)) * T z (fun b => κ b (z b) (w' b)) x else 0

omit [Fintype Z''] in
theorem step_stepBy (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (T : Fam B Z W V X) :
    (stepBy f κ c T).Step T := ⟨f, κ, c, fun _ _ _ => rfl⟩

omit [Fintype Z''] in
theorem step_iff {S : Fam B Z'' W' V X} {T : Fam B Z W V X} : S.Step T ↔ ∃ f κ c, S = stepBy f κ c T :=
  ⟨fun ⟨f, κ, c, h⟩ => ⟨f, κ, c, funext fun z => funext fun w => funext (h z w)⟩,
    fun ⟨f, κ, c, h⟩ => h ▸ step_stepBy f κ c T⟩

omit [Fintype Z''] in
theorem stepBy_stepBy (f' : B → Z' → Z'') (κ' : B → Z' → W'' → W') (c' : B → Z' → W'' → ℚ) (f : B → Z → Z')
    (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (T : Fam B Z W V X) :
    stepBy f' κ' c' (stepBy f κ c T) = stepBy (fun b z => f' b (f b z)) (fun b z w => κ b z (κ' b (f b z) w))
      (fun b z w => c' b (f b z) w * c b z (κ' b (f b z) w)) T := by
  classical
  funext z'' w'' x
  have pull : ∀ (p : Prop) [Decidable p] (H : (B → Z) → ℚ),
      (if p then ∑ z, H z else 0) = ∑ z, if p then H z else 0 := fun p _ H => by split_ifs <;> simp
  simp only [stepBy, mul_sum, pull]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_eq_single (fun b => f b (z b)) (fun z' _ hz => ?_) (by simp)]
  · simp only [implies_true, ite_true, prod_mul_distrib, mul_assoc]
  · have : ¬∀ b, f b (z b) = z' b := fun h => hz (funext h).symm
    simp [this]

omit [Fintype Z''] in
theorem stepBy_equiv (e : B → Z'' ≃ Z) (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (T : Fam B Z W V X) (z w x) :
    stepBy (fun b => (e b).symm) κ c T z w x =
      (∏ b, c b (e b (z b)) (w b)) * T (fun b => e b (z b)) (fun b => κ b (e b (z b)) (w b)) x := by
  classical
  simp only [stepBy, Equiv.symm_apply_eq, ← funext_iff]
  simp

omit [Fintype Z''] in
theorem stepBy_add (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (S T : Fam B Z W V X) :
    stepBy f κ c (S + T) = stepBy f κ c S + stepBy f κ c T := by
  funext z w x
  simp only [stepBy, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by split_ifs <;> ring

omit [Fintype Z''] in
theorem stepBy_zero (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) :
    stepBy f κ c (0 : Fam B Z W V X) = 0 := by
  funext z w x; simp [stepBy]

theorem stepBy_unit (f : B → Z → Unit) (κ : B → Z → Unit → W) (c : B → Z → Unit → ℚ) (T : Fam B Z W V X) :
    stepBy f κ c T = Fam.ofTen B (T.close (fun b z => κ b z ()) fun b z => c b z ()) := by
  funext z w x; simp [stepBy, Fam.ofTen, Fam.close]

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)]

def fmap (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (T : Fam B Z W V X) : Fam B Z W V'' X'' := fun z w => kernelImage K (T z w)

omit [Fintype Z''] in
theorem stepBy_fmap (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (T : Fam B Z W V X) :
    stepBy f κ c (fmap K T) = fmap K (stepBy f κ c T) := by
  funext z w x
  simp only [stepBy, fmap, kernelImage, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  split_ifs
  · exact sum_congr rfl fun _ _ => by ring
  · simp

def Img (S : Fam B Z'' W' V'' X'') (y' : V'' → P) (T : Fam B Z W V X) (y : V → P) : Prop :=
  S = 0 ∨ ∃ (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (K : (∀ v, X'' v) → (∀ v, X v) → ℚ),
    Loc y' y K ∧ S = fmap K (stepBy f κ c T)

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem fmap_zero (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) : fmap K (0 : Fam B Z W V X) = 0 :=
  funext fun _ => funext fun _ => kernelImage_zero K

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem fmap_add (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (S T : Fam B Z W V X) :
    fmap K (S + T) = fmap K S + fmap K T :=
  funext fun _ => funext fun _ => kernelMap_add K _ _

omit [Fintype Z''] in
theorem familyTensor_stepBy {U : Fam B Z' W'' V'' X''} (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (T : Fam B Z W V X) : familyTensor U (stepBy f κ c T) = stepBy (fun b z => (z.1, f b z.2))
      (fun b z w => (w.1, κ b z.2 w.2)) (fun b z w => c b z.2 w.2) (familyTensor U T) := by
  classical
  funext z w x
  simp only [familyTensor, tens, stepBy, mul_sum]
  rw [← (Equiv.arrowProdEquivProdArrow B (fun _ => Z') (fun _ => Z)).symm.sum_comp, Fintype.sum_prod_type,
    sum_comm]
  refine sum_congr rfl fun z₀ _ => ?_
  rw [sum_eq_single (fun b => (z b).1) (fun z' _ hz => ?_) (by simp)]
  · simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk, Prod.ext_iff, true_and]
    split_ifs <;> ring
  · refine ite_eq_right fun h => hz (funext fun b => ?_)
    exact congrArg Prod.fst (h b)

open Classical in
theorem tens_kernelImage (U : (∀ v, X' v) → ℚ) (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (T : (∀ v, X v) → ℚ) :
    tens U (kernelImage K T) = kernelImage (fun (a : ∀ p, legs X' X'' p) (b : ∀ p, legs X' X p) =>
      (if (fun v => b (.inl v)) = fun v => a (.inl v) then 1 else 0) * K (fun v => a (.inr v)) fun v => b (.inr v))
      (tens U T) := by
  funext a
  simp only [tens, kernelImage, sum_legs, glue_inl, glue_inr, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_eq_single (fun v => a (.inl v)) (fun x _ hx => by simp [show (fun v => x v) ≠ _ from hx]) (by simp)]
  simp [mul_left_comm]

namespace Img
variable {S : Fam B Z'' W'' V'' X''} {T : Fam B Z W V X} {U : Fam B Z' W' V' X'} {y'' : V'' → P} {y : V → P}
  {y' : V' → P}
omit [Fintype Z'']

theorem zero : Img (0 : Fam B Z'' W'' V'' X'') y'' T y := Or.inl rfl

theorem ne_zero (h : Img S y'' T y) (h0 : S ≠ 0) : T ≠ 0 := by
  rintro rfl
  obtain h | ⟨f, κ, c, K, -, h⟩ := h
  · exact h0 h
  · exact h0 (by rw [h, stepBy_zero, fmap_zero])

theorem trans (h : Img S y'' T y) (h' : Img T y U y') : Img S y'' U y' := by
  by_cases h0 : S = 0
  · exact Or.inl h0
  have hT := h.ne_zero h0
  obtain ⟨-, -, x₀, -⟩ := fam_ne_zero.1 hT
  obtain ⟨f, κ, c, K, hK, rfl⟩ := h.resolve_left h0
  obtain ⟨f', κ', c', K', hK', rfl⟩ := h'.resolve_left hT
  rw [stepBy_fmap, stepBy_stepBy]
  exact Or.inr ⟨_, _, _, _, hK.comp hK' x₀, funext fun z => funext fun w => kernelImage_kernelImage ..⟩

theorem of_labelEquiv_kernel (e : B → Z'' ≃ Z) (κ : B → Z → W'' → W) (c : B → Z → W'' → ℚ) {K} (hK : Loc y'' y K)
    (h : ∀ z w x, S z w x = (∏ b, c b (e b (z b)) (w b)) *
      kernelImage K (T (fun b => e b (z b)) fun b => κ b (e b (z b)) (w b)) x) : Img S y'' T y := by
  refine Or.inr ⟨fun b => (e b).symm, κ, c, K, hK, ?_⟩
  funext z w x
  simp only [h, fmap, kernelImage, stepBy_equiv, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem reads (e : Z'' ≃ Z) (κ : W'' → W) {g : (∀ v, X'' v) → ∀ v, X v} (hg : Reads y'' y g)
    (h : ∀ z w x, S z w x = T (fun b => e (z b)) (fun b => κ (w b)) (g x)) : Img S y'' T y := by
  classical
  refine of_labelEquiv_kernel (fun _ => e) (fun _ _ => κ) (fun _ _ _ => 1) (Loc.subst hg) fun z w x => ?_
  simp [h, kernelImage]

theorem of_fmap {K : (∀ v, X'' v) → (∀ v, X v) → ℚ} (hK : Loc y'' y K) : Img (fmap K T) y'' T y :=
  of_labelEquiv_kernel (fun _ => .refl _) (fun _ _ => id) (fun _ _ _ => 1) hK fun _ _ _ => by simp [fmap]

theorem of_step {S : Fam B Z'' W'' V X} (h : S.Step T) : Img S y T y := by
  classical
  obtain ⟨f, κ, c, rfl⟩ := step_iff.1 h
  refine Or.inr ⟨f, κ, c, _, Loc.subst (g := id) fun v _ _ h => h v rfl, ?_⟩
  funext z w x
  simp [fmap, kernelImage]

theorem of_res {Y : V → Type} {S : Fam B Z W V Y} (h : S.Res T) : Img S y T y := by
  obtain ⟨L, h⟩ := h
  have : S = fmap (fun a b => ∏ v, L v (a v) (b v)) T := funext fun z => funext fun w => funext (h z w)
  exact this ▸ of_fmap (Loc.tables y L)

theorem ofTen_res {Y : V → Type} {S : (∀ v, Y v) → ℚ} {T : (∀ v, X v) → ℚ} (h : AbcFoundations.Res S T) :
    Img (Fam.ofTen B S) y (Fam.ofTen B T) y :=
  let ⟨L, h⟩ := h; of_res ⟨L, fun _ _ => h⟩

theorem close (u : B → Z → W) (θ : B → Z → ℚ) : Img (Fam.ofTen B (T.close u θ)) y T y :=
  of_step (step_iff.2 ⟨_, _, _, (stepBy_unit (fun _ _ => ()) (fun b z _ => u b z) (fun b z _ => θ b z) T).symm⟩)

theorem add_split {T' : Fam B Z W V X} (h : Img S y'' (T + T') y) :
    ∃ R R', S = R + R' ∧ Img R y'' T y ∧ Img R' y'' T' y := by
  obtain rfl | ⟨f, κ, c, K, hK, rfl⟩ := h
  · exact ⟨0, 0, by simp, zero, zero⟩
  · exact ⟨_, _, by rw [stepBy_add, fmap_add], Or.inr ⟨f, κ, c, K, hK, rfl⟩, Or.inr ⟨f, κ, c, K, hK, rfl⟩⟩

theorem sum_split {ι : Type} (s : Finset ι) {T : ι → Fam B Z W V X} (h : Img S y'' (∑ i ∈ s, T i) y) :
    ∃ R : ι → Fam B Z'' W'' V'' X'', S = ∑ i ∈ s, R i ∧ ∀ i, Img (R i) y'' (T i) y := by
  classical
  obtain rfl | ⟨f, κ, c, K, hK, rfl⟩ := h
  · exact ⟨0, by simp, fun _ => zero⟩
  refine ⟨fun i => fmap K (stepBy f κ c (T i)), ?_, fun i => Or.inr ⟨f, κ, c, K, hK, rfl⟩⟩
  induction s using Finset.induction_on with
  | empty => simp [stepBy_zero, fmap_zero]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, stepBy_add, fmap_add, ih]

theorem familyTensor_left (h : Img S y'' T y) : Img (familyTensor U S) (Sum.elim y' y'') (familyTensor U T) (Sum.elim y' y) := by
  classical
  obtain rfl | ⟨f, κ, c, K, hK, rfl⟩ := h
  · exact Or.inl (by funext z w x; simp [familyTensor, tens])
  have l : ∀ {E : Type} {Y : E → Type} (w : E → P), Reads (Sum.elim y' w) y'
      fun (a : ∀ p, legs X' Y p) v => a (.inl v) := fun w v a a' H => H (.inl v) rfl
  have r : ∀ {E : Type} {Y : E → Type} (w : E → P), Reads (Sum.elim y' w) w
      fun (a : ∀ p, legs X' Y p) v => a (.inr v) := fun w v a a' H => H (.inr v) rfl
  refine Or.inr ⟨_, _, _, _, ((Loc.subst (g := id) fun v _ _ h => h v rfl).comp_reads (l y) (l y'')).mul
    (hK.comp_reads (r y) (r y'')), Eq.trans ?_ (congrArg _ (familyTensor_stepBy f κ c T))⟩
  funext z w
  exact tens_kernelImage ..

theorem familyTensor_comm : Img (familyTensor T U) (Sum.elim y y') (familyTensor U T) (Sum.elim y' y) :=
  reads (.prodComm ..) Prod.swap (g := fun a => glue (fun v => a (.inr v)) fun v => a (.inl v))
    (fun v a a' H => by rcases v with v | v; exacts [H (.inr v) rfl, H (.inl v) rfl]) fun _ _ _ => mul_comm ..

theorem familyTensor_right [Fintype W'] (h : Img S y'' T y) [Fintype Z''] [Fintype V''] [DecidableEq V'']
    [∀ v, Fintype (X'' v)] : Img (familyTensor S U) (Sum.elim y'' y') (familyTensor T U) (Sum.elim y y') :=
  familyTensor_comm.trans (h.familyTensor_left.trans familyTensor_comm)

end Img

end AbcFoundations.Tiling.NodeObjects
