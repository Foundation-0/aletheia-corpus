/- Reading edition
Defines control templates with base and step factors over a group action, assembles block
and combined tensors, and shows orbit sums collapse under a transitive permutation family.
-/

module
public import P.Auxiliary.A.AdmissibleFlagStateEncoding

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.GroupTensor
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {H G StepIndex IsPlaneNorm L Y P : Type} [Fintype H] [Fintype G] [Fintype StepIndex] [Fintype IsPlaneNorm] [Fintype L] [Fintype Y]
  [Fintype P] {κ : ℕ}

def incidentEdge2 (fl : G → Equiv.Perm H) (v : H) (p : Bool × G) : H × G := (cond p.1 ((fl p.2)⁻¹ v) v, p.2)

structure ControlTemplate (H G IsPlaneNorm L Y : Type) where
  checkPoly : ((TriBits ⊕ IsPlaneNorm) ⊕ H × L → F) → LaurentPoly
  stepPoly : H → ((TriBits ⊕ IsPlaneNorm) ⊕ L ⊕ (Bool × G) × Y → F) → LaurentPoly
  good : ∀ c y, c fail ≠ 1 → checkPoly (Sum.elim c y) = 1

variable (T : ControlTemplate H G IsPlaneNorm L Y) (fl : G → Equiv.Perm H)

def ControlTemplate.matrixBlock (c : TriBits ⊕ IsPlaneNorm → F) (x : H × L → F) (u : (H × G) × Y → F) : LaurentPoly :=
  T.checkPoly (Sum.elim c x) * ∏ v, T.stepPoly v (Sum.elim c (Sum.elim (fun l => x (v, l)) fun p => u (incidentEdge2 fl v p.1, p.2)))
def ControlTemplate.combinedTensor (κ : ℕ) (s : TriState) (X : StepIndex → H × L → F) : LaurentPoly :=
  ∑ c : StepIndex → TriBits ⊕ IsPlaneNorm → F, indicator2 (AdmissibleFlags κ s c) * ∏ b, ∑ u, T.matrixBlock fl (c b) (X b) u

def ControlTemplate.slotCompression (c : StepIndex → TriBits ⊕ IsPlaneNorm → F) (sl : Fin (2 * κ) → H × L → F) : LaurentPoly :=
  ∑ y : StepIndex × H × L → F, indicator2 ((∀ q : StepIndex × H × L, c q.1 fail ≠ 1 → y q = 0) ∧
    ∀ i : Fin (2 * κ), sl i = valueAtRank (fun b => c b fail = 1) (fun b p => y (b, p)) i) *
      ∏ b, T.checkPoly (Sum.elim (c b) fun p => y (b, p))

lemma ControlTemplate.slot_compression_eq {c : StepIndex → TriBits ⊕ IsPlaneNorm → F} (h : AdmissibleFlags κ none c) (X : StepIndex → H × L → F) :
    T.slotCompression (κ := κ) c (fun i => valueAtRank (fun b => c b fail = 1) X i) = ∏ b, T.checkPoly (Sum.elim (c b) (X b)) := by
  classical
  let _ : Val := Val.empty2
  have key : ∀ y : StepIndex × H × L → F, ((∀ q : StepIndex × H × L, c q.1 fail ≠ 1 → y q = 0) ∧
      ∀ i : Fin (2 * κ), valueAtRank (fun b => c b fail = 1) X i = valueAtRank (fun b => c b fail = 1) (fun b p => y (b, p)) i) ↔
      y = fun q => if c q.1 fail = 1 then X q.1 q.2 else 0 := by
    intro y
    constructor
    · rintro ⟨h0, hp⟩
      funext q
      obtain ⟨b, p⟩ := q
      by_cases hb : c b fail = 1
      · have hi := hp ⟨growthRate (fun b => c b fail = 1) b, (rank_lt_card (S := fun b => c b fail = 1) hb).trans_le (by convert h.fail_count_le)⟩
        simp only [compact_at_rank (S := fun b => c b fail = 1) hb] at hi
        simp [hb, hi]
      · simp [hb, h0 (b, p) hb]
    · rintro rfl
      refine ⟨fun q hq => by simp [hq], fun i => funext fun p => ?_⟩
      rw [compact_apply_comm, compact_apply_comm]
      exact congrFun (compact_congr fun j hj => by simp [hj]) _
  simp only [ControlTemplate.slotCompression, key, sum_indicator_eq_mul_right]
  refine Finset.prod_congr rfl fun b _ => ?_
  by_cases hb : c b fail = 1
  · simp [hb]
  · rw [T.good _ _ hb, T.good _ _ hb]

abbrev LayeredLayout (κ : ℕ) (H StepIndex IsPlaneNorm L P : Type) := StepIndex × (TriBits ⊕ IsPlaneNorm) ⊕ Fin (2 * κ) × H × L ↪ P

variable (e : LayeredLayout κ H StepIndex IsPlaneNorm L P)
def ControlTemplate.embeddedSlotCompression (Θ : P → F) : LaurentPoly :=
  indicator2 (∀ p, (¬ ∃ a, e a = p) → Θ p = 0) * (indicator2 (AdmissibleFlags κ none fun b k => Θ (e (.inl (b, k)))) *
    T.slotCompression (fun b k => Θ (e (.inl (b, k)))) fun i p => Θ (e (.inr (i, p))))
def ControlTemplate.branchSpace (v : H) (Θ : P → F) (x : StepIndex → L → F) (w : StepIndex → (Bool × G) × Y → F) : LaurentPoly :=
  indicator2 (∀ i : Fin (2 * κ), (fun l => Θ (e (.inr (i, v, l)))) = valueAtRank (fun b => Θ (e (.inl (b, fail))) = 1) x i) *
    ∏ b, T.stepPoly v (Sum.elim (fun k => Θ (e (.inl (b, k)))) (Sum.elim (x b) (w b)))

lemma ControlTemplate.ring (X : StepIndex → H × L → F) :
    ∑ u : StepIndex → (H × G) × Y → F, ∑ Θ : P → F, T.embeddedSlotCompression e Θ *
      ∏ v, T.branchSpace e v Θ (fun b l => X b (v, l)) (fun b p => u b (incidentEdge2 fl v p.1, p.2)) = T.combinedTensor fl κ none X := by
  classical
  let _ : Val := Val.empty2
  let Ψ : (StepIndex → TriBits ⊕ IsPlaneNorm → F) → (Fin (2 * κ) → H × L → F) → LaurentPoly := fun c sl =>
    indicator2 (sl = fun i : Fin (2 * κ) => valueAtRank (fun b => c b fail = 1) X i) * (indicator2 (AdmissibleFlags κ none c) * (T.slotCompression c sl *
      ∏ b, ∑ w : (H × G) × Y → F, ∏ v,
        T.stepPoly v (Sum.elim (c b) (Sum.elim (fun l => X b (v, l)) fun p => w (incidentEdge2 fl v p.1, p.2)))))
  have hS : ∀ (S : StepIndex → Prop) (sl : Fin (2 * κ) → H × L → F),
      (∀ v : H, ∀ i : Fin (2 * κ), (fun l => sl i (v, l)) = valueAtRank S (fun b l => X b (v, l)) i) ↔
        sl = fun i : Fin (2 * κ) => valueAtRank S X i := by
    intro S sl
    simp only [funext_iff, compact_apply_comm, Prod.forall]
    exact ⟨fun h i v l => h v i l, fun h v i l => h i v l⟩
  have hU : ∀ c : StepIndex → TriBits ⊕ IsPlaneNorm → F, (∑ u : StepIndex → (H × G) × Y → F, ∏ v, ∏ b,
      T.stepPoly v (Sum.elim (c b) (Sum.elim (fun l => X b (v, l)) fun p => u b (incidentEdge2 fl v p.1, p.2)))) =
      ∏ b, ∑ w : (H × G) × Y → F, ∏ v,
        T.stepPoly v (Sum.elim (c b) (Sum.elim (fun l => X b (v, l)) fun p => w (incidentEdge2 fl v p.1, p.2))) := fun c =>
    (Finset.sum_congr rfl fun u _ => Finset.prod_comm).trans
      (sum_prod_pi (X := fun _ : StepIndex => (H × G) × Y → F) fun b w => ∏ v,
        T.stepPoly v (Sum.elim (c b) (Sum.elim (fun l => X b (v, l)) fun p => w (incidentEdge2 fl v p.1, p.2))))
  have hA : ∀ Θ : P → F, ∑ u : StepIndex → (H × G) × Y → F, T.embeddedSlotCompression e Θ *
      ∏ v, T.branchSpace e v Θ (fun b l => X b (v, l)) (fun b p => u b (incidentEdge2 fl v p.1, p.2)) =
      indicator2 (∀ p, (¬ ∃ a, e a = p) → Θ p = 0) *
        Ψ (fun b k => Θ (e (.inl (b, k)))) fun i p => Θ (e (.inr (i, p))) := by
    intro Θ
    rw [← Finset.mul_sum]
    simp only [ControlTemplate.branchSpace, Finset.prod_mul_distrib, prod_boolIndicator]
    rw [← Finset.mul_sum, hU (fun b k => Θ (e (.inl (b, k)))),
      bool_indicator_congr (hS (fun b => Θ (e (.inl (b, fail))) = 1) fun i p => Θ (e (.inr (i, p))))]
    simp only [Ψ, ControlTemplate.embeddedSlotCompression]
    ring
  have hD : ∀ c : StepIndex → TriBits ⊕ IsPlaneNorm → F, ∑ sl, Ψ c sl = indicator2 (AdmissibleFlags κ none c) * ∏ b, ∑ u, T.matrixBlock fl (c b) (X b) u := by
    intro c
    simp only [Ψ, sum_indicator_eq_mul_right]
    by_cases h : AdmissibleFlags κ none c
    · rw [T.slot_compression_eq h X]
      congr 1
      simp only [ControlTemplate.matrixBlock, ← Finset.mul_sum, Finset.prod_mul_distrib]
    · rw [bool_indicator_of_false h, zero_mul, zero_mul]
  rw [Finset.sum_comm]
  calc _ = ∑ Θ : P → F, indicator2 (∀ p, (¬ ∃ a, e a = p) → Θ p = 0) *
        Ψ (fun b k => Θ (e (.inl (b, k)))) (fun i p => Θ (e (.inr (i, p)))) :=
        Finset.sum_congr rfl fun Θ _ => hA Θ
    _ = ∑ a : StepIndex × (TriBits ⊕ IsPlaneNorm) ⊕ Fin (2 * κ) × H × L → F,
        Ψ (fun b k => a (.inl (b, k))) (fun i p => a (.inr (i, p))) :=
        sum_indicator_injective_extend (0 : F) e e.injective fun a => Ψ (fun b k => a (.inl (b, k))) fun i p => a (.inr (i, p))
    _ = ∑ c' : StepIndex × (TriBits ⊕ IsPlaneNorm) → F, ∑ sl' : Fin (2 * κ) × H × L → F,
        Ψ (fun b k => c' (b, k)) (fun i p => sl' (i, p)) := sum_sum_type_fun _
    _ = ∑ c' : StepIndex × (TriBits ⊕ IsPlaneNorm) → F, ∑ sl, Ψ (fun b k => c' (b, k)) sl :=
        Finset.sum_congr rfl fun c' _ => sum_uncurry fun sl => Ψ (fun b k => c' (b, k)) sl
    _ = ∑ c, ∑ sl, Ψ c sl := sum_uncurry fun c => ∑ sl, Ψ c sl
    _ = T.combinedTensor fl κ none X := Finset.sum_congr rfl fun c _ => hD c

def IsTransitive (fl : G → Equiv.Perm H) : Prop := ∀ Q : H → Prop, (∀ v i, Q (fl i v) ↔ Q v) → ∀ v v', Q v → Q v'

lemma sum_orbit_constant_eq {Z : Type} [Fintype Z] [Nonempty H] {fl : G → Equiv.Perm H} (h : IsTransitive fl) (i₀ : G) (f : H → Z → LaurentPoly) :
    ∑ θ : H × G → Z, ∏ v, (indicator2 (∀ p, θ (incidentEdge2 fl v p) = θ (incidentEdge2 fl v (false, i₀))) * f v (θ (incidentEdge2 fl v (false, i₀)))) =
      ∑ y, ∏ v, f v y := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty H›
  symm
  refine Fintype.sum_of_injective (fun y _ => y) (fun a b h => congrFun h (v₀, i₀)) _ _ ?_ ?_
  · intro θ hθ
    by_contra hNonzero
    apply hθ
    have hThetaShiftConstant : ∀ v p, θ (incidentEdge2 fl v p) = θ (incidentEdge2 fl v (false, i₀)) := fun v =>
      of_indicator_ne_zero (left_ne_zero_of_mul (Finset.prod_ne_zero_iff.1 hNonzero v (Finset.mem_univ _)))
    have he : ∀ v i, θ (v, i) = θ (v, i₀) := fun v i => hThetaShiftConstant v (false, i)
    have hq : ∀ v, θ (v, i₀) = θ (v₀, i₀) := by
      refine fun v => h (fun w => θ (w, i₀) = θ (v₀, i₀)) (fun v i => ?_) v₀ v rfl
      have h1 := hThetaShiftConstant (fl i v) (true, i)
      simp only [incidentEdge2, Bool.cond_true, Bool.cond_false, Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h1
      rw [← h1, he v i]
    refine ⟨θ (v₀, i₀), funext fun q => ?_⟩
    obtain ⟨v, i⟩ := q
    rw [he v i, hq v]
  · intro y
    simp [bool_indicator_of_true]

end
end AuxiliaryTheory.SignedSumProduct.GroupTensor
