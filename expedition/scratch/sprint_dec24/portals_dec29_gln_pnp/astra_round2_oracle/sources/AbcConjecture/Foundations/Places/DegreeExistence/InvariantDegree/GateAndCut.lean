module

public import AbcConjecture.Foundations.Places.DegreeExistence.InvariantDegree.WordMonoid
public import AbcConjecture.Foundations.Places.DegreeExistence.Cycle

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.InvariantDegree
open Arith

variable {A : Arith} {ι κ μ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

theorem sumLogRowSupport_smul {q : ℤ} (hq : q ≠ 0) (g : Matrix κ ι ℤ) : sumLogRowSupport (q • g) = sumLogRowSupport g := by
  simp [sumLogRowSupport, hq]

theorem sumLogRowSupport_submatrix (g : Matrix κ ι ℤ) (f : κ' ≃ κ) : sumLogRowSupport (g.submatrix f id) = sumLogRowSupport g :=
  Fintype.sum_equiv f _ _ fun _ => rfl

theorem sumLogRowSupport_fromRows (g : Matrix κ ι ℤ) (g' : Matrix κ' ι ℤ) :
    sumLogRowSupport (Matrix.fromRows g g') = sumLogRowSupport g + sumLogRowSupport g' := by
  simp only [sumLogRowSupport, Fintype.sum_sum_type]; rfl

theorem sumLogRowSupport_fromBlocks (g : Matrix κ ι ℤ) (g' : Matrix κ' ι' ℤ) :
    sumLogRowSupport (Matrix.fromBlocks g 0 0 g') = sumLogRowSupport g + sumLogRowSupport g' := by
  simp [sumLogRowSupport, Finset.card_filter, Fintype.sum_sum_type]
  congr!

theorem sumLogRowSupport_one [DecidableEq ι] : sumLogRowSupport (1 : Matrix ι ι ℤ) = Fintype.card ι * Real.log 2 := by
  have h (k : ι) : (Finset.univ.filter fun i => (1 : Matrix ι ι ℤ) k i ≠ 0) = {k} := by
    ext i; simp [Matrix.one_apply, eq_comm]
  simp only [sumLogRowSupport, h, Finset.card_singleton, Nat.cast_one, one_add_one_eq_two]
  simp

theorem one_injective [DecidableEq ι] : Function.Injective (1 : Matrix ι ι ℤ).mulVec :=
  fun x y e => by simpa using e

structure Gate (A : Arith) : Type 1 where
  {ι : Type}
  {κ₁ : Type}
  {κ₂ : Type}
  [fin : Fintype ι]
  [fin₁ : Fintype κ₁]
  [fin₂ : Fintype κ₂]
  S : A.M.Sub ι
  word : A.Word S
  g : Matrix (κ₁ ⊕ κ₂) ι ℤ
  inj : Function.Injective g.mulVec
  R : ℕ
  one_le : 1 ≤ R
  bound : ∀ k i, (g k i).natAbs ≤ R
attribute [instance] Gate.fin Gate.fin₁ Gate.fin₂

namespace Gate
variable (p p' : Gate A)

theorem word_img : A.Word (img p.g p.S) := word_map _ p.word
def input : Iso A := cls p.S p.word
def output : Iso A :=
  cls (sharp (img p.g p.S)) (word_map _ p.word_img) + cls (flat (img p.g p.S)) (word_comap _ p.word_img)
def val : ℝ := A.tau p.g p.S + A.tau (fstProjMatrix p.κ₁ p.κ₂) (img p.g p.S) - FiniteLengthSystem.lg p.S * Real.log p.R - sumLogRowSupport p.g

def scale (q : ℕ) (hq : 1 ≤ q) : Gate A where
  S := p.S
  word := p.word
  g := (q : ℤ) • p.g
  inj x y h := p.inj (by
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec] at h
    exact smul_right_injective _ (by omega) h)
  R := q * p.R
  one_le := Nat.mul_pos hq p.one_le
  bound k i := by
    rw [Matrix.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left q (p.bound k i)

theorem output_scale (q : ℕ) (hq : 1 ≤ q) : (p.scale q hq).output = p.output := by
  have h : img ((q : ℤ) • p.g) p.S = img p.g p.S := img_smul (by omega) _ _
  exact congrArg₂ _ (cls_congr (congrArg _ h) _ _) (cls_congr (congrArg _ h) _ _)

theorem val_scale (q : ℕ) (hq : 1 ≤ q) : (p.scale q hq).val = p.val := by
  have hq' : (q : ℤ) ≠ 0 := by omega
  have hR := p.one_le
  change A.tau ((q : ℤ) • p.g) p.S + A.tau (fstProjMatrix p.κ₁ p.κ₂) (img ((q : ℤ) • p.g) p.S) -
    FiniteLengthSystem.lg p.S * Real.log (q * p.R : ℕ) - sumLogRowSupport ((q : ℤ) • p.g) = _
  rw [tau_smul hq p.inj p.word, img_smul hq', sumLogRowSupport_smul hq', Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity), val]
  ring

abbrev rows : (p.κ₁ ⊕ p.κ₂) ⊕ p'.κ₁ ⊕ p'.κ₂ ≃ (p.κ₁ ⊕ p'.κ₁) ⊕ p.κ₂ ⊕ p'.κ₂ := .sumSumSumComm _ _ _ _

theorem inj_add : Function.Injective ((Matrix.fromBlocks p.g 0 0 p'.g).submatrix (p.rows p').symm id).mulVec := by
  intro x y h
  have h' : (Matrix.fromBlocks p.g 0 0 p'.g).mulVec x = (Matrix.fromBlocks p.g 0 0 p'.g).mulVec y :=
    (p.rows p').symm.surjective.injective_comp_right h
  simp only [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add] at h'
  rw [← Sum.elim_comp_inl_inr x, ← Sum.elim_comp_inl_inr y, p.inj (congrArg (· ∘ Sum.inl) h'),
    p'.inj (congrArg (· ∘ Sum.inr) h')]

def add (h : p'.R = p.R) : Gate A where
  S := subDirectSum p.S p'.S
  word := word_osum_of_word p.word p'.word
  g := (Matrix.fromBlocks p.g 0 0 p'.g).submatrix (p.rows p').symm id
  inj := p.inj_add p'
  R := p.R
  one_le := p.one_le
  bound := by
    rintro ((k | k) | (k | k)) (i | i)
    exacts [p.bound _ _, Nat.zero_le _, Nat.zero_le _, h ▸ p'.bound _ _,
      p.bound _ _, Nat.zero_le _, Nat.zero_le _, h ▸ p'.bound _ _]

theorem img_add (h : p'.R = p.R) :
    img (p.add p' h).g (p.add p' h).S = perm (p.rows p') (subDirectSum (img p.g p.S) (img p'.g p'.S)) :=
  (img_submatrix _ _ _).trans (congrArg _ (img_fromBlocks _ _ _ _))

theorem output_add (h : p'.R = p.R) : (p.add p' h).output = p.output + p'.output := by
  rw [output, output, output, add_add_add_comm]
  refine congrArg₂ _ (cls_congr ?_ _ _) (cls_congr ?_ _ _)
  · rw [img_add]; exact sharp_interleave _ _
  · rw [img_add]; exact flat_interleave _ _

theorem fstProjMatrix_add : fstProjMatrix (p.κ₁ ⊕ p'.κ₁) (p.κ₂ ⊕ p'.κ₂) =
    (Matrix.fromBlocks (fstProjMatrix p.κ₁ p.κ₂) 0 0 (fstProjMatrix p'.κ₁ p'.κ₂)).submatrix (Equiv.refl _).symm (p.rows p').symm := by
  ext (i | i) ((j | j) | (j | j)) <;> simp [fstProjMatrix]
  all_goals congr 1; simp

theorem val_add (h : p'.R = p.R) : (p.add p' h).val = p.val + p'.val := by
  have h₁ : A.tau (p.add p' h).g (p.add p' h).S = A.tau p.g p.S + A.tau p'.g p'.S := by
    rw [← tau_fromBlocks_directSum _ _ p.word p'.word, ← tau_perm (.refl _) (p.rows p'), perm_refl]; rfl
  have h₂ : A.tau (fstProjMatrix _ _) (img (p.add p' h).g (p.add p' h).S) =
      A.tau (fstProjMatrix _ _) (img p.g p.S) + A.tau (fstProjMatrix _ _) (img p'.g p'.S) := by
    rw [img_add, ← tau_fromBlocks_directSum _ _ p.word_img p'.word_img, ← tau_perm (p.rows p') (.refl _), ← fstProjMatrix_add]; rfl
  have h₃ : FiniteLengthSystem.lg (p.add p' h).S = FiniteLengthSystem.lg p.S + FiniteLengthSystem.lg p'.S := FiniteLengthSystem.length_oplus _ _
  have h₄ : sumLogRowSupport (p.add p' h).g = sumLogRowSupport p.g + sumLogRowSupport p'.g :=
    (sumLogRowSupport_submatrix _ _).trans (sumLogRowSupport_fromBlocks _ _)
  have h₅ : (p.add p' h).R = p.R := rfl
  rw [val, val, val, h₁, h₂, h₃, h₄, h₅, h]
  ring

end Gate

def HasOperationsOfValue (a b : Iso A) (v : ℝ) : Prop := ∃ p : Gate A, p.input = a ∧ p.output = b ∧ v ≤ p.val

theorem HasOperationsOfValue.mono {a b : Iso A} {v v' : ℝ} (h : HasOperationsOfValue a b v) (hv : v' ≤ v) : HasOperationsOfValue a b v' := by
  obtain ⟨p, h₁, h₂, h₃⟩ := h
  exact ⟨p, h₁, h₂, hv.trans h₃⟩

theorem HasOperationsOfValue.add {a b a' b' : Iso A} {v v' : ℝ} (h : HasOperationsOfValue a b v) (h' : HasOperationsOfValue a' b' v') : HasOperationsOfValue (a + a') (b + b') (v + v') := by
  obtain ⟨p, rfl, rfl, h⟩ := h
  obtain ⟨p', rfl, rfl, h'⟩ := h'
  have hR : (p'.scale p.R p.one_le).R = (p.scale p'.R p'.one_le).R := mul_comm _ _
  refine ⟨(p.scale p'.R p'.one_le).add (p'.scale p.R p.one_le) hR, rfl, ?_, ?_⟩
  · rw [Gate.output_add, Gate.output_scale, Gate.output_scale]
  · rw [Gate.val_add, Gate.val_scale, Gate.val_scale]
    exact add_le_add h h'

theorem HasOperationsOfValue.img {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} (h : A.Word S) :
    HasOperationsOfValue (cls S h) (cls (img g S) (word_map _ h)) (A.tau g S - FiniteLengthSystem.lg S * Real.log (supNorm g) - sumLogRowSupport g) := by
  set g' : Matrix (κ ⊕ Empty) ι ℤ := Matrix.fromRows g 0 with hg'
  have hp : fstProjMatrix κ Empty * g' = g := by
    ext k i; simp [Matrix.mul_apply, fstProjMatrix, hg']
  refine ⟨⟨S, h, g', fun x y e => hg ?_, max 1 (supNorm g), le_max_left _ _, ?_⟩, rfl, ?_, ?_⟩
  · rw [← hp, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e]
  · rintro (k | k) i
    · exact le_max_of_le_right (Finset.le_sup (f := fun p : κ × ι => (g p.1 p.2).natAbs) (Finset.mem_univ (k, i)))
    · exact k.elim
  · rw [Gate.output, cls_of_isEmpty (S := flat _), add_zero]
    exact cls_congr ((img_mul _ g' S).symm.trans (congrArg (Arith.img · S) hp)) _ _
  · have h₁ := tau_mul_le (fstProjMatrix κ Empty) g' h
    have h₂ : Real.log (max 1 (supNorm g) : ℕ) = Real.log (supNorm g) := by
      rcases supNorm g with _ | n <;> simp
    have h₃ : sumLogRowSupport g' = sumLogRowSupport g := by rw [hg', sumLogRowSupport_fromRows]; simp [sumLogRowSupport]
    rw [hp] at h₁
    change _ ≤ A.tau g' S + A.tau (fstProjMatrix κ Empty) (Arith.img g' S) - FiniteLengthSystem.lg S * Real.log (max 1 (supNorm g) : ℕ) -
      sumLogRowSupport g'
    rw [h₂, h₃]
    linarith

theorem HasOperationsOfValue.cut {S : A.M.Sub (ι ⊕ κ)} (h : A.Word S) :
    HasOperationsOfValue (cls S h) (cls (flat S) (word_comap _ h) + cls (sharp S) (word_map _ h))
      (A.tau (fstProjMatrix ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2) := by
  classical
  refine ⟨⟨S, h, 1, one_injective, 1, le_rfl, fun k i => ?_⟩, rfl, ?_, ?_⟩
  · rw [Matrix.one_apply]; split_ifs <;> simp
  · rw [Gate.output, add_comm]
    exact congrArg₂ _ (cls_congr (congrArg _ (img_one S)) _ _) (cls_congr (congrArg _ (img_one S)) _ _)
  · have h₁ := tau_nonneg (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) h
    change _ ≤ A.tau 1 S + A.tau (fstProjMatrix ι κ) (Arith.img 1 S) - FiniteLengthSystem.lg S * Real.log (1 : ℕ) - sumLogRowSupport 1
    rw [img_one, sumLogRowSupport_one, Nat.cast_one, Real.log_one]
    linarith

theorem HasOperationsOfValue.refl (c : Iso A) : ∃ w, HasOperationsOfValue c c w := by
  classical
  induction c using Iso.ind with | _ ι S h
  have h₁ := HasOperationsOfValue.img one_injective h
  exact ⟨_, cls_congr (img_one S) _ h ▸ h₁⟩

theorem HasOperationsOfValue.zero : HasOperationsOfValue (0 : Iso A) 0 0 := by
  have h₁ := HasOperationsOfValue.cut (A := A) (ι := Empty) (κ := Empty) (S := ⊥) word_bot
  simp only [cls_of_isEmpty, add_zero] at h₁
  exact h₁.mono (by simpa using tau_nonneg _ word_bot)

theorem HasOperationsOfValue.nsmul {a b : Iso A} {v : ℝ} (h : HasOperationsOfValue a b v) (n : ℕ) : HasOperationsOfValue (n • a) (n • b) (n * v) := by
  induction n with
  | zero => simpa using HasOperationsOfValue.zero
  | succ n ih => simpa [succ_nsmul, add_mul] using ih.add h

end AbcFoundations.InvariantDegree
