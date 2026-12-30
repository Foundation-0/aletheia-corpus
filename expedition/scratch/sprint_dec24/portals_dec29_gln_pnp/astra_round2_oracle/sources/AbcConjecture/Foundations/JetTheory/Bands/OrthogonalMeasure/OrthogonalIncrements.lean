module

public import AbcConjecture.Foundations.JetTheory.Bands.OrthogonalMeasure.Resolutions

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.OrthogonalMeasure
open HCone Hadamard Member
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M}

theorem diff_unique {X Y Y' Z : Member a} (h : IsSum X Y Z) (h' : IsSum X Y' Z) : Eqv Y Y' :=
  ⟨h.diff.1.trans h'.diff.1.symm, h.diff.2.trans h'.diff.2.symm⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] (hM : M.mass = 1)
include hM
theorem orth_of_le {P R R' V V' : Member a} (hP : P.Unstable) (hR : R.Unstable) (hV : IsSum P V R)
    (hV' : IsSum P V' R') (h : MemberLe R R') (h' : MemberLe R' ((p : ℝ≥0) • P)) : ipL V V' = ipL V V := by
  have cPR := (sum_compatible_left hV).symm
  have cRV := sum_compatible_right hV
  have cR'V : Compat R' V := (hV.compat_of_isSum_right (sum_compatible_left hV').symm h.compat).symm
  have h₁ := h.memberInner_le_of_le cRV cR'V
  have h₂ := h'.memberInner_le_of_le cR'V (compatible_smul_left hV.1 _)
  have h₃ := rounding_one hM hP hR cPR
  have h₄ := memberInner_sum_right hV (compatible_self P) hV.1.symm
  have h₅ := hV.ipL cPR cRV.symm
  have h₆ := hV.ipL hV.1 (compatible_self V)
  have h₇ := hV'.ipL hV.1 (hV'.compat_of_isSum_right hV.1 cR'V)
  rw [memberInner_smul_left, NNReal.coe_natCast] at h₂
  rw [memberInner_comm V R] at h₅
  rw [memberInner_comm V V']
  rw [h₅, h₄] at h₃
  linarith

theorem exists_res {X P₀ : Member a} {lo : ℝ} {D : Set ℝ} (Q : ℝ → Member a) (hP : P₀.Unstable)
    (base₀ : Compat P₀ X) (base : ∀ t ∈ D, Compat (Q t) X) (compat : ∀ s ∈ D, ∀ t ∈ D, Compat (Q s) (Q t))
    (unstable₂ : ∀ t ∈ D, (Q t).Unstable) (ge : ∀ t ∈ D, MemberLe P₀ (Q t)) (le : ∀ t ∈ D, MemberLe (Q t) ((p : ℝ≥0) • P₀))
    (mono : ∀ s ∈ D, ∀ t ∈ D, s ≤ t → MemberLe (Q s) (Q t)) (bot : ∀ t ∈ D, t < lo → Q t = P₀)
    (top : ∀ t ∈ D, p * lo ≤ t → Q t = (p : ℝ≥0) • P₀)
    (lower : ∀ t ∈ D, MemberLe ((min t (p * lo)).toNNReal • X) (Q t))
    (upper : ∀ t ∈ D, lo ≤ t → MemberLe (Q t) ((p * t).toNNReal • X)) : Nonempty (Res X P₀ lo D) := by
  have hex : ∀ t, ∃ V, t ∈ D → IsSum P₀ V (Q t) := fun t => by
    by_cases h : t ∈ D
    · exact (ge t h).imp fun V hV _ => hV
    · exact ⟨P₀, fun h' => absurd h' h⟩
  choose V hV using hex
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hc : (p : ℝ≥0) - 1 ≠ 0 := (tsub_pos_of_lt hp).ne'
  have cVQ : ∀ s ∈ D, ∀ t ∈ D, Compat (V s) (Q t) := fun s hs t ht =>
    (hV s hs).compat_of_isSum_right (ge t ht).compat (compat s hs t ht)
  exact ⟨{
    E := fun t => ((p : ℝ≥0) - 1)⁻¹ • V t
    Q := Q
    base₀ := base₀
    base := fun t ht => compatible_smul_left ((hV t ht).compat_of_isSum_right base₀ (base t ht)) _
    compatible_base := fun t ht => compatible_smul_left (hV t ht).1.symm _
    compat := fun s hs t ht => ((hV t ht).compat_of_isSum_right (hV s hs).1 (cVQ s hs t ht).symm).symm.smul _ _
    mono := fun s hs t ht h => by
      obtain ⟨W, hW⟩ := mono s hs t ht h
      exact MemberLe.smul ⟨W, isSum_cancel (hV s hs) (hV t ht) hW⟩ _
    orth := fun s hs t ht h => by
      simp only [memberInner_smul_left, memberInner_smul_right]
      rw [orth_of_le hM hP (unstable₂ s hs) (hV s hs) (hV t ht) (mono s hs t ht h) (le t ht)]
    bot := fun t ht h => by
      have h₁ := diff_unique (bot t ht h ▸ hV t ht) (isSum_zero (compatible_self P₀))
      simp [memberInner_smul_left, memberInner_smul_right, memberInner_congr h₁ h₁]
    top := fun t ht h => by
      have h₀ := isSum_smul P₀ 1 ((p : ℝ≥0) - 1)
      rw [Member.one_smul, add_tsub_cancel_of_le hp.le] at h₀
      have h₁ := eqv_smul (diff_unique (top t ht h ▸ hV t ht) h₀) ((p : ℝ≥0) - 1)⁻¹
      rwa [Member.smul_smul, inv_mul_cancel₀ hc, Member.one_smul] at h₁
    sum := fun t ht => by
      rw [Member.smul_smul, mul_inv_cancel₀ hc, Member.one_smul]
      exact hV t ht
    lower := lower
    upper := upper }⟩

end AbcFoundations.JetTheory.OrthogonalMeasure
