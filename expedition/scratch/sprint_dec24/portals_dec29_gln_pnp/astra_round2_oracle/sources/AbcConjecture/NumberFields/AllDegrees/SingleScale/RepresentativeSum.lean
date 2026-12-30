import AbcConjecture.NumberFields.AllDegrees.SingleScale.Implications
import AbcConjecture.NumberFields.AllDegrees.SingleScale.UnitArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality
open AbcNumberFields.E (IVar HatAt)

namespace RepSum

variable {A : Host} {n : ℕ} (S : Window A n)

theorem sumMargin_nonneg : 0 ≤ S.mg := by
  have := S.laws.nonneg
  unfold Window.mg
  positivity

theorem repAt_zero {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] {P : A.FieldPair}
    (hP : P ∈ S.W) (Z : 𝒜 → IVar) {w : σ → 𝒜 → A.O} (hw : FrameAt P w) (p : ℝ) :
    S.RepAt P Z w 0 0 0 p := by
  refine ⟨hw, fun E hE => ?_⟩
  have hpt : S.pt w 0 P E = 0 := by
    have h := (S.cont P hP).jets.smul E (Matrix.of fun α l => P.2 (w α l)) 0 0 hE.1 hw
    rw [zero_smul, zero_smul'] at h
    exact h
  have hred : A.reduceFiltration₂ P 0 = 0 := by
    have h := A.reduceFiltration_smul P 0 0
    rwa [zero_smul', zero_smul'] at h
  rw [hpt, hred, dist_self]

end RepSum

open RepSum in
theorem repSumOf : RepSumOf := by
  intro hMostTorsionFarFromZeros hTr _ hMove A n S 𝒜 σ _ _ _ _ ι _ Z w a y R D e p m hy hR hD hgood
  classical
  have hK := hMostTorsionFarFromZeros S
  have hterm : ∀ i, 0 ≤ D i + S.mg := fun i =>
    add_nonneg ((A.D_nonneg (hy i).1).trans (hy i).2.2) (sumMargin_nonneg S)
  have hsub : ∀ s : Finset ι, ∑ i ∈ s, (D i + S.mg) ≤ S.Dm := fun s =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun i _ _ => hterm i).trans hD
  have key : ∀ s : Finset ι, ∃ x, A.Obj (s.card * R) (∑ i ∈ s, (D i + S.mg)) x ∧
      S.Most (m + s.card * S.lost) fun P => (FrameAt P w ∧ ∀ i, S.RepAt P Z w (a i) (y i) (e i) p) ∧
        S.RepAt P Z w (∑ i ∈ s, a i) x (∑ i ∈ s, (e i + S.tr)) p := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, ⟨Host.Fin'.zero, by simpa using HarderNarasimhan.IsIntegerLabel.zero, by simp [A.D_zero]⟩, ?_⟩
      refine hK.mono hgood (by simp) fun P hP hq => ⟨hq, ?_⟩
      simpa using repAt_zero S hP Z hq.1 p
    | @insert j s hj ih =>
      obtain ⟨x, ⟨fx, lx, dx⟩, hx⟩ := ih
      have hcard : s.card * R ≤ S.Rm :=
        (Nat.mul_le_mul_right R (Finset.card_le_univ s)).trans hR
      have hlowx : S.Low x := ⟨fx, lx.mono hcard, dx.trans (hsub s)⟩
      have hone : R ≤ S.Rm :=
        (Nat.le_mul_of_pos_left R (Fintype.card_pos_iff.2 ⟨j⟩)).trans hR
      have hlowy : S.Low (y j) := ⟨(hy j).1, (hy j).2.1.mono hone,
        (hy j).2.2.trans ((le_add_of_nonneg_right (sumMargin_nonneg S)).trans
          ((Finset.single_le_sum (fun i _ => hterm i) (Finset.mem_univ j)).trans (hsub _)))⟩
      obtain ⟨hDbox, -, htr⟩ := hTr S x (y j) hlowx hlowy
      refine ⟨x ⊞₂ y j, ⟨fx.box (hy j).1, ?_, ?_⟩, ?_⟩
      · rw [Finset.card_insert_of_notMem hj, Nat.succ_mul]
        exact lx.box (hy j).2.1
      · rw [Finset.sum_insert hj]
        linarith [(hy j).2.2]
      · refine hK.mono (hK.and hx htr) ?_ fun P hP hq => ⟨hq.1.1, ?_⟩
        · rw [Finset.card_insert_of_notMem hj]
          push_cast
          linarith
        have h := (hMove S P Z w _ x _ p hP hq.1.2).box (a j) (y j) (e j) S.tr (hq.1.1.2 j) hq.2.2.1
        rw [Finset.sum_insert hj, Finset.sum_insert hj, add_comm (a j)]
        convert h using 1
        ring
  obtain ⟨x, hx, hrep⟩ := key Finset.univ
  rw [Finset.card_univ] at hx hrep
  exact ⟨x, hx, hK.mono hrep le_rfl fun _ _ hq => hq.2⟩

end AbcNumberFields.DegreeFree.Layer
