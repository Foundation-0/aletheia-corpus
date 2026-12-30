module

public import AbcConjecture.Foundations.JetTheory.Bands.FinitaryGroup

@[expose] public section

open Filter
noncomputable section
namespace AbcFoundations.JetTheory.MemberPairs
variable {p : ℕ} [Fact p.Prime]

theorem e_add_ne_zero : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (eStar p 0) h
theorem toForm_e_add : toForm (e p 0 + e p 1) = eStar p 0 + eStar p 1 := by rw [toForm_add, toForm_e, toForm_e]
theorem finForm_eStar_add : FinForm p (eStar p 0 + eStar p 1) := by
  rw [← toForm_e_add]; exact finForm_toForm e_add_ne_zero
theorem toVec_eStar_add : toVec (eStar p 0 + eStar p 1) = e p 0 + e p 1 := by
  rw [← toForm_e_add, toVec_toForm e_add_ne_zero]
theorem finForm_smul_iff {c : ZMod p} (hc : c ≠ 0) {φ : Form p} : FinForm p (c • φ) ↔ FinForm p φ :=
  ⟨fun h => by simpa [smul_smul, inv_mul_cancel₀ hc] using h.smul (inv_ne_zero hc), fun h => h.smul hc⟩
theorem toVec_smul {c : ZMod p} (hc : c ≠ 0) {φ : Form p} (h : FinForm p φ) : toVec (c • φ) = c • toVec φ := by
  conv_lhs => rw [← toForm_toVec h, ← toForm_smul]
  exact toVec_toForm (smul_ne_zero hc (toVec_ne_zero h))
theorem extendForm_smul (ι : ℕ ↪ ℕ) (c : ZMod p) (φ : Form p) : upF ι (c • φ) = c • upF ι φ := rfl

theorem exists_eStar_ne {v : Vec p} (hv : v ≠ 0) : ∃ i, eStar p i v ≠ 0 := Finsupp.ne_iff.1 hv
theorem exists_apply_ne {φ : Form p} (hφ : FinForm p φ) : ∃ v, φ v ≠ 0 := DFunLike.ne_iff.1 hφ.1

theorem exists_grading {v : Vec p} {φ : Form p} (hφ : FinForm p φ) (h : φ v ≠ 0) :
    ∃ g : FinitaryGL p, g.1 (e p 0) = v ∧ coact g (eStar p 0) = (φ v)⁻¹ • φ := by
  obtain ⟨g, hg⟩ := FinitaryGL.exists_frame (n := 1) (fun _ => v) (fun _ => (φ v)⁻¹ • φ)
    (fun _ => hφ.smul (inv_ne_zero h)) fun i j => by simp [Subsingleton.elim i j, inv_mul_cancel₀ h]
  exact ⟨g, hg 0⟩

theorem exists_plane (ι : ℕ ↪ ℕ) : ∃ g : FinitaryGL p,
    (∀ v ∈ [e p 0, e p 1, e p 0 + e p 1], g.1 v = upV ι v) ∧
    ∀ φ ∈ [eStar p 0, eStar p 1, eStar p 0 + eStar p 1], coact g φ = upF ι φ := by
  obtain ⟨c, hv, hφ, -⟩ := exists_approx (p := p) ι
  obtain ⟨n, h⟩ := (((hv (e p 0)).and ((hv (e p 1)).and (hv (e p 0 + e p 1)))).and
    ((hφ _ (finForm_eStar 0)).and ((hφ _ (finForm_eStar 1)).and (hφ _ finForm_eStar_add)))).exists
  exact ⟨c n, by simpa only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] using h⟩

def flip (p : ℕ) [Fact p.Prime] : Matrix.GeneralLinearGroup (Fin 2) (ZMod p) :=
  .mkOfDetNeZero !![0, -1; 1, 0] (by simp)

theorem flip_infty : flip p • (OnePoint.infty : OnePoint (ZMod p)) = (0 : ZMod p) := by
  rw [OnePoint.smul_infty_eq_ite]; simp [flip]
theorem flip_zero : flip p • ((0 : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty := by
  rw [OnePoint.smul_some_eq_ite]; simp [flip]
theorem flip_coe {s : ZMod p} (hs : s ≠ 0) : flip p • (s : OnePoint (ZMod p)) = (-s⁻¹ : ZMod p) := by
  rw [OnePoint.smul_some_eq_ite]; simp [flip, hs, div_eq_mul_inv]

theorem dual_node (s : OnePoint (ZMod p)) :
    (∃ c : ZMod p, c ≠ 0 ∧ toForm (vecAt s) = c • formAt (flip p • s)) ∧
      ∃ c : ZMod p, c ≠ 0 ∧ formAt s = toForm (c • vecAt (flip p • s)) := by
  induction s using OnePoint.rec with
  | infty =>
    rw [flip_infty]
    exact ⟨⟨-1, by simp, by simp [vecAt, formAt]⟩, 1, one_ne_zero, by simp [vecAt, formAt]⟩
  | coe s =>
    rcases eq_or_ne s 0 with rfl | hs
    · rw [flip_zero]
      exact ⟨⟨1, one_ne_zero, by simp [vecAt, formAt]⟩, -1, by simp,
        by rw [toForm_smul]; simp [vecAt, formAt]⟩
    · rw [flip_coe hs]
      refine ⟨⟨-s, by simpa, ?_⟩, s, hs, ?_⟩
      · simp [vecAt, formAt, toForm_add, toForm_smul, smul_sub, smul_smul, hs]
      · rw [toForm_smul]
        simp only [vecAt, formAt, toForm_add, toForm_smul, toForm_e, smul_add, smul_smul, mul_neg,
          mul_inv_cancel₀ hs]
        rw [neg_one_smul, sub_eq_add_neg]

end AbcFoundations.JetTheory.MemberPairs
