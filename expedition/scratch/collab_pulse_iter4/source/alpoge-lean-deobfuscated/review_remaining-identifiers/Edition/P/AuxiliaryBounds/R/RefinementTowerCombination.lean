/- Reading edition
Combines rational approximant families along a refinement tower into a centered box sum.
The sum is a good combined point, and renamed versions stay within 20e.
-/

module
public import P.AuxiliaryBounds.S.SuccessiveIntegerLiftReplacement
public import P.ZeroEstimates.D.DigitRecursionAndRenaming
public import P.AuxiliaryBounds.S.SectionMassDefectLipschitzBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem boxSum_firstMoment_zero {A : ArithmeticModel} {σ : Type} (s : Finset σ) (u : σ → A.M.F) (hu : ∀ i ∈ s, (u i).mean2 = 0) :
    (coneSum s u).mean2 = 0 := by
  unfold coneSum
  have key : ∀ l : List σ, (∀ i ∈ l, (u i).mean2 = 0) → ((l.map u).foldr (· ⊞₂ ·) 0).mean2 = 0 := by
    intro l hl
    induction l with
    | nil =>
      show (0 : A.M.F).mean2 = 0
      rw [← MetricCone.zero_smul2 (0 : A.M.F), Filtration2.degree_smul]
      simp
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons]
      rw [Filtration2.degree_box, hl a List.mem_cons_self, ih fun i hi => hl i (List.mem_cons_of_mem _ hi), add_zero]
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

namespace LevelData
variable (L : LevelData)

theorem isGoodCombinedPoint_boxSum (w : Setup2) {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {Lp : ℕ} (t : TowerConstants2 g Lp) {c : ℕ} {G₀ e₀ ε₀ : ℝ}
    (hF : L.AdmissibleScale c sc g t G₀ e₀ ε₀) (hnpos : 0 < L.n)
    (shiftedFamily4 : ∀ r k, w.RationalApproximantFamily sc.ω (L.stepModulus k) sc.n (t.trunc r).toBoundedStep G₀ G₀ e₀ sc.τ ε₀)
    (Z : ∀ k, SampleDomain → ZMod (L.stepModulus k)) (hDataZ : ∀ k < L.n, Uniform2 (Z k)) (V : Fin L.n → SampleDomain → ℤ)
    (hV : ∀ k : Fin L.n, V k = lift2 (Z k)) :
    w.IsGoodCombinedPoint sc (fun α : Fin L.n => (t.trunc (L.n - α)).toBoundedStep) V
      (coneSum (Finset.range L.n) fun k => (shiftedFamily4 (L.n - k) k).Y (Z k)) := by
  classical
  have hε₀ : 0 ≤ ε₀ :=
    le_trans (Finset.sum_nonneg fun P _ => sc.ω.nonneg P) ((shiftedFamily4 (L.n - 0) 0).names (Z 0) (hDataZ 0 hnpos))
  have hN : (L.n : ℝ) + 1 ≤ Real.exp sc.T := by
    have := hF.card_le
    have := Real.add_one_le_exp sc.T
    linarith
  let a : Fin L.n → ℕ → ℝ → ℝ≥0 := fun α => (t.trunc (L.n - α)).toBoundedStep
  let e : ℕ → Fin L.n := fun k => if h : k < L.n then ⟨k, h⟩ else ⟨0, hnpos⟩
  have he : ∀ k (hk : k < L.n), e k = ⟨k, hk⟩ := fun k hk => dif_pos hk
  let J : ∀ k, w.RationalApproximantFamily sc.ω (L.stepModulus k) sc.n (a (e k)) G₀ G₀ e₀ sc.τ ε₀ := fun k => shiftedFamily4 (L.n - (e k : ℕ)) k
  have hRangeSumEq : (coneSum (Finset.range L.n) fun k => (J k).Y (Z k)) =
      coneSum (Finset.range L.n) fun k => (shiftedFamily4 (L.n - k) k).Y (Z k) := by
    refine finsetBoxSum_congr _ fun k hk => ?_
    show (shiftedFamily4 (L.n - (e k : ℕ)) k).Y (Z k) = _
    rw [he k (Finset.mem_range.1 hk)]
  have hcard : (Finset.range L.n).card ≤ L.n + 1 := by
    rw [Finset.card_range]
    omega
  have hinj : ∀ i ∈ Finset.range L.n, ∀ j ∈ Finset.range L.n, e i = e j → i = j := by
    intro i hi j hj hij
    rw [he i (Finset.mem_range.1 hi), he j (Finset.mem_range.1 hj)] at hij
    exact congrArg Fin.val hij
  have ha0 : ∀ α, (∀ i ∈ Finset.range L.n, e i ≠ α) → a α = 0 := fun α hα =>
    absurd (he α α.2) (hα α (Finset.mem_range.2 α.2))
  have ha : ∀ α, IsDecreasingProfile sc.n (a α) := fun α => t.trunc_isDecreasingProfile ((Nat.sub_le _ _).trans hF.dimLe2)
  have hZ' : ∀ k ∈ Finset.range L.n, Uniform2 (Z k) := fun k hk => hDataZ k (Finset.mem_range.1 hk)
  have hV' : ∀ k ∈ Finset.range L.n, V (e k) = lift2 (Z k) := by
    intro k hk
    rw [he k (Finset.mem_range.1 hk)]
    exact hV ⟨k, Finset.mem_range.1 hk⟩
  have h1 : ((L.n + 1 : ℕ) : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10 := by push_cast; linarith [hF.share]
  have h2 : 60 * ((L.n + 1 : ℕ) : ℝ) * e₀ ≤ sc.e := by push_cast; linarith [hF.hErrLe8]
  have h3 : ((L.n + 1 : ℕ) : ℝ) ≤ Real.exp sc.T := by push_cast; linarith
  have h4 : 10 ^ 5 * ((L.n + 1 : ℕ) : ℝ) ^ 2 * sc.T * G₀ ≤ sc.G := by push_cast; linarith [hF.hGLarge]
  have key := w.finset_box_sum_of_injective_family (sc := sc) (Finset.range L.n) hcard (by omega) e hinj a ha0 ha J hε₀ Z hZ' V hV'
    hF.hEPos3 h1 h2 hF.hOneLeG6 hF.hLogRatioLe5 h3 h4
  rw [hRangeSumEq] at key
  exact key

theorem dist_renamed_boxSums_le (w : Setup2) {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {Lp : ℕ} (t : TowerConstants2 g Lp) {c : ℕ} {G₀ e₀ ε₀ : ℝ}
    (hF : L.AdmissibleScale c sc g t G₀ e₀ ε₀) (hnpos : 0 < L.n)
    (shiftedFamily4 : ∀ r k, w.RationalApproximantFamily sc.ω (L.stepModulus k) sc.n (t.trunc r).toBoundedStep G₀ G₀ e₀ sc.τ ε₀) (γ γ₀ : RenamingGroup)
    (hγ : ∀ k < L.n, rename2 γ (L.X k) = shift2 (L.X k) fun ω => (L.q₀ : ℤ) ^ (L.n - k) * lift2 L.R ω)
    (hLiftErrorProb : ∀ k < L.n, prob (fun ω => lift2 (rename2 γ₀ (shift2 (L.X k) fun ω => (L.q₀ : ℤ) ^ (L.n - k) * lift2 L.R ω)) ω ≠
      L.small (lift2 L.R) k ω) ≤ L.n / (L.u : ℝ)) :
    dist (coneSum (Finset.range L.n) fun k => (shiftedFamily4 (L.n - k) k).Y (rename2 γ₀ (rename2 γ (L.X k))))
      (coneSum (Finset.range L.n) fun k => (shiftedFamily4 (L.n - k) k).Y (project2 (L.stepModulus k) (L.small (L.scaledTop 1) k))) ≤ 20 * sc.e := by
  classical
  have hAtOneEq : L.scaledTop 1 = lift2 L.R := by
    funext ω
    simp [scaledTop]
  have hDoubleRename := L.isGoodCombinedPoint_boxSum w t hF hnpos shiftedFamily4 (fun k => rename2 γ₀ (rename2 γ (L.X k)))
    (fun k hk => ((L.nondegenerate_X3 hk).rename2 γ).rename2 γ₀) (fun α => lift2 (rename2 γ₀ (rename2 γ (L.X α)))) (fun α => rfl)
  have hSmallFamily := L.isGoodCombinedPoint_boxSum w t hF hnpos shiftedFamily4 (fun k => project2 (L.stepModulus k) (L.small (L.scaledTop 1) k))
    (fun k hk => L.reduce_small_nondegenerate (Or.inr rfl) hk) (fun α => L.small (L.scaledTop 1) α)
    (fun α => (L.integerLift_reduce_small (Or.inr rfl) α.2).symm)
  have hu : (0 : ℝ) < L.u := by exact_mod_cast pow_pos L.q₀.2.pos L.b
  have hEightNAddOneLeTauU : 8 * ((L.n : ℝ) + 1) ≤ sc.τ * L.u := (div_le_iff₀ hu).1 hF.hScaleLe23
  refine Setup2.IsGoodCombinedPoint.dist_le2 w hDoubleRename hSmallFamily (fun α => ?_) (fun P hP => ?_)
  · have h := hLiftErrorProb α α.2
    rw [← hγ α α.2, ← hAtOneEq] at h
    refine h.trans ?_
    rw [div_le_iff₀ hu]
    linarith
  · obtain ⟨E₀, hEZeroSpec, hEZeroAux⟩ := L.topModulus2 (k := L.n) le_rfl ((P : ℕ) ^ sc.n)
    let res : (Fin (L.n + 1) → ZMod ((P : ℕ) ^ sc.n)) →+ (Fin L.n → ZMod ((P : ℕ) ^ sc.n)) :=
      { toFun := fun f => f ∘ Fin.castSucc, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hres : Function.Surjective res := fun g₀ =>
      ⟨Fin.snoc (α := fun _ => ZMod ((P : ℕ) ^ sc.n)) g₀ 0, funext fun i => by simp [res]⟩
    have hU : Uniform2 (fun ω (α : Fin L.n) => E₀ ω (Fin.castSucc α)) := hEZeroSpec.comp (uniform_fibers_surjective_add_hom res hres)
    refine ⟨fun α => rename2 γ₀ (rename2 γ fun ω => E₀ ω (Fin.castSucc α)), (hU.rename2 γ).rename2 γ₀, fun α => ?_⟩
    let A : SampleDomain → Prop := fun ω => E₀ ω (Fin.castSucc α) ≠ project2 _ (lift2 (L.X α)) ω
    have hA : Loc A := by
      have h1 : Loc (fun ω => E₀ ω (Fin.castSucc α)) := Loc.comp hEZeroSpec.1 (fun f => f (Fin.castSucc α))
      have h2 : Loc (project2 ((P : ℕ) ^ sc.n) (lift2 (L.X α))) :=
        Loc.comp (L.nondegenerate_X3 α.2).1 (fun x => ((x.val : ℤ) : ZMod ((P : ℕ) ^ sc.n)))
      exact Loc.comp (Loc.pair2 h1 h2) (fun p => p.1 ≠ p.2)
    have hpr : prob (fun ω => rename2 γ₀ (rename2 γ fun ω => E₀ ω (Fin.castSucc α)) ω ≠
        project2 _ (lift2 (rename2 γ₀ (rename2 γ (L.X α)))) ω) = prob A := by
      show prob (rename2 γ₀ (rename2 γ A)) = prob A
      rw [prob_rename γ₀ (hA.rename2 γ), prob_rename γ hA]
    rw [hpr]
    have hmono : prob A ≤ prob (fun ω => ∃ j : Fin (L.n + 1), (j : ℕ) ≠ L.n ∧
        E₀ ω j ≠ project2 ((P : ℕ) ^ sc.n) (L.largeCoordinates L.n j) ω) := by
      unfold prob
      refine MeasureTheory.measureReal_mono ?_
      intro ω hω
      refine ⟨Fin.castSucc α, by simp only [Fin.coe_castSucc]; exact Nat.ne_of_lt α.2, ?_⟩
      have e1 : L.largeCoordinates L.n (Fin.castSucc α) = lift2 (L.X α) := by
        simp only [largeCoordinates, Fin.coe_castSucc, if_pos α.2]
      rw [e1]
      exact hω
    refine hmono.trans (hEZeroAux.trans ?_)
    have hq₀ : (1 : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) := by exact_mod_cast L.q₀.2.one_lt.le
    have hB : ((L.q₀ : ℕ) : ℝ) ^ L.b₁ ≤ (L.B₀ : ℝ) := by
      push_cast [LevelData.B₀]
      exact pow_le_pow_right₀ hq₀ (by have := L.hb0Large; omega)
    have hQBasePowPos : 0 < ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := pow_pos (by linarith) _
    have hm : (((P : ℕ) ^ sc.n : ℕ) : ℝ) = ((P : ℕ) : ℝ) ^ sc.n := by push_cast; ring
    have t1 : 2 * ((L.n : ℝ) + 1) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / L.B₀ ≤
        2 * ((L.n : ℝ) + 1) * ((P : ℕ) : ℝ) ^ sc.n / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by
      rw [hm]
      exact div_le_div_of_nonneg_left (by positivity) hQBasePowPos hB
    have t2 : 2 * ((L.n : ℝ) + 1) * ((P : ℕ) : ℝ) ^ sc.n / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ =
        (4 * ((L.n : ℝ) + 1) * ((P : ℕ) : ℝ) ^ sc.n / ((L.q₀ : ℕ) : ℝ) ^ L.b₁) / 2 := by ring
    have hNAddOneDivULe : ((L.n : ℝ) + 1) / L.u ≤ sc.τ / 8 := by
      rw [div_le_iff₀ hu]
      linarith
    have hh := hF.hPrimeLift2 P hP
    have := sc.eps_pos
    linarith

end LevelData
end ZeroEstimates
