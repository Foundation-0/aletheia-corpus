module

public import AbcConjecture.Foundations.JetTheory.DigitChart.RayAndDigitCone
public import AbcConjecture.Foundations.Preliminaries.ConeSums.NearEquivalence

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard

section Products
variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} [W.IsDense] {σ : Type} [Fintype σ] {Γ : σ → Type}
  {Z : ∀ α, NameSampleSpace → Γ α} {x y V : σ → W.M.F}
theorem finsetBox_box_ray (h : IndepF Z) (hx : ∀ α, InInvariantPolarCone (x α) ∧ Fix (Z α) (x α)) (hV : ∀ α, InInvariantPolarCone (V α) ∧ Fix (Z α) (V α))
    (hs : ∀ α, InInvariantPolarCone (x α ⊞₂ V α)) (t : ℝ≥0) :
    finsetBoxSum Finset.univ x ⊞₂ t • finsetBoxSum Finset.univ V = finsetBoxSum Finset.univ fun α => x α ⊞₂ t • V α := by
  obtain ⟨Z', -, ind⟩ := exists_indep Unit (Loc.pi h.1)
  rw [smul_finsetBoxSum]
  refine (N_prodF h ind.symm (fun α => (flat_pair (x α) (V α)).isCone) ?_ (fun α => ⟨1, 0, by simp⟩)
    (fun α => ⟨0, t, by simp⟩) (cone_fix Z').1.zero (cone_fix Z').1.zero).2.2.2
  rintro α _ ⟨a, b, rfl⟩
  exact ⟨inInvariantPolarCone_smul_box_smul (hx α).1 (hV α).1 (hs α) (fun u hu => ⟨(hx α).1.inner_eq_zero_of_invariant ((hx α).2.onFin (h.1 α)) hu,
      (hV α).1.inner_eq_zero_of_invariant ((hV α).2.onFin (h.1 α)) hu⟩) a b,
    (cone_fix _).1.box _ ((cone_fix _).1.smul a _ (hx α).2) _ ((cone_fix _).1.smul b _ (hV α).2)⟩

theorem near_finsetBox (h : IndepF Z) (hx : ∀ α, InInvariantPolarCone (x α) ∧ Fix (Z α) (x α)) (hy : ∀ α, InInvariantPolarCone (y α) ∧ Fix (Z α) (y α))
    (hV : ∀ α, InInvariantPolarCone (V α) ∧ Fix (Z α) (V α)) (sx : ∀ α, InInvariantPolarCone (x α ⊞₂ V α)) (sy : ∀ α, InInvariantPolarCone (y α ⊞₂ V α))
    (near : ∀ α, Near (V α) (x α) (y α)) : Near (finsetBoxSum Finset.univ V) (finsetBoxSum Finset.univ x) (finsetBoxSum Finset.univ y) := by
  refine near_iff_tendsto.2 (squeeze_zero (fun _ => dist_nonneg) (fun t => ?_)
    (by simpa using tendsto_finsetSum Finset.univ fun α _ => near_iff_tendsto.1 (near α)))
  rw [finsetBox_box_ray h hx hV sx, finsetBox_box_ray h hy hV sy]
  exact lipschitz_dist_finsetBoxSum_le _ _ _

theorem dRay_cancel {Δ Θ : Type} {Y : NameSampleSpace → Δ} {Y' : NameSampleSpace → Θ} (h : Indep Y Y') {V Ξ x y : W.M.F} (hN : InInvariantPolarCone V)
    (hV : Fix Y V) (hΞ : Fix Y' Ξ) (hx : Fix Y' x) (hy : Fix Y' y) : dRay (V ⊞₂ Ξ) x y = dRay Ξ x y := by
  refine congrArg iInf (funext fun t => ?_)
  have hN := hN.smul t
  have hV := (cone_fix Y).1.smul t _ hV
  have hΞ := (cone_fix Y').1.smul t _ hΞ
  have split : ∀ z : W.M.F, Fix Y' z → z ⊞₂ t • (V ⊞₂ Ξ) = t • V ⊞₂ (z ⊞₂ t • Ξ) := fun z hz => by
    rw [smul_box, box_comm z, box_comm z, (N_cancel_var h hN hV hΞ hz).2]
  rw [split x hx, split y hy, (N_cancel_var h hN hV ((cone_fix Y').1.box _ hx _ hΞ) ((cone_fix Y').1.box _ hy _ hΞ)).1]
end Products

variable {p : ℕ} [Fact p.Prime] {W : ResData p} [W.IsDense] {D : Digits W} {σ : Type} [Fintype σ] [DecidableEq σ]
  {n : ℕ}

theorem inInvariantPolarCone_residueFiltrationSum {E : NameSampleSpace → ZMod (p ^ n)} (hE : Unif E) : InInvariantPolarCone (ResidueFiltrationSum W n E) ∧ Fix E (ResidueFiltrationSum W n E) := by
  obtain ⟨E', -, ind⟩ := exists_indep Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.exists_blk ind.symm
  obtain ⟨D⟩ := exists_digits (W := W)
  exact (xi_opp (D := D) hE hB).2.1

theorem dRay_sub {E : σ → NameSampleSpace → ZMod (p ^ n)} (hE : Unif fun ω α => E α ω) {τ : Type} [Fintype τ] (i : τ ↪ σ)
    {x y : W.M.F} (hx : Fix (fun ω β => E (i β) ω) x) (hy : Fix (fun ω β => E (i β) ω) y) :
    dRay (XiV W n E) x y = dRay (XiV W n (E ∘ i)) x y := by
  obtain ⟨D⟩ := exists_digits (W := W)
  obtain ⟨𝒦, h⟩ := exists_digitCone D hE
  have xi := fun α => inInvariantPolarCone_residueFiltrationSum (W := W) ((unif_pi_iff.1 hE).1 α)
  have split : XiV W n E = (finsetBoxSum (Finset.univ.map i)ᶜ fun α => ResidueFiltrationSum W n (E α)) ⊞₂ XiV W n (E ∘ i) := by
    rw [XiV, XiV, ← Finset.union_compl (Finset.univ.map i), h.flat.finsetBoxSum_union disjoint_compl_right fun α _ => h.xi α,
      h.flat.finsetBoxSum_map i fun β _ => h.xi _, box_comm]
    rfl
  have ind : Indep (fun ω (α : ((Finset.univ.map i)ᶜ : Finset σ)) => E α ω) fun ω β => E (i β) ω :=
    indep_coords hE (· ∈ (Finset.univ.map i)ᶜ) (fun _ _ e => funext fun α => e α α.2)
      fun _ _ e => funext fun β => e _ (by simp)
  rw [split]
  exact dRay_cancel ind (h.inN _ (h.flat.finsetBoxSum_mem fun α _ => h.xi α))
    ((cone_fix _).1.finsetBoxSum₂ fun α hα => (xi α).2.mono fun _ _ e => congrFun e ⟨α, hα⟩)
    ((cone_fix _).1.finsetBoxSum₂ fun β _ => (xi (i β)).2.mono fun _ _ e => congrFun e β) hx hy

private theorem regroup {E L : σ → NameSampleSpace → ZMod (p ^ n)} (hE : Unif fun ω α => E α ω) (hL : SameLow E L)
    {γ : σ → ℕ → ℝ → ℝ≥0} (hγ : ∀ α i, IsBoundedBorelProfile p (γ α i)) (t : ℝ≥0) :
    (finsetBoxSum Finset.univ fun α => digitSum D n (γ α) (L α)) ⊞₂ ((Fintype.card σ : ℝ≥0) * t) • XiV W n E =
      finsetBoxSum Finset.univ fun α => finsetBoxSum (Finset.range n) fun i =>
        D.band (γ α i) (dig p i ∘ L α) ⊞₂ t • FZ W (lowDigits₂ i E) := by
  obtain ⟨𝒦, h⟩ := exists_digitCone D (hL.unif hE)
  have low : ∀ i ∈ Finset.range n, t • FZ W (lowDigits₂ i E) ∈ 𝒦 := fun i hi =>
    h.flat.smul t _ (hL.variableFiltration_lowDigits (W := W) (Finset.mem_range.1 hi).le ▸ h.low (Finset.mem_range.1 hi).le)
  rw [mul_smul, ← Finset.card_univ, ← finsetBoxSum_const, residueRay_eq_finsetBox hE, smul_finsetBoxSum,
    ← h.flat.finsetBoxSum_box₂ (fun α _ => h.digitSum (hγ α) α) fun _ _ => h.flat.finsetBoxSum_mem low]
  exact finsetBoxSum_congr₃ fun α _ => (h.flat.finsetBoxSum_box₂ (fun i hi => h.band (hγ α i) α i (Finset.mem_range.1 hi)) low).symm

theorem near_flatLin {E : σ → NameSampleSpace → ZMod (p ^ (n + 1))} (hE : Unif fun ω α => E α ω)
    {g : Matrix σ σ (ZMod (p ^ (n + 1)))} (hg : IsUnit g) {γ : σ → ℕ → ℝ → ℝ≥0} (hγ : ∀ α i, IsBoundedBorelProfile p (γ α i)) :
    Near (XiV W (n + 1) E) (finsetBoxSum Finset.univ fun α => digitSum D (n + 1) (γ α) (lin (g α) E))
      (finsetBoxSum Finset.univ fun α => digitSum D (n + 1) (γ α) (flatLin (g α) E)) := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, ∀ α, ∀ i < n + 1, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ α i μ ≤ t := by
    choose b hb using fun a : σ × Fin (n + 1) => (hγ a.1 a.2).2
    obtain ⟨t, ht⟩ := Finite.exists_le b
    exact ⟨t, fun α i hi μ hμ => (hb (α, ⟨i, hi⟩) ⟨μ, hμ, rfl⟩).trans (ht _)⟩
  have same := sameLow_flatLin E hg
  refine near_of_eq (t := Fintype.card σ * t) ?_
  rw [regroup hE (sameLow_lin E hg) hγ, regroup hE same hγ]
  refine finsetBoxSum_congr₃ fun α _ => finsetBoxSum_congr₃ fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  obtain ⟨κ, hκ⟩ := digit_linearForm hi (g α)
  have ind : Indep (dig p i ∘ flatLin (g α) E) (lowDigits₂ i E) := (indep_low_high (same.unif hE) hi.le).symm.mono
    (fun _ _ e => congrFun e ⟨(α, ⟨i, hi⟩), le_rfl⟩) fun ω ω' e => funext ((same i hi.le ω ω').2 (congrFun e))
  rw [← shift_box_eq (D.eqv _ (hγ α i)) (D.le_F (hγ α i) (ht α i hi))
    ((unif_pi_iff.1 (unif_digits (same.unif hE))).1 (α, ⟨i, hi⟩)) ind κ, digit_comp_flatLin _ _ hi]
  exact congrArg (fun e => D.band (γ α i) e ⊞₂ _) (funext fun ω => hκ fun β => E β ω)

theorem chart_flatLin {E : σ → NameSampleSpace → ZMod (p ^ (n + 1))} (hE : Unif fun ω α => E α ω)
    {g : Matrix σ σ (ZMod (p ^ (n + 1)))} (hg : IsUnit g) {γ : σ → ℕ → ℝ → ℝ≥0} (hγ : ∀ α i, IsBoundedBorelProfile p (γ α i))
    {x : σ → W.M.F} (hx : ∀ α, Fix (lin (g α) E) (x α))
    (h : ∀ α, Near (ResidueFiltrationSum W (n + 1) (lin (g α) E)) (x α) (digitSum D (n + 1) (γ α) (lin (g α) E))) (hp : 3 ≤ p) :
    Near (XiV W (n + 1) E) (finsetBoxSum Finset.univ x)
      (finsetBoxSum Finset.univ fun α => digitSum D (n + 1) (γ α) (flatLin (g α) E)) := by
  obtain ⟨unif, ind⟩ := unif_pi_iff.1 ((sameLow_lin E hg).unif hE)
  have nx := fun α => ((h α).dig (unif α) hp (hγ α)).1
  have ny := fun α => ((Near.refl _ (digitSum D (n + 1) (γ α) (lin (g α) E))).dig (unif α) hp (hγ α)).1
  have := near_finsetBox ind (fun α => ⟨by simpa using nx α 0, hx α⟩)
    (fun α => ⟨by simpa using ny α 0, (isNormalPoint_digitSum (hγ α)).eqv.fix (unif α)⟩) (fun α => inInvariantPolarCone_residueFiltrationSum (unif α))
    (fun α => by simpa using nx α 1) (fun α => by simpa using ny α 1) h
  refine Near.trans ?_ (near_flatLin hE hg hγ)
  rwa [← (sameLow_lin E hg).xiV hE]

end AbcFoundations.JetTheory
