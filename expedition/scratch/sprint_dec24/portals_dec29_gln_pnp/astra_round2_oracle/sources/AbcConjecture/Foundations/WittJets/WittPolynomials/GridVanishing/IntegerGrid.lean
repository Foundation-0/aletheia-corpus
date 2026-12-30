module
public import AbcConjecture.Foundations.WittJets.WittPolynomials.Filtrations
public import AbcConjecture.Preliminaries.WittJets.LevelZero

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials.GridSpan
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {d n : ℕ}

def vl (v : Var fun _ : Fin d => n) : WittJetsTheory.V d := v.1

theorem injective_vl_constDepth : Function.Injective (vl : Var (fun _ : Fin d => n) → WittJetsTheory.V d) := Subtype.val_injective

theorem towerIndicator_univ_eq_one {ι : Type} [Fintype ι] [DecidableEq ι] : towerIndicator (Finset.univ : Finset ι) = 1 := by
  funext l
  simp [towerIndicator]

theorem weight_mapDomain (a : Mon fun _ : Fin d => n) :
    (Finsupp.weight (WittJetsTheory.variableWeight p) (a.mapDomain vl) : ℝ) = deg p 1 a * ((p : ℝ) ^ n / p) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h := weight_natWeight_mul_eq_deg (p := p) (dep := fun _ : Fin d => n) (n := n) (fun _ => le_rfl) Finset.univ a
  have e : Finsupp.weight (WittJetsTheory.variableWeight p) (a.mapDomain vl) = Finsupp.weight (wtN p n Finset.univ) a := by
    rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index_inj injective_vl_constDepth]
    simp [wtN, WittJetsTheory.variableWeight, vl]
  rw [e, ← mul_div_assoc, ← towerIndicator_univ_eq_one, ← h, mul_div_cancel_right₀ _ hp]

variable {K : Type} [Field K]

theorem mem_support_rename {Q : O K fun _ : Fin d => n} {b : WittJetsTheory.V d →₀ ℕ} (hb : b ∈ (rename vl Q).support) :
    ∃ a ∈ Q.support, b = a.mapDomain vl := by
  classical
  rw [support_rename_of_injective injective_vl_constDepth, Finset.mem_image] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  exact ⟨a, ha, rfl⟩

theorem weightLe_rename {N : ℝ} {Q : O K fun _ : Fin d => n} (hQ : Q ∈ weightedDegreeLE p _ K 1 N) :
    WittJetsTheory.WeightedDegreeLe (WittJetsTheory.variableWeight p) ⌊N * ((p : ℝ) ^ n / p)⌋₊ (rename vl Q) := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := mem_support_rename hb
  refine Nat.le_floor ?_
  rw [weight_mapDomain]
  exact mul_le_mul_of_nonneg_right (mem_dLe.1 hQ a ha) (by positivity)

theorem weightGe_rename {θ : ℝ} (hθ : 0 < θ) {Q : O K fun _ : Fin d => n} (hQ : Q ∈ weightedDegreeGT p _ K 1 θ) :
    WittJetsTheory.WeightGe (WittJetsTheory.variableWeight p) (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) (rename vl Q) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  intro b hb
  obtain ⟨a, ha, rfl⟩ := mem_support_rename hb
  refine Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).2 ?_)
  rw [weight_mapDomain]
  exact mul_lt_mul_of_pos_right (mem_dGt.1 hQ a ha) (by positivity)

theorem rename_supported (Q : O K fun _ : Fin d => n) :
    rename vl Q ∈ supported K {v : WittJetsTheory.V d | WittJetsTheory.jetVariableRank v < n * d} := by
  classical
  rw [mem_supported]
  intro v hv
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 (vars_rename vl Q (Finset.mem_coe.1 hv))
  have h1 : u.1.2 + 1 ≤ n := u.2
  have h2 := u.1.1.2
  have h3 := Nat.mul_le_mul_right d h1
  change u.1.2 * d + u.1.1 < n * d
  rw [add_mul] at h3
  omega

theorem trans_rename (z : Pt p (Fin d) K) (Q : O K fun _ : Fin d => n) :
    WittJetsTheory.trans z (rename vl Q) = rename vl (tr _ K z Q) := by
  have e : WittJetsTheory.trans z (rename vl Q) =
      ev K (fun _ : Fin d => n) (fun i => WittJetsTheory.cst p K (MvPolynomial (WittJetsTheory.V d) K) (z i) + WittJetsTheory.uni p K i) Q := by
    rw [WittJetsTheory.trans, WittJetsTheory.ev, aeval_rename]
    rfl
  rw [e, tr, map_ev]
  refine DFunLike.congr_fun (ev_congr fun i => ?_) Q
  rw [Pt.map_add, Pi.add_apply, map_add, map_add]
  congr 1
  · congr 1
    ext j : 1
    simp [Pt.map, WittJetsTheory.cst]
  · refine TruncatedWittVector.ext fun j => ?_
    have hX := rename_X (R := K) vl (⟨(i, j), j.2⟩ : Var fun _ : Fin d => n)
    refine Eq.trans ?_ (hX.symm.trans ?_) <;> simp [WittVector.coeff_truncate, Pt.map, uni, WittJetsTheory.uni, j.2, vl]

omit [Fact p.Prime] in
theorem eq_zero_of_grid [CharP K p] {D : ℕ} (hD : D < p) {H : MvPolynomial (Fin d) K} (hH : H.totalDegree ≤ D)
    (h : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ D) → eval (fun i => (ω i : K)) H = 0) : H = 0 := by
  classical
  have hinj : Set.InjOn (fun k : ℕ => (k : K)) (Finset.range (D + 1) : Finset ℕ) := by
    intro a ha b hb hab
    have ha' : a < D + 1 := by simpa using ha
    have hb' : b < D + 1 := by simpa using hb
    exact CharP.natCast_injOn_Iio K p (show a < p by omega) (show b < p by omega) hab
  refine eq_zero_of_eval_zero_at_prod_finset H (fun _ => (Finset.range (D + 1)).image fun k : ℕ => (k : K))
    (fun i => ?_) fun x hx => ?_
  · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree H i).trans hH)
  · choose k hk hkx using fun i => Finset.mem_image.1 (hx i)
    have := h (fun i => k i) fun i => by
      have := Finset.mem_range.1 (hk i)
      omega
    simpa [hkx] using this

theorem grid (d n M : ℕ) : ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime], B < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : O K fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ weightedDegreeLE p _ K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) → Q ∈ indGt _ K (auxiliaryPoint p K ω) 1 θ) → Q = 0 := by
  obtain ⟨D, hD⟩ := WittJetsTheory.exists_weightedDegreeLe_constantCoeff_eq_zero (n * d) M
  refine ⟨D, fun p _ hDp K _ _ _ N θ Q hθ hN hQ hω => ?_⟩
  by_contra hQ0
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ n / p := by positivity
  have hNs : ⌊N * ((p : ℝ) ^ n / p)⌋₊ ≤ M * (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) := by
    refine Nat.floor_le_of_le ?_
    have h1 := (Nat.lt_floor_add_one (θ * ((p : ℝ) ^ n / p))).le
    calc N * ((p : ℝ) ^ n / p) ≤ M * θ * ((p : ℝ) ^ n / p) := mul_le_mul_of_nonneg_right hN hq
      _ = M * (θ * ((p : ℝ) ^ n / p)) := mul_assoc _ _ _
      _ ≤ _ := by
        push_cast
        exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg M)
  obtain ⟨H, hH, hHw, hHτ⟩ := hD (WittJetsTheory.shifts_witt (p := p) (n := d) (k := K)) (rename vl Q) _ _
    (fun h => hQ0 (rename_injective vl injective_vl_constDepth (by simpa using h))) (rename_supported Q) (weightLe_rename hQ)
    (Nat.succ_pos _) hNs
  obtain ⟨H₀, rfl, hdeg⟩ := WittJetsTheory.ModPAux.level_zero hDp hHw
  refine hH ?_
  rw [eq_zero_of_grid hDp hdeg fun ω h => ?_, map_zero]
  have h2 := hHτ (WittJetsTheory.trans (auxiliaryPoint p K ω)) (WittJetsTheory.tri_trans _) (WittJetsTheory.comm_trans _) (by
    rw [trans_rename]
    exact weightGe_rename hθ (hω ω h))
  rw [WittJetsTheory.constantCoeff_trans, WittJetsTheory.ev, aeval_rename] at h2
  simpa [Function.comp_def, coeff_zero_integerPoint, aeval_eq_eval] using h2

end AbcFoundations.WittJets.WittPolynomials.GridSpan
