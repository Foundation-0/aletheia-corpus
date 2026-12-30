import AbcConjecture.NumberFields.Calculus.LocalAlgebraStatements
import AbcConjecture.Foundations.WittJets.WittPolynomials.HopfTaylorExpansion
import AbcConjecture.Foundations.WittJets.WittPolynomials.Filtrations
import AbcConjecture.Foundations.WittJets.WittPolynomials.DiagonalLocus.IsobaricDegrees

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.BlockC
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial
open AbcFoundations.WittJets (LatticeWord relativeFinrank)

namespace TowerCopyTaylorExpansion
open AbcFoundations.WittJets.WittPolynomials.DiagonalLocus (dLe_of_le dLe_of_degFil dGe_of_indFil dGt_of_dGe towerIndicator_univ towerIndicator_nonneg)

section gen
variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ}
  {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type} [CommRing K] {γ : ℝ}

theorem isobaric_sub {S : Type} [CommRing S] {Φ : WittJetsTheory.Fil S} {g : ℤ} {a b : WittVector p S}
    (ha : WittJetsTheory.ComponentsInFiltration Φ g m a) (hb : WittJetsTheory.ComponentsInFiltration Φ g m b) : WittJetsTheory.ComponentsInFiltration Φ g m (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg

theorem ev_monomial_mem' {S : Type} [CommRing S] [Algebra K S] {Φ : WittJetsTheory.Fil S} (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : Pt p σ S} {g : ℤ} (hz : ∀ l, WittJetsTheory.ComponentsInFiltration Φ g m (z l))
    (I : Mon (fun _ : σ => m + 1)) (c : K) :
    ev K _ z (monomial I c) ∈ Φ.F (g * ∑ l, (tw p I l : ℤ)) :=
  ev_mem_fil Φ hm hK (g := fun _ => g) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) fun a ha => by
    classical
    rw [Finset.mem_singleton.1 (support_monomial_subset ha), Finset.mul_sum]

theorem cast_tw' (g : ℤ) (I : Mon (fun _ : σ => m + 1)) :
    ((g * ∑ l, (tw p I l : ℤ) : ℤ) : ℝ) * p / (p : ℝ) ^ (m + 1) = g * deg p 1 I := by
  rw [deg_eq_tw]
  push_cast
  simp only [Pi.one_apply, one_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem ev_monomial_dLe' (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : Pt p σ (O K dep)} {g : ℤ}
    (hz : ∀ l, WittJetsTheory.ComponentsInFiltration (degFil p dep K (m + 1) T) g m (z l)) (I : Mon (fun _ : σ => m + 1)) (c : K) :
    ev K _ z (monomial I c) ∈ weightedDegreeLE p dep K (towerIndicator T) (g * deg p 1 I) := by
  rw [← cast_tw']
  exact dLe_of_degFil hn (ev_monomial_mem' (Φ := degFil p dep K (m + 1) T) (WittJetsTheory.filLe_mono _)
    (fun c => WittJetsTheory.C_mem_filLe _ c) hz I c)

theorem ev_dLe' (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : Pt p σ (O K dep)} {g : ℤ} (hg : 0 ≤ g)
    (hz : ∀ l, WittJetsTheory.ComponentsInFiltration (degFil p dep K (m + 1) T) g m (z l)) {A : O K (fun _ : σ => m + 1)}
    (hA : A ∈ weightedDegreeLE p _ K 1 γ) : ev K _ z A ∈ weightedDegreeLE p dep K (towerIndicator T) (g * γ) := by
  rw [A.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => dLe_of_le (fun _ => le_rfl) ?_ (ev_monomial_dLe' hn hz a _)
  exact mul_le_mul_of_nonneg_left (mem_dLe.1 hA a ha) (by exact_mod_cast hg)

theorem ev_monomial_indGt' (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {y : Pt p ι K} {z : Pt p σ (O K dep)}
    (hz : ∀ l, WittJetsTheory.ComponentsInFiltration (indFil dep K (m + 1) T y) (-1) m (z l)) {I : Mon (fun _ : σ => m + 1)}
    (hI : γ < deg p 1 I) : ev K _ z (monomial I 1) ∈ indGt dep K y (towerIndicator T) γ := by
  have h := ev_monomial_mem' (K := K) (Φ := indFil dep K (m + 1) T y)
    (fun _ _ hxy _ hP => WittJetsTheory.filLe_mono _ hxy hP)
    (fun c => by
      show tr dep K y (algebraMap K _ c) ∈ (WittJetsTheory.filLe K _).F 0
      rw [AlgHom.commutes]
      exact WittJetsTheory.C_mem_filLe _ c) hz I 1
  rw [neg_mul] at h
  have h' := dGe_of_indFil hn h
  rw [cast_tw', Int.cast_one, one_mul] at h'
  exact dGt_of_dGe hI h'
end gen

private theorem mem_wordSpace_sups_of_forall₂ {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → ℤ} {q : PolynomialsDegreeLT p dep (JetTheory.Kb p) N} (x₀ : LatticeWord (Letter ι V)) (l : List (LatticeWord (Letter ι V)))
    (h0 : q ∈ WordSpace₂ p dep N y x₀) (hl : ∀ w ∈ l, q ∈ WordSpace₂ p dep N y w) : q ∈ WordSpace₂ p dep N y (LatticeWord.sups x₀ l) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    show q ∈ WordSpace₂ p dep N y a ⊓ WordSpace₂ p dep N y (LatticeWord.sups x₀ l)
    exact Submodule.mem_inf.2 ⟨hl a (List.mem_cons_self ..), ih fun w hw => hl w (List.mem_cons_of_mem _ hw)⟩


section pts
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {m s : ℕ} {p : ℕ} [Fact p.Prime]

variable (p) in
def xc (i : Fin s) : Pt p ι (O (JetTheory.Kb p) (templateDepth ι κ φ (m + 1) s)) :=
  fun l => templateUniversalPoint (κ := κ) (φ := φ) (n := m + 1) p (.inr (.inr (.inr (.inl (i, l)))))

variable (p) in
def xm : Pt p ι (O (JetTheory.Kb p) (templateDepth ι κ φ (m + 1) s)) :=
  fun l => templateUniversalPoint (κ := κ) (φ := φ) (n := m + 1) p (.inl l)

theorem copyPoint_add_difference (i : Fin s) : xc (ι := ι) (κ := κ) (φ := φ) (m := m) p i + dlt (κ := κ) (φ := φ) (n := m + 1) p i =
    xm (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p := by
  funext l
  simp only [Pi.add_apply, xc, xm, dlt]
  abel

theorem eval_mainPoint (C : O (JetTheory.Kb p) (fun _ : ι => m + 1)) :
    ev (JetTheory.Kb p) (fun _ : ι => m + 1) (xm (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p) C =
      emb (κ := κ) (φ := φ) (s := s) p (m + 1) C := by
  have : ev (JetTheory.Kb p) (fun _ : ι => m + 1) (xm (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p) =
      emb (κ := κ) (φ := φ) (s := s) p (m + 1) := by
    refine algHom_ext fun v => ?_
    rw [ev_X, emb, rename_X]
    show (uni p (templateDepth ι κ φ (m + 1) s) (JetTheory.Kb p) (.inl v.1.1)).coeff v.1.2 = _
    simp only [uni, WittVector.coeff_mk]
    rw [dif_pos (show v.1.2 < templateDepth ι κ φ (m + 1) s (.inl v.1.1) from v.2)]
    rfl
  rw [this]

theorem eval_copyPoint (i : Fin s) (C : O (JetTheory.Kb p) (fun _ : ι => m + 1)) :
    ev (JetTheory.Kb p) (fun _ : ι => m + 1) (xc (ι := ι) (κ := κ) (φ := φ) (m := m) p i) C =
      embedCopy (κ := κ) (φ := φ) p i C := by
  have : ev (JetTheory.Kb p) (fun _ : ι => m + 1) (xc (ι := ι) (κ := κ) (φ := φ) (m := m) p i) =
      embedCopy (κ := κ) (φ := φ) p i := by
    refine algHom_ext fun v => ?_
    rw [ev_X, embedCopy, rename_X]
    show (uni p (templateDepth ι κ φ (m + 1) s) (JetTheory.Kb p) (.inr (.inr (.inr (.inl (i, v.1.1)))))).coeff v.1.2 = _
    simp only [uni, WittVector.coeff_mk]
    rw [dif_pos (show v.1.2 < templateDepth ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, v.1.1))))) from v.2)]
    rfl
  rw [this]

private theorem templateDepth_le_succ : ∀ t, templateDepth ι κ φ (m + 1) s t ≤ m + 1 := by
  intro t
  unfold templateDepth
  split <;> omega

theorem templateUniversalPoint_isobaric_ite (T : Finset (TemplateTower ι κ φ s)) (t : TemplateTower ι κ φ s) (ht : templateDepth ι κ φ (m + 1) s t = m + 1) :
    WittJetsTheory.ComponentsInFiltration (degFil p (templateDepth ι κ φ (m + 1) s) (JetTheory.Kb p) (m + 1) T) (if t ∈ T then 1 else 0) m
      (templateUniversalPoint (κ := κ) (φ := φ) (n := m + 1) p t) :=
  (uni_isobaric_degFil T t m).of_eq (by rw [ht, Nat.sub_self, pow_zero])

theorem templateUniversalPoint_isobaric_one (T : Finset (TemplateTower ι κ φ s)) (t : TemplateTower ι κ φ s) (ht : templateDepth ι κ φ (m + 1) s t = m + 1) :
    WittJetsTheory.ComponentsInFiltration (degFil p (templateDepth ι κ φ (m + 1) s) (JetTheory.Kb p) (m + 1) T) 1 m
      (templateUniversalPoint (κ := κ) (φ := φ) (n := m + 1) p t) :=
  (templateUniversalPoint_isobaric_ite T t ht).mono (WittJetsTheory.filLe_mono _) (by split_ifs <;> norm_num)

theorem delta_isobaric_one (T : Finset (TemplateTower ι κ φ s)) (i : Fin s) (l : ι) :
    WittJetsTheory.ComponentsInFiltration (degFil p (templateDepth ι κ φ (m + 1) s) (JetTheory.Kb p) (m + 1) T) 1 m
      (dlt (κ := κ) (φ := φ) (n := m + 1) p i l) :=
  isobaric_sub (templateUniversalPoint_isobaric_one T _ rfl) (templateUniversalPoint_isobaric_one T _ rfl)

theorem copyPoint_mem_degreeFiltration_univ (i : Fin s) (l : ι) :
    WittJetsTheory.ComponentsInFiltration (degFil p (templateDepth ι κ φ (m + 1) s) (JetTheory.Kb p) (m + 1) Finset.univ) 1 m
      (xc (ι := ι) (κ := κ) (φ := φ) (m := m) p i l) :=
  (templateUniversalPoint_isobaric_ite Finset.univ _ rfl).of_eq (by simp)

theorem copyPoint_mem_degreeFiltration_of_lt {i i' : Fin s} (hi : i' < i) (l : ι) :
    WittJetsTheory.ComponentsInFiltration (degFil p (templateDepth ι κ φ (m + 1) s) (JetTheory.Kb p) (m + 1) (StageTowers κ i')) 0 m
      (xc (ι := ι) (κ := κ) (φ := φ) (m := m) p i l) := by
  have h : (.inr (.inr (.inr (.inl (i, l)))) : TemplateTower ι κ φ s) ∉ StageTowers κ i' := by
    simp [StageTowers, not_le.2 hi]
  exact (templateUniversalPoint_isobaric_ite (StageTowers κ i') _ rfl).of_eq (by simp [h])

theorem main_mem_towerSet (i : Fin s) (l : ι) : (.inl l : TemplateTower ι κ φ s) ∈ StageTowers κ i := by
  simp [StageTowers]

theorem copy_mem_towerSet (i : Fin s) (l : ι) : (.inr (.inr (.inr (.inl (i, l)))) : TemplateTower ι κ φ s) ∈ StageTowers κ i := by
  simp [StageTowers]

theorem delta_isobaric_index_neg_one (i : Fin s) (y : TemplateTower ι κ φ s → ℤ)
    (hy : ∀ l, y (.inr (.inr (.inr (.inl (i, l))))) ≡ y (.inl l) [ZMOD (p : ℤ) ^ (m + 1)]) (l : ι) :
    WittJetsTheory.ComponentsInFiltration (indFil (templateDepth ι κ φ (m + 1) s) (JetTheory.Kb p) (m + 1) (StageTowers κ i) (auxiliaryPoint p _ y)) (-1) m
      (dlt (κ := κ) (φ := φ) (n := m + 1) p i l) := by
  have hm := uni_sub_isobaric_indFil (dep := templateDepth ι κ φ (m + 1) s) (K := JetTheory.Kb p) (n := m + 1) (StageTowers κ i)
    (auxiliaryPoint p (JetTheory.Kb p) y) (.inl l : TemplateTower ι κ φ s) (show m < templateDepth ι κ φ (m + 1) s (.inl l) from Nat.lt_succ_self m)
  have hc := uni_sub_isobaric_indFil (dep := templateDepth ι κ φ (m + 1) s) (K := JetTheory.Kb p) (n := m + 1) (StageTowers κ i)
    (auxiliaryPoint p (JetTheory.Kb p) y) (.inr (.inr (.inr (.inl (i, l)))) : TemplateTower ι κ φ s)
    (show m < templateDepth ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, l))))) from Nat.lt_succ_self m)
  rw [if_pos (main_mem_towerSet i l)] at hm
  rw [if_pos (copy_mem_towerSet i l)] at hc
  have e1 : -(p : ℤ) ^ (m + 1 - templateDepth ι κ φ (m + 1) s (.inl l)) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  have e2 : -(p : ℤ) ^ (m + 1 - templateDepth ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, l)))))) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  rw [e1] at hm
  rw [e2] at hc
  rw [Pt.map_integerPoint] at hm hc
  have hE : WittJetsTheory.ComponentsInFiltration (indFil (templateDepth ι κ φ (m + 1) s) (JetTheory.Kb p) (m + 1) (StageTowers κ i) (auxiliaryPoint p _ y)) (-1) m
      (auxiliaryPoint p (O (JetTheory.Kb p) (templateDepth ι κ φ (m + 1) s)) y (.inl l) -
        auxiliaryPoint p (O (JetTheory.Kb p) (templateDepth ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l)))))) := by
    intro j hj
    have h1 : WittVector.truncate (m + 1)
          (auxiliaryPoint p (O (JetTheory.Kb p) (templateDepth ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l)))))) =
        WittVector.truncate (m + 1) (auxiliaryPoint p (O (JetTheory.Kb p) (templateDepth ι κ φ (m + 1) s)) (fun _ : TemplateTower ι κ φ s => y (.inl l))
          (.inr (.inr (.inr (.inl (i, l)))))) :=
      truncate_integerPoint_eq_of_modEq (hy l)
    have ht : WittVector.truncate (m + 1)
        (auxiliaryPoint p (O (JetTheory.Kb p) (templateDepth ι κ φ (m + 1) s)) y (.inl l) -
          auxiliaryPoint p (O (JetTheory.Kb p) (templateDepth ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l)))))) = 0 := by
      rw [map_sub, h1, sub_eq_zero]
      rfl
    have h2 := congrArg (TruncatedWittVector.coeff ⟨j, Nat.lt_succ_of_le hj⟩) ht
    rw [WittVector.coeff_truncate] at h2
    rw [h2]
    simp
  have key : dlt (κ := κ) (φ := φ) (n := m + 1) p i l =
      ((uni p (templateDepth ι κ φ (m + 1) s) (JetTheory.Kb p) (.inl l) -
          auxiliaryPoint p (O (JetTheory.Kb p) (templateDepth ι κ φ (m + 1) s)) y (.inl l)) -
        (uni p (templateDepth ι κ φ (m + 1) s) (JetTheory.Kb p) (.inr (.inr (.inr (.inl (i, l))))) -
          auxiliaryPoint p (O (JetTheory.Kb p) (templateDepth ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l))))))) +
      (auxiliaryPoint p (O (JetTheory.Kb p) (templateDepth ι κ φ (m + 1) s)) y (.inl l) -
        auxiliaryPoint p (O (JetTheory.Kb p) (templateDepth ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l)))))) := by
    simp only [dlt, templateUniversalPoint]
    abel
  rw [key]
  exact (isobaric_sub hm hc).add hE
end pts

end TowerCopyTaylorExpansion

open AbcFoundations.WittJets.WittPolynomials.DiagonalLocus (dLe_of_le towerIndicator_nonneg) in
theorem taylorExpansionAtCopy_holds : TaylorExpansionAtCopy := by
  intro _h1f ι κ φ _ _ _ n s k _ _ _ hn _ _ z ρ u p _ N y' _ _ hcong i C A DC DA _ hC hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  have htay : emb (κ := κ) (φ := φ) (s := s) p (m + 1) C =
      ∑ J ∈ (cop p (fun _ : ι => m + 1) (JetTheory.Kb p) C).support,
        embedCopy (κ := κ) (φ := φ) p i (D p (JetTheory.Kb p) J C) *
          ev (JetTheory.Kb p) (fun _ : ι => m + 1) (dlt (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) := by
    rw [← TowerCopyTaylorExpansion.eval_mainPoint (κ := κ) (φ := φ) (m := m) (s := s) (p := p) C,
      ← TowerCopyTaylorExpansion.copyPoint_add_difference (ι := ι) (κ := κ) (φ := φ) (m := m) (p := p) i,
      taylor _ _ _ (Finset.Subset.refl _)]
    exact Finset.sum_congr rfl fun J _ => by rw [TowerCopyTaylorExpansion.eval_copyPoint]
  have hdeg : ∀ J : Mon (fun _ : ι => m + 1),
      embedCopy (κ := κ) (φ := φ) p i (D p (JetTheory.Kb p) J C) *
        ev (JetTheory.Kb p) (fun _ : ι => m + 1) (dlt (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) ∈
        weightedDegreeLE p _ _ 1 DC := by
    intro J
    have hB := TowerCopyTaylorExpansion.ev_dLe' (TowerCopyTaylorExpansion.templateDepth_le_succ (ι := ι) (κ := κ) (φ := φ) (s := s)) zero_le_one
      (TowerCopyTaylorExpansion.copyPoint_mem_degreeFiltration_univ (p := p) i) (D_dLe J hC)
    have hH := TowerCopyTaylorExpansion.ev_monomial_dLe' (TowerCopyTaylorExpansion.templateDepth_le_succ (ι := ι) (κ := κ) (φ := φ) (s := s))
      (TowerCopyTaylorExpansion.delta_isobaric_one (p := p) Finset.univ i) J 1
    rw [TowerCopyTaylorExpansion.eval_copyPoint, AbcFoundations.WittJets.WittPolynomials.DiagonalLocus.towerIndicator_univ] at hB
    rw [AbcFoundations.WittJets.WittPolynomials.DiagonalLocus.towerIndicator_univ] at hH
    exact dLe_of_le (fun _ => le_rfl) (by simp only [Int.cast_one, one_mul, sub_add_cancel, le_refl])
      (dLe_mul hB hH)
  have hoff : ∀ J : Mon (fun _ : ι => m + 1), deg p 1 J ≤ 2 * thC k s * N → ∀ i' : Fin s, i' < i →
      embedCopy (κ := κ) (φ := φ) p i (D p (JetTheory.Kb p) J C) *
        ev (JetTheory.Kb p) (fun _ : ι => m + 1) (dlt (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) ∈
        weightedDegreeLE p _ _ (towerIndicator (StageTowers κ i')) (2 * thC k s * N) := by
    intro J hJ i' hi'
    have hB := TowerCopyTaylorExpansion.ev_dLe' (TowerCopyTaylorExpansion.templateDepth_le_succ (ι := ι) (κ := κ) (φ := φ) (s := s)) le_rfl
      (TowerCopyTaylorExpansion.copyPoint_mem_degreeFiltration_of_lt (p := p) hi') (D_dLe J hC)
    have hH := TowerCopyTaylorExpansion.ev_monomial_dLe' (TowerCopyTaylorExpansion.templateDepth_le_succ (ι := ι) (κ := κ) (φ := φ) (s := s))
      (TowerCopyTaylorExpansion.delta_isobaric_one (p := p) (StageTowers κ i') i) J 1
    rw [TowerCopyTaylorExpansion.eval_copyPoint] at hB
    exact dLe_of_le (fun _ => le_rfl) (by simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add]; exact hJ)
      (dLe_mul hB hH)
  refine ⟨(cop p (fun _ : ι => m + 1) (JetTheory.Kb p) C).support.filter (fun J => deg p 1 J ≤ 2 * thC k s * N),
    fun J hJ => ?_, ?_⟩
  · have hJ' := (Finset.mem_filter.1 hJ).2
    exact ⟨hJ', hdeg J, hoff J hJ'⟩
  ·
    have hsplit : emb (κ := κ) (φ := φ) (s := s) p (m + 1) C * A -
        ∑ J ∈ (cop p (fun _ : ι => m + 1) (JetTheory.Kb p) C).support.filter
            (fun J => deg p 1 J ≤ 2 * thC k s * N),
          embedCopy (κ := κ) (φ := φ) p i (D p (JetTheory.Kb p) J C) *
            ev (JetTheory.Kb p) (fun _ : ι => m + 1) (dlt (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A =
        ∑ J ∈ (cop p (fun _ : ι => m + 1) (JetTheory.Kb p) C).support.filter
            (fun J => ¬ deg p 1 J ≤ 2 * thC k s * N),
          embedCopy (κ := κ) (φ := φ) p i (D p (JetTheory.Kb p) J C) *
            ev (JetTheory.Kb p) (fun _ : ι => m + 1) (dlt (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A := by
      rw [htay, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not
        (cop p (fun _ : ι => m + 1) (JetTheory.Kb p) C).support (fun J => deg p 1 J ≤ 2 * thC k s * N)]
      exact add_sub_cancel_left _ _
    rw [hsplit]
    have hOT : ∑ J ∈ (cop p (fun _ : ι => m + 1) (JetTheory.Kb p) C).support.filter
            (fun J => ¬ deg p 1 J ≤ 2 * thC k s * N),
          embedCopy (κ := κ) (φ := φ) p i (D p (JetTheory.Kb p) J C) *
            ev (JetTheory.Kb p) (fun _ : ι => m + 1) (dlt (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A ∈
        PolynomialsDegreeLT p (templateDepth ι κ φ (m + 1) s) (JetTheory.Kb p) N :=
      Submodule.sum_mem _ fun J _ => mem_dLt.2 fun a ha => (mem_dLe.1 (dLe_mul (hdeg J) hA) a ha).trans_lt hN
    have hpt : ∀ g : ι → Fin (bT ι (m + 1) s k + 1),
        ∑ J ∈ (cop p (fun _ : ι => m + 1) (JetTheory.Kb p) C).support.filter
            (fun J => ¬ deg p 1 J ≤ 2 * thC k s * N),
          embedCopy (κ := κ) (φ := φ) p i (D p (JetTheory.Kb p) J C) *
            ev (JetTheory.Kb p) (fun _ : ι => m + 1) (dlt (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A ∈
        indGt (templateDepth ι κ φ (m + 1) s) (JetTheory.Kb p) (auxiliaryPoint p _ (y' (.inr (.inr (i, g))))) (towerIndicator (StageTowers κ i))
          (2 * thC k s * N) := by
      intro g
      have hy : ∀ l, y' (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) ≡
          y' (.inr (.inr (i, g))) (.inl l) [ZMOD (p : ℤ) ^ (m + 1)] := by
        intro l
        have h1 := hcong (.inr (.inr (i, g))) (.inl l)
        have h2 := hcong (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l)))))
        have e : yv (s := s) (k := k) (m + 1) z ρ u (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) =
            yv (s := s) (k := k) (m + 1) z ρ u (.inr (.inr (i, g))) (.inl l) := by
          simp [yv]
        rw [e] at h2
        exact h2.trans h1.symm
      refine Submodule.sum_mem _ fun J hJ => ?_
      have hJ' : 2 * thC k s * N < deg p 1 J := not_le.1 (Finset.mem_filter.1 hJ).2
      have hI := TowerCopyTaylorExpansion.ev_monomial_indGt' (TowerCopyTaylorExpansion.templateDepth_le_succ (ι := ι) (κ := κ) (φ := φ) (s := s))
        (TowerCopyTaylorExpansion.delta_isobaric_index_neg_one (p := p) i _ hy) hJ'
      have := indGt_mul (towerIndicator_nonneg _) hI (embedCopy (κ := κ) (φ := φ) p i (D p (JetTheory.Kb p) J C) * A)
      convert this using 1
      ring
    refine ⟨hOT, ?_⟩
    unfold Gam
    refine TowerCopyTaylorExpansion.mem_wordSpace_sups_of_forall₂ _ _ (hpt _) fun w hw => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact hpt g

end AbcNumberFields.BlockC
