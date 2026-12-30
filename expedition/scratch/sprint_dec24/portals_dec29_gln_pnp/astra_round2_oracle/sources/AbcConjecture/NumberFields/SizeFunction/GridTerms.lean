import AbcConjecture.NumberFields.SizeFunction.Statements
import AbcConjecture.NumberFields.Calculus.RelationProducts
import AbcConjecture.NumberFields.Calculus.PlaceFormPowers
import AbcConjecture.NumberFields.Calculus.TaylorExpansionModuloGrid

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.BlockC.Sized
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial
open AbcFoundations.WittJets (LatticeWord relativeFinrank)

private theorem mem_wordSpace_sups_of_forall {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → ℤ} {q : PolynomialsDegreeLT p dep (JetTheory.Kb p) N} (x₀ : LatticeWord (Letter ι V)) (l : List (LatticeWord (Letter ι V)))
    (h0 : q ∈ WordSpace₂ p dep N y x₀) (hl : ∀ w ∈ l, q ∈ WordSpace₂ p dep N y w) : q ∈ WordSpace₂ p dep N y (LatticeWord.sups x₀ l) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    show q ∈ WordSpace₂ p dep N y a ⊓ WordSpace₂ p dep N y (LatticeWord.sups x₀ l)
    exact Submodule.mem_inf.2 ⟨hl a (List.mem_cons_self ..), ih fun w hw => hl w (List.mem_cons_of_mem _ hw)⟩

private theorem depth_le {ι κ φ : Type} {m s : ℕ} : ∀ t, templateDepth ι κ φ (m + 1) s t ≤ m + 1 := by
  intro t
  unfold templateDepth
  split <;> omega

open RelationComponentProducts in
theorem c9y : C9Y := by
  intro hC1f ι κ φ _ _ _ n s k _ _ _ hn hnk _ z ρ u p _ N y' hρ hcong i B A DA hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (TemplateTower ι κ φ s)) l, 0 ≤ towerIndicator T l := fun T l => by unfold towerIndicator; split_ifs <;> norm_num
  have hmod : ∀ v l, yv (s := s) (k := k) n z ρ u v l ≡ y' v l [ZMOD (p : ℤ) ^ templateDepth ι κ φ n s l] := fun v l =>
    ((hcong v l).symm).of_dvd (pow_dvd_pow _ (templateDepth_le_self hn l))
  rw [← eval_splitPoint_monomial p ρ B, sum_split _ _ A (fun a => thC k s * N < deg p (towerIndicator (FalseSide κ)) a)]
  set G := ev (JetTheory.Kb p) (fun _ : κ => n) (SplitRelationPoint κ n p) (monomial B 1) with hG
  set σ := ev (JetTheory.Kb p) (splitDepth κ n) (ptS (n := n) φ s p ρ) with hσ
  have hdeg : ∀ a ∈ G.support, deg p (towerIndicator (Finset.univ : Finset (Bool × κ))) a = deg p 1 B := fun a ha => by
    have e1 : deg p (1 : κ → ℝ) B = deg p (towerIndicator (Finset.univ : Finset κ)) B := by
      congr 1; funext l; simp [towerIndicator]
    rw [e1, deg_eq_wt (p := p) (dep := splitDepth κ n) (n := n) (fun _ => le_rfl) _ a,
      deg_eq_wt (p := p) (dep := fun _ : κ => n) (n := n) (fun _ => le_rfl) _ B, G_iso p B a ha]
  have hOT : ∀ S : Finset (Mon (splitDepth κ n)), S ⊆ G.support →
      ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈ PolynomialsDegreeLT p (templateDepth ι κ φ n s) (JetTheory.Kb p) N :=
    fun S hS => Submodule.sum_mem _ fun a ha => by
      have h1 := splitPoint_monomial_mem_weightedDegreeLE (φ := φ) (s := s) p hn hk ρ hρ a
      rw [hdeg a (hS ha)] at h1
      have h2 := dLe_mul (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact mem_dLt.2 fun b hb => (mem_dLe.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => thC k s * N < deg p (towerIndicator (FalseSide κ)) a), G.coeff a • σ (monomial a 1) * A ∈
      indGt (templateDepth ι κ φ n s) (JetTheory.Kb p) (auxiliaryPoint p (JetTheory.Kb p) (y' (.inl ())))
        (towerIndicator (RelationTowers (ι := ι) (φ := φ) (s := s) κ)) (thC k s * N) := by
    refine hC1f p (templateDepth ι κ φ n s) (yv (s := s) (k := k) n z ρ u (.inl ())) (y' (.inl ())) _ _ (thC k s * N)
      (fun l _ => hmod _ l) subset_rfl ?_
    have h0 : auxiliaryPoint p (JetTheory.Kb p) (yv (s := s) (k := k) n z ρ u (.inl ())) = 0 :=
      funext fun l => by simp [auxiliaryPoint, yv]
    rw [h0, indGt_zero]
    refine Submodule.sum_mem _ fun a ha => ?_
    have ha2 := (Finset.mem_filter.1 ha).2
    have h1 := splitPoint_monomial_order_relationTowers (φ := φ) (s := s) p hn ρ a
    have h2 : σ (monomial a 1) ∈ weightedDegreeGT p (templateDepth ι κ φ n s) (JetTheory.Kb p)
        (towerIndicator (RelationTowers (ι := ι) (φ := φ) (s := s) κ)) (thC k s * N) :=
      mem_dGt.2 fun b hb => ha2.trans_le (mem_dGe.1 h1 b hb)
    have h3 := dGt_mul_dGe h2 (mem_dGe.2 fun b _ => deg_nonneg (hω _) b : A ∈ weightedDegreeGE p _ _ _ 0)
    rw [add_zero] at h3
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  have hgrid : ∀ g : ι → Fin (bT ι n s k + 1),
      ∑ a ∈ G.support.filter (fun a => ¬ thC k s * N < deg p (towerIndicator (FalseSide κ)) a), G.coeff a • σ (monomial a 1) * A ∈
        indGt (templateDepth ι κ φ n s) (JetTheory.Kb p) (auxiliaryPoint p (JetTheory.Kb p) (y' (.inr (.inr (i, g)))))
          (towerIndicator (StageTowers (ι := ι) (φ := φ) κ i)) (2 * thC k s * N) := by
    intro g
    refine hC1f p (templateDepth ι κ φ n s) (yv (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))) (y' (.inr (.inr (i, g)))) _ _
      (2 * thC k s * N) (fun l _ => hmod _ l) subset_rfl ?_
    refine Submodule.sum_mem _ fun a ha => ?_
    obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
    have hsplit : deg p (towerIndicator (Finset.univ : Finset (Bool × κ))) a =
        deg p (towerIndicator (FalseSide κ)) a + deg p (towerIndicator (TrueSide₂ κ)) a := by
      rw [← deg_add_w]; congr 1; funext bc
      rcases bc with ⟨b, c⟩; cases b <;> simp [towerIndicator, FalseSide, TrueSide₂]
    have hE : 2 * thC k s * N < deg p (towerIndicator (TrueSide₂ κ)) a := by
      have := hdeg a ha1; push_neg at ha2; linarith
    have h1 := splitPoint_monomial_index_gridPoint (p := p) (φ := φ) (s := s) hn z ρ u i g a
    have h2 : σ (monomial a 1) ∈ indGt (templateDepth ι κ φ n s) (JetTheory.Kb p)
        (auxiliaryPoint p (JetTheory.Kb p) (yv (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))
        (towerIndicator (StageTowers (ι := ι) (φ := φ) κ i)) (2 * thC k s * N) :=
      Submodule.mem_comap.2 (mem_dGt.2 fun b hb => hE.trans_le (mem_dGe.1 h1 b hb))
    have h3 := indGt_mul (hω _) h2 A
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  unfold MemWordSpace
  refine ⟨add_mem (hOT _ (Finset.filter_subset _ _)) (hOT _ (Finset.filter_subset _ _)), ?_⟩
  show _ ∈ WordSpace₂ p (templateDepth ι κ φ n s) N y' (Gam κ n i) ⊔ WordSpace₂ p (templateDepth ι κ φ n s) N y' (RelationTowerWord κ n)
  refine Submodule.mem_sup.2 ⟨⟨_, hOT _ (Finset.filter_subset _ _)⟩, ?_, ⟨_, hOT _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  unfold Gam
  refine mem_wordSpace_sups₂ p _ N y' _ _ (hgrid _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact hgrid g

section
open Claim
open Place

theorem uniformizerPowMem_holds₃ : UniformizerPowMem := by
  intro h1f ι κ φ _ _ _ n s k _ _ _ c4 c5 _ z ρ u p _ N y' hu hy i f gg E A DA _ hE hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (by omega)
  have cong : ∀ v l, yv (s := s) (k := k) (m + 1) z ρ u v l ≡ y' v l [ZMOD (p : ℤ) ^ templateDepth ι κ φ (m + 1) s l] :=
    fun v l => (hy v l).symm.of_dvd (pow_dvd_pow _ (by unfold templateDepth; split <;> omega))
  have dU := (c9d ι κ φ (m + 1) s k (fun _ => 0) u p c4 (fun _ => by simp) hu).1 i i.2 f
  have iU := fun y : TemplateTower ι κ φ s → ℤ => tr_bar_sub_mem (p := p) (m := m) (T := StageTowers (ι := ι) (φ := φ) κ i)
    (fun l => by simp [StageTowers]) y (u i f)
  generalize emb (κ := κ) (φ := φ) (s := s) p (m + 1) (bar p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) = U
    at dU iU ⊢
  have h0 : 0 < templateDepth ι κ φ (m + 1) s (.inr (.inr (.inl (i, f)))) := Nat.one_pos
  have tπ := fun y => tr_X_zero (p := p) (K := JetTheory.Kb p) y _ h0
  have dπ := fun ω j => X_pow_mem (p := p) (K := JetTheory.Kb p) (ω := ω) (m := 0) h0 rfl j
  simp only [pow_zero, pow_one] at dπ
  generalize (X (bottom _ h0) : O (JetTheory.Kb p) (templateDepth ι κ φ (m + 1) s)) = π at tπ dπ
  have dπ1 : π ∈ weightedDegreeLE p _ _ 1 k := by
    have := PowerLocus.dLe_of_dEq (dπ 1 1)
    rw [pow_one] at this
    exact weightedDegreeLE_mono (by simpa using hk) this
  refine mem_wordSubmodule_iff.1 ?_
  have eU : U ^ E = (π + (U - π)) ^ E := by rw [add_sub_cancel]
  rw [wordSubmodule_inf_eq_sup, eU, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j hj => ?_
  have hjE : j ≤ E := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have hOT : π ^ j * (U - π) ^ (E - j) * A ∈ PolynomialsDegreeLT p (templateDepth ι κ φ (m + 1) s) (JetTheory.Kb p) N :=
    PowerLocus.dLt_of_dLe (dLe_mul (dLe_mul (dLe_pow dπ1 j) (dLe_pow (Submodule.sub_mem _ dU dπ1) _)) hA) (by
      rw [Nat.cast_sub hjE]
      linarith)
  by_cases hj' : (gg + thC k s) * N < j
  · refine Submodule.mem_sup_right (mem_wordSubmodule_iff.2 ⟨hOT, h1f p _ _ _ _ _ _ (fun l _ => cong (.inl ()) l) subset_rfl ?_⟩)
    have e : auxiliaryPoint p (JetTheory.Kb p) (yv (κ := κ) (s := s) (k := k) (m + 1) z ρ u (.inl ())) = 0 :=
      funext fun _ => Int.cast_zero
    show π ^ j * (U - π) ^ (E - j) * A ∈ _
    rw [e, indGt_zero, mul_assoc]
    refine PowerLocus.dGt_mul (PowerLocus.zero_le_towerIndicator _)
      (PowerLocus.dGt_of_dGe (PowerLocus.dGe_of_dEq (dπ _ j)) ?_) _
    rwa [towerIndicator, if_pos (Finset.mem_singleton_self _), mul_one]
  · have idx : ∀ y : TemplateTower ι κ φ s → ℤ, y (.inr (.inr (.inl (i, f)))) = eval (fun l => y (.inl l)) (u i f) →
        π ^ j * (U - π) ^ (E - j) * A ∈ indGt (templateDepth ι κ φ (m + 1) s) (JetTheory.Kb p) (auxiliaryPoint p (JetTheory.Kb p) y)
          (towerIndicator (StageTowers κ i)) (2 * thC k s * N) := fun y e => by
      have h1 := PowerLocus.dGe_of_dEq (dπ (towerIndicator (StageTowers κ i)) 1)
      rw [pow_one, Nat.cast_one, one_mul, towerIndicator, if_pos (by simp [StageTowers])] at h1
      refine mul_pow_mul_mem (PowerLocus.zero_le_towerIndicator _) ?_ ?_ _ _
      · rw [map_sub, tπ, ← sub_sub, e]
        exact Submodule.sub_mem _ (iU y) h1
      · rw [Nat.cast_sub hjE]
        linarith
    have grid : ∀ g, π ^ j * (U - π) ^ (E - j) * A ∈ AA p (templateDepth ι κ φ (m + 1) s) N y'
        (.atom (.t (.inr (.inr (i, g))) (StageTowers κ i) (2 * thC k s))) := fun g =>
      mem_wordSubmodule_iff.2 ⟨hOT, h1f p _ _ _ _ _ _ (fun l _ => cong (.inr (.inr (i, g))) l) subset_rfl
        (idx _ (by simp only [yv]))⟩
    refine Submodule.mem_sup_left (mem_wordSubmodule_sups (grid _) fun w hw => ?_)
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact grid g

end

open AbcFoundations.WittJets.WittPolynomials.DiagonalLocus (dLe_of_le towerIndicator_nonneg) in
theorem taylorExpansionAtCopy_holds₃ : TaylorExpansionAtCopy := by
  intro _h1f ι κ φ _ _ _ n s k _ _ _ hn _ _ z ρ u p _ N y' hcong i C A DC DA _ hC hA hN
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
    have hB := TowerCopyTaylorExpansion.ev_dLe' (depth_le (ι := ι) (κ := κ) (φ := φ) (s := s)) zero_le_one
      (TowerCopyTaylorExpansion.copyPoint_mem_degreeFiltration_univ (p := p) i) (D_dLe J hC)
    have hH := TowerCopyTaylorExpansion.ev_monomial_dLe' (depth_le (ι := ι) (κ := κ) (φ := φ) (s := s))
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
    have hB := TowerCopyTaylorExpansion.ev_dLe' (depth_le (ι := ι) (κ := κ) (φ := φ) (s := s)) le_rfl
      (TowerCopyTaylorExpansion.copyPoint_mem_degreeFiltration_of_lt (p := p) hi') (D_dLe J hC)
    have hH := TowerCopyTaylorExpansion.ev_monomial_dLe' (depth_le (ι := ι) (κ := κ) (φ := φ) (s := s))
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
      have hI := TowerCopyTaylorExpansion.ev_monomial_indGt' (depth_le (ι := ι) (κ := κ) (φ := φ) (s := s))
        (TowerCopyTaylorExpansion.delta_isobaric_index_neg_one (p := p) i _ hy) hJ'
      have := indGt_mul (towerIndicator_nonneg _) hI (embedCopy (κ := κ) (φ := φ) p i (D p (JetTheory.Kb p) J C) * A)
      convert this using 1
      ring
    refine ⟨hOT, ?_⟩
    unfold Gam
    refine mem_wordSpace_sups_of_forall _ _ (hpt _) fun w hw => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact hpt g

end AbcNumberFields.BlockC.Sized
