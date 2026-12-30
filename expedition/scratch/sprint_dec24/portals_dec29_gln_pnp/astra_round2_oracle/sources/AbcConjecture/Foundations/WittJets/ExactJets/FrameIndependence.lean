module
public import AbcConjecture.Foundations.WittJets.ExactJets.JetProjection
public import AbcConjecture.Foundations.WittJets.ExactJets.ConditionalIndependence
import AbcConjecture.Foundations.WittJets.ExactJets.FrameIndependence.UniformSums
import AbcConjecture.Foundations.WittJets.ExactJets.FrameIndependence.Coordinates

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets
open HCone JetTheory
variable {p m : ℕ} [Fact p.Prime] {W : ResData p} {D : Digits W}
namespace Sys
variable (S : Sys D) (γ : ℝ → ℝ≥0) (ι : ℕ ↪ ℕ)

def zD (g : FinitaryGLZModPow p m) {d : ℕ} (j : Fin d → ℕ) : W.M.F :=
  finsetBoxSum Finset.univ fun l : Fin d => S.G γ (m + 1) (j l) (fm ι (JetTheory.fr g l))

open Classical in
def zF (N : Sm p m) : W.M.F :=
  if h : ∃ q : FinitaryGLZModPow p m × Σ d, Fin d → ℕ, (∀ l, q.2.2 l ≤ m + 1) ∧ N = diag q.1 q.2.2 then
    S.zD γ ι h.choose.1 h.choose.2.2 else 0

variable {γ} {ι} [W.IsDense] (hγ : IsWindowProfile p γ) {g : FinitaryGLZModPow p m} {d : ℕ} {j : Fin d → ℕ} {N N' : Sm p m}
include hγ

private theorem zetaDiag_extend (hj : ∀ l, j l ≤ m + 1) {d' : ℕ} (h : d ≤ d') :
    S.zD γ ι g j = S.zD γ ι g fun l : Fin d' => if hl : (l : ℕ) < d then j ⟨l, hl⟩ else 0 := by
  refine Eq.symm ((JetFrame.sum_G_embed S (unif_frame g d') hγ (fun l => ?_) (Fin.castLEEmb h) fun l hl => ?_).trans
    (finsetBoxSum_congr₃ fun l _ => by simp))
  · split_ifs
    exacts [hj _, Nat.zero_le _]
  · exact dite_eq_right fun lt => hl ⟨⟨l, lt⟩, rfl⟩

theorem le_inner_jet_zetaDiag (hj : ∀ l, j l ≤ m + 1) {a : AA p m} (ha : IsUnimodularVector a) {i : ℕ} (hi : i ≤ m + 1)
    (h : ln a i ≤ diag g j) : i * profileInnerProduct p γ γ ≤ ip (S.G γ (m + 1) i (fm ι a)) (S.zD γ ι g j) := by
  obtain ⟨d₀, hd₀⟩ := fg_iff_le_low.1 (Submodule.fg_span_singleton (g.1.symm a))
  have low : g.1.symm a ∈ low p m (max d d₀) := JetFrame.mem_low.2 fun l hl =>
    JetFrame.mem_low.1 (hd₀ (Submodule.mem_span_singleton_self _)) l ((le_max_right d d₀).trans hl)
  rw [diag_extend (le_max_left d d₀)] at h
  rw [S.zetaDiag_extend hγ hj (le_max_left d d₀)]
  have hj' : ∀ l : Fin (max d d₀), (if hl : (l : ℕ) < d then j ⟨l, hl⟩ else 0) ≤ m + 1 := fun l => by
    split_ifs
    exacts [hj _, Nat.zero_le _]
  have unif := unif_form_of_unimodular (ι := ι) ha
  rw [JetFrame.fm_eq_sum_frame_coords low] at unif ⊢
  exact JetFrame.le_inner_boxSum_jet S (unif_frame g _) hγ hj' hi ((ln_le_diag_iff_pow_dvd_coords hj' hi).1 h).1 unif
theorem norm_sq_zetaDiag (hj : ∀ l, j l ≤ m + 1) : nrm (S.zD γ ι g j) ^ 2 = profileInnerProduct p γ γ * rlen (diag g j) ⊥ := by
  rw [← coneInner_self, length_diag_eq_sum hj, zD, JetFrame.inner_boxF_G_eq_pip_mul_sum_min S (unif_frame g d) hγ hγ hj hj]
  simp only [min_self]

private theorem le_inner_zetaDiag_zetaDiag {g' : FinitaryGLZModPow p m} {d' : ℕ} {j' : Fin d' → ℕ} (hj : ∀ l, j l ≤ m + 1)
    (hj' : ∀ l, j' l ≤ m + 1) (le : diag g j ≤ diag g' j') :
    profileInnerProduct p γ γ * rlen (diag g j) ⊥ ≤ ip (S.zD γ ι g j) (S.zD γ ι g' j') := by
  rw [coneInner_comm, length_diag_eq_sum hj, mul_comm, Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (inner_finsetBoxSum _ _ _)
  rw [coneInner_comm]
  exact S.le_inner_jet_zetaDiag hγ hj' (isUnimodularVector_frameVector g l) (hj l) ((le_iSup (fun l : Fin d => ln (JetTheory.fr g l) (j l)) l).trans le)

private theorem zetaDiag_congr {g' : FinitaryGLZModPow p m} {d' : ℕ} {j' : Fin d' → ℕ} (hj : ∀ l, j l ≤ m + 1)
    (hj' : ∀ l, j' l ≤ m + 1) (e : diag g j = diag g' j') : S.zD γ ι g j = S.zD γ ι g' j' := by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))
  rw [dist_sq_eq, S.norm_sq_zetaDiag hγ hj, S.norm_sq_zetaDiag hγ hj', ← e]
  linarith [S.le_inner_zetaDiag_zetaDiag (ι := ι) hγ hj hj' e.le]

theorem zF_diag_eq_zD (hj : ∀ l, j l ≤ m + 1) : S.zF γ ι (diag g j) = S.zD γ ι g j := by
  have ex : ∃ q : FinitaryGLZModPow p m × Σ d, Fin d → ℕ, (∀ l, q.2.2 l ≤ m + 1) ∧ diag g j = diag q.1 q.2.2 :=
    ⟨(g, ⟨d, j⟩), hj, rfl⟩
  rw [zF, dite_eq_left ex]
  exact S.zetaDiag_congr hγ ex.choose_spec.1 hj ex.choose_spec.2.symm
theorem zF_bot_eq_zero : S.zF γ ι (⊥ : Sm p m) = 0 := by
  rw [show (⊥ : Sm p m) = diag 1 (Fin.elim0 : Fin 0 → ℕ) from (iSup_of_empty _).symm,
    S.zF_diag_eq_zD hγ fun l => l.elim0, zD, Finset.univ_eq_empty, finsetBoxSum_empty₃]
theorem frameZeta_lineModule {a : AA p m} (ha : IsUnimodularVector a) {i : ℕ} (hi : i ≤ m + 1) :
    S.zF γ ι (ln a i) = S.G γ (m + 1) i (fm ι a) := by
  obtain ⟨g, rfl⟩ := ha
  have line : ln (JetTheory.fr g 0) i = diag g fun _ : Fin 1 => i :=
    (iSup_unique (f := fun l : Fin 1 => ln (JetTheory.fr g l) i)).symm
  rw [line, S.zF_diag_eq_zD hγ fun _ => hi, zD, Finset.univ_unique, finsetBoxSum_singleton₂]
  rfl
theorem zF_inN_and_fix_and_norm_sq_of_fg (h : N.FG) : InInvariantPolarCone (S.zF γ ι N) ∧ Fix (submoduleValues ι N) (S.zF γ ι N) ∧
    nrm (S.zF γ ι N) ^ 2 = profileInnerProduct p γ γ * rlen N ⊥ := by
  obtain ⟨g, d, j, hj, rfl⟩ := JetFrame.exists_diag_of_fg h
  rw [S.zF_diag_eq_zD hγ hj]
  refine ⟨(JetFrame.normal_and_fix_boxSum_jet S (unif_frame g d) hγ hj).1, (cone_fix _).1.finsetBoxSum₂ fun l _ => ?_, S.norm_sq_zetaDiag hγ hj⟩
  exact (S.G_fix hγ (hj l) (unif_form_of_unimodular (isUnimodularVector_frameVector g l))).mono fun ω ω' e =>
    congrFun ((funOf_submoduleValues_diag hj).2 ω ω' e) l
theorem smul_zetaFG_eq_zetaFG_map (h : N.FG) (g : FinitaryGLZModPow p m) : rho _ ι g • S.zF γ ι N = S.zF γ ι (mv g N) := by
  obtain ⟨g', d, j, hj, rfl⟩ := JetFrame.exists_diag_of_fg h
  rw [mv_diag, S.zF_diag_eq_zD hγ hj, S.zF_diag_eq_zD hγ hj, zD, renaming_smul_finsetBoxSum]
  refine finsetBoxSum_congr₃ fun l _ => ?_
  rw [(S.isNormalPoint_exactJet hγ (hj l)).eqv _ _ (unif_form_of_unimodular (isUnimodularVector_frameVector g' l)), vmv_rho_fm_eq_fm_apply]
  rfl
theorem le_inner_zetaFG (h : N'.FG) (le : N ≤ N') : profileInnerProduct p γ γ * rlen N ⊥ ≤ ip (S.zF γ ι N) (S.zF γ ι N') := by
  obtain ⟨g, d, j, hj, rfl⟩ := JetFrame.exists_diag_of_fg (fg_of_le h le)
  obtain ⟨g', d', j', hj', rfl⟩ := JetFrame.exists_diag_of_fg h
  rw [S.zF_diag_eq_zD hγ hj, S.zF_diag_eq_zD hγ hj']
  exact S.le_inner_zetaDiag_zetaDiag hγ hj hj' le
theorem inner_zF_zF_low_eq_pip_mul_length {γ' : ℝ → ℝ≥0} (hγ' : IsWindowProfile p γ') (le : N ≤ low p m d) :
    ip (S.zF γ ι N) (S.zF γ' ι (low p m d)) = profileInnerProduct p γ γ' * rlen N ⊥ := by
  obtain ⟨g, j, hg, hg', hj, rfl⟩ := exists_diag le
  rw [JetFrame.low_eq_diag hg hg', S.zF_diag_eq_zD hγ hj, S.zF_diag_eq_zD hγ' fun _ => le_rfl, length_diag_eq_sum hj, zD, zD,
    JetFrame.inner_boxF_G_eq_pip_mul_sum_min S (unif_frame g d) hγ hγ' hj fun _ => le_rfl]
  simp only [min_eq_left (hj _)]
theorem inner_zF_nonneg_of_inPlus (h : N.FG) {u : W.M.F} (hu : InPlus u) : 0 ≤ ip (S.zF γ ι N) u := by
  obtain ⟨g, d, j, hj, rfl⟩ := JetFrame.exists_diag_of_fg h
  rw [S.zF_diag_eq_zD hγ hj, coneInner_comm]
  refine le_trans (Finset.sum_nonneg fun l _ => ?_) (inner_finsetBoxSum _ _ _)
  rw [coneInner_comm]
  exact inner_nonneg_of_le_self (S.isNormalPoint_exactJet hγ (hj l)) (S.G_le hγ hγ le_rfl le_rfl (hj l)) (unif_form_of_unimodular (isUnimodularVector_frameVector g l)) hu
theorem inner_zetaFG_eq_profileLogIntegral_mul (h : N ≤ low p m d) :
    ip (FZ W (CoordinateRestriction₂ (nms (p ^ (m + 1)) ι d))) (S.zF γ ι N) = profileLogIntegral p γ * rlen N ⊥ := by
  obtain ⟨g, j, hg, hg', hj, rfl⟩ := exists_diag h
  rw [S.zF_diag_eq_zD hγ hj, length_diag_eq_sum hj, varFiltration_congr (JetFrame.funOf_frame_names hg hg').1 (JetFrame.funOf_frame_names hg hg').2, zD,
    JetFrame.mass_sum_G S (unif_frame g d) hγ hj]

end Sys
end AbcFoundations.WittJets
