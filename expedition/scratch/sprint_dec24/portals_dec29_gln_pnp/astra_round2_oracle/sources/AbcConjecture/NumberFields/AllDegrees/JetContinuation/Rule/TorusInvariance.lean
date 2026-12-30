import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Rule.TorusStatement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcNumberFields.DegreeFree AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA ResData Digits Core)

namespace TorusKeeps

theorem keeps_boxSum {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} (N : Lvl M) {σ : Type} (s : Finset σ) (u : σ → M.F)
    (hu : ∀ α ∈ s, N.Keeps (u α)) : N.Keeps (JetTheory.finsetBoxSum s u) := by
  have key : ∀ l : List σ, (∀ α ∈ l, N.Keeps (u α)) → N.Keeps ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => exact fun _ => by simpa using N.opp.keeps_smul N.opp.keeps_left 0
    | cons a l ih =>
      intro hl
      exact N.opp.keeps_box (hl a (List.mem_cons_self ..)) (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
  exact key _ fun α hα => hu α (Finset.mem_toList.1 hα)

theorem homogeneous_line_basis {p m : ℕ} (a c : ℕ) (i : ℕ) :
    Homog (Finsupp.single a 1) (ln (eA c : AA p m) i) := by
  refine le_antisymm (le_trans (le_inf le_rfl ?_) (le_iSup (fun d => ln (eA c : AA p m) i ⊓ onW p m _ d)
    ((Finsupp.single a 1 : ℕ →₀ ℤ) c))) (iSup_le fun _ => inf_le_left)
  refine Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.smul_mem _ _ ?_))
  exact Finsupp.single_mem_supported _ _ rfl

variable {p : ℕ} [Fact p.Prime] {W : ResData p} {Dg : Digits W} [W.IsDense] (S : Sys Dg) {U : Set ℝ} {lam : ℝ≥0}
  (ok : Ok p (gam U) lam)
include ok

private theorem smul_modelZeta_line_eq_moved_form {m : ℕ} (ι : ℕ ↪ ℕ) (g : JetTheory.Ren) {a : AA p m} (ha : IsUnimodularVector a) {i : ℕ}
    (hi : i ≤ m + 1) : g • S.zM (gam U) lam ι (ln a i) = S.G (gam U) (m + 1) i (variableMap₂ g (fm ι a)) := by
  rw [S.moduleZeta_eq_frameZeta_of_fg (fg_line a i), S.frameZeta_lineModule ok.pf ha hi, (S.isNormalPoint_exactJet ok.pf hi).eqv g _ (unif_form_of_unimodular ha)]

end TorusKeeps

open TorusKeeps in
theorem torusKeeps : TorusKeeps := by
  intro p _ _ W _ D S U lam m _ _ ok R A _ _ Z h g l _ _ _ hren a
  refine keeps_boxSum _ _ _ fun k _ => keeps_boxSum _ _ _ fun j _ => (frameLevel R h g (nameOf A l)).opp.keeps_smul ?_ _
  have hj : (j : ℕ) + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.1 j.2)
  have e : S.G (gam U) (m + 1) ((j : ℕ) + 1) (Z k) = FiniteLengthSystem.mapFiltration₂ _ ((R.hφ.comp (W.act_length h)) Unit)
      (R.X.act.fil g (R.X.ζ (ln (eA (nameOf A k)) ((j : ℕ) + 1)))) := by
    rw [← hren k, ← smul_modelZeta_line_eq_moved_form S ok _ h (isUnimodularVector_frameVector g _) hj, ← R.val _ (.inl (fg_line _ _)),
      R.X.equi g _ (.inl (fg_line _ _)), map_line₂]
    rfl
  rw [e]
  refine (JetTheory.keeps_mapFiltration_iff _ _).2 ((JetTheory.keeps_mapFiltration_iff _ _).2 ?_)
  exact R.X.weightedLevel_keeps_zeta_of_homog (.inl (fg_line _ _)) (homogeneous_line_basis _ _ _)

end AbcNumberFields.DegreeFree.Continued
