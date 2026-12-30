import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.RenamingStatement
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.Statement

noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Line
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA ResData Digits Core)

private theorem smul_zero_at {p : ℕ} [Fact p.Prime] {v : WittVec p} {l : ℕ} (c : Witt p) (h : v l = 0) :
    (c • v) l = 0 := by
  rw [Finsupp.smul_apply, h, _root_.smul_zero]

private theorem ne_zero_of_smul {p : ℕ} [Fact p.Prime] {v : WittVec p} {l : ℕ} {c : Witt p} (h : (c • v) l ≠ 0) :
    v l ≠ 0 := fun e => h (smul_zero_at c e)

theorem lineRenaming_of (far : LineAtFar) (swe : SwapExists) (mvf : MoveVecFacts) (fname : FarName)
    (zon : ZetaOnName) (lmove : ModelLineMove) (words : WordsReachOn) (fwm : FarWordMove) (forb : FarOrbit)
    (hz : HypZeta) (okeeps : ModelOffKeeps) (rlaws : RenamingLaws) (mcancel : ModelCancelFar) : LineRenaming := by
  intro lim p _ _ W _ D S U lam m hU hI ok ι Ω κ X φ hφ Λ h g v j link h0 hu hj hg0 hgh hmv
  obtain ⟨i, hiL, hvar, hfix⟩ := fname p W m ι h
    (insert 0 (v.support ∪ v.support.biUnion fun l => (g.1 (eA l)).support))
  have hi0 : i ≠ 0 := fun e => hiL (e ▸ Finset.mem_insert_self _ _)
  have hvi : v i = 0 := by
    by_contra hne
    exact hiL (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finsupp.mem_support_iff.2 hne)))
  have hgi : ∀ l, v l ≠ 0 → g.1 (eA l) i = 0 := fun l hl => by
    by_contra hne
    exact hiL (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨l, Finsupp.mem_support_iff.2 hl, Finsupp.mem_support_iff.2 hne⟩)))
  obtain ⟨s, hs⟩ := swe p m i
  obtain ⟨h0', hu', hi', hsmul⟩ := mvf p m g v i h0 hg0 hgh hu
  obtain ⟨ov, e1⟩ := far p m Ω κ X Λ s i v j hs h0 hvi hu hj
  obtain ⟨ov', e2⟩ := far p m Ω κ X Λ s i (moveVec g v) j hs h0' (hi' hgi) hu' hj
  have orb := forb lim words fwm hz lmove p W D S U lam m hU hI ok ι Ω κ X φ hφ link Λ.toOrbitPoints h g s i
    ((p : Witt p) ^ (m + 1 - j) • v) hs hi0 (smul_zero_at _ h0) (smul_zero_at _ hvi) hg0 hgh
    (fun l hl => ⟨hgi l (ne_zero_of_smul hl), hmv l (ne_zero_of_smul hl)⟩) hvar hfix
  rw [hsmul] at orb
  have ln_adms : IsAdmissibleModule (ln (eA i : AA p m) (m + 1 - j)) := .inl (fg_line _ _)
  have sp_adms : IsAdmissibleModule (sp (eA i : AA p m)) := .inl (Submodule.fg_span_singleton _)
  have on := zon p W D S U lam m hU hI ok ι i (m + 1 - j) (Nat.sub_le _ _)
  replace e1 := congrArg (homFiltration hφ) e1
  replace e2 := congrArg (homFiltration hφ) e2
  simp only [homFiltration, FiniteLengthSystem.mapFiltration_box] at e1 e2
  rw [← homFiltration, ← homFiltration, ← homFiltration, ← homFiltration, link _ ln_adms, link _ sp_adms] at e1 e2
  replace e1 := congrArg (h • ·) e1
  simp only [(rlaws p W h).1, hfix _ on.1, hfix _ on.2] at e1
  rw [orb] at e1
  refine mcancel p W D S U lam m hU hI ok ι i (m + 1 - j) _ _ (Nat.sub_le _ _) (fun n hup hdn => ⟨?_, ?_⟩)
    (e1.trans e2.symm)
  · exact (rlaws p W h).2 n _ (hfix _ hup) (hfix _ hdn)
      (okeeps p W D S U lam m hU hI ok ι Ω κ X φ hφ link i _ n ov hup hdn)
  · exact okeeps p W D S U lam m hU hI ok ι Ω κ X φ hφ link i _ n ov' hup hdn

end AbcNumberFields.DegreeFree.Continued.Line
