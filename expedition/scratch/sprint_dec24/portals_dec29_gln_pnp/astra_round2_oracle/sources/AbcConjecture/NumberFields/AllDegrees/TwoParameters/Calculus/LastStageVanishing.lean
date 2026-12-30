import AbcConjecture.NumberFields.AllDegrees.TwoParameters.Calculus.Statement
import AbcConjecture.NumberFields.Calculus.LastStageVanishing
import AbcConjecture.NumberFields.Calculus.TemplateInequalities

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.BlockC.Gridded.Over
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Calc
open AbcFoundations.WittJets (LatticeWord relativeFinrank)
variable [Size]

namespace EndStage
variable {ι κ : Type} {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem ev_emb_pointVal [Fintype ι] (z : ι → Witt p) (ρ : κ → MvPolynomial ι (Witt p)) (pl : ℕ → ι) (i : Fin s)
    (F : O (JetTheory.Kb p) fun _ : ι => n) :
    ev (JetTheory.Kb p) (templateDepth ι κ Unit n s) (pointVal (s := s) (k := k) n z ρ pl (.inr (.inl i)))
        (emb (κ := κ) (φ := Unit) (s := s) p n F) = ev (JetTheory.Kb p) (fun _ : ι => n) z F := by
  unfold emb ev
  rw [MvPolynomial.aeval_rename]
  congr 2
  funext v
  simp [pointVal, Pt.frob, pointBase, mainTowerVarEmbedding, templateDepth]

theorem pointVal_eq_of_mem [Fintype ι] [Fintype κ] (z : ι → Witt p) (ρ : κ → MvPolynomial ι (Witt p)) (pl : ℕ → ι) (i j : Fin s)
    (hij : i ≤ j) : ∀ l ∈ StageTowers κ i, pointVal (s := s) (k := k) n z ρ pl (.inr (.inl i)) l =
      pointVal (s := s) (k := k) n z ρ pl (.inr (.inl j)) l := by
  intro l hl
  have key : pointBase (s := s) (k := k) n z ρ pl (.inr (.inl i)) l =
      pointBase (s := s) (k := k) n z ρ pl (.inr (.inl j)) l := by
    rcases l with m | c | jf | ⟨j', m⟩ | w
    · rfl
    · rfl
    · rfl
    · simp only [StageTowers, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      simp [pointBase, hl, le_trans hl hij]
    · rfl
  simp only [pointVal, Pt.frob, key]

theorem size_pos (k : ℕ) : (0 : ℝ) < Size.sz k := by exact_mod_cast (show 0 < Size.sz k by have := Size.big k; omega)

end EndStage

open EndStage in
theorem endStage : EndStage := by
  intro h1 h1e hloc h2 h9 h10 ι κ _ _ n s k hι hκ hn0 hnk hLg p _ z ρ pl g τ γ x N dp dq hρ hp hN hN3
    hdp hgap hrules hfit F hF
  by_contra hne
  obtain ⟨i, hi, G, hG, hG0⟩ := exists_newS_of_ev_ne p _ τ γ _ z s F hF hne
  have hs : 0 < s := by omega
  have hk : 1 ≤ k := by omega
  have hsk := hLg.le
  have hθ := hLg.pos
  have h11a := hLg.count
  have h11d := bound_nu k s hk hsk
  have h11f : (4 * k ^ 2 + 2 * k + 1) * k ≤ Size.sz k := by
    have := Size.big k
    nlinarith [Nat.mul_le_mul hk (le_refl (k ^ 2)), Nat.mul_le_mul hk (le_refl k)]
  have hNpos : 0 < N := lt_of_lt_of_le (size_pos k) hN
  let i' : Fin s := ⟨i, hi⟩
  let L : Fin s := ⟨s - 1, by omega⟩
  have hiL : i' ≤ L := Fin.le_iff_val_le_val.2 (by simp only [i', L]; omega)
  set yv := pointVal (s := s) (k := k) n z ρ pl with hyv
  have h9' := h9 ι κ n s k hι hκ hn0 hnk hLg p z ρ pl g τ γ x N hfit (fun c => (hρ c).1) hp hN hN3
    i' (fun _ => G) (fun _ => hG)
  have hev : ev (JetTheory.Kb p) (templateDepth ι κ Unit n s) (yv (.inr (.inl L)))
      (∏ _a : Fin (mC k s (i' + 1) N), emb (κ := κ) (φ := Unit) (s := s) p n G) ≠ 0 := by
    rw [map_prod]
    simp only [hyv, ev_emb_pointVal z ρ pl L G]
    rw [Finset.prod_const]
    exact pow_ne_zero _ hG0
  have hE := h1e p (templateDepth ι κ Unit n s) N yv (.inr (.inl L)) (thC k s) (Kw κ n x i')
    (∏ _a : Fin (mC k s (i' + 1) N), emb (κ := κ) (φ := Unit) (s := s) p n G) hev hθ
    (fun R hR => h9' R
      (mem_dLe_of_dLt p _ (StageTowers (ι := ι) (φ := Unit) κ i') hNpos.le (theta_le_mu hθ _) hR).1
      (mem_dLe_of_dLt p _ (StageTowers (ι := ι) (φ := Unit) κ i') hNpos.le (theta_le_nu k s _) hR).2)
  have hL : (LatticeWord.atom (Letter.t (.inr (.inl L)) Finset.univ (thC k s)) :
      LatticeWord (Letter (TemplateTower ι κ Unit s) (TemplatePoint ι s (bT ι n s k)))) = TruePointWord κ n L := by
    simp only [TruePointWord, L, stageTowers_last hs]
  rw [hL] at hE
  have hC10 := h10 h1 hloc h2 ι κ n s k hι hκ hn0 hnk hLg p z ρ pl x N dp dq hρ hp hN hN3
    hdp hgap hrules i'
  have hAw : aWord p (templateDepth ι κ Unit n s) N yv (TruePointWord κ n i') ≤ aWord p (templateDepth ι κ Unit n s) N yv (TruePointWord κ n L) := by
    have hsub : StageTowers (ι := ι) (φ := Unit) κ i' ⊆ StageTowers (ι := ι) (φ := Unit) κ L := by
      rw [show StageTowers (ι := ι) (φ := Unit) κ L = Finset.univ from stageTowers_last hs]; exact Finset.subset_univ _
    have hc := hloc p (templateDepth ι κ Unit n s) (yv (.inr (.inl i'))) (yv (.inr (.inl L)))
      (StageTowers (ι := ι) (φ := Unit) κ i') (StageTowers (ι := ι) (φ := Unit) κ L) (thC k s * N)
      (fun l hl j _ => by rw [hyv, pointVal_eq_of_mem z ρ pl i' L hiL l hl]) hsub
    exact Submodule.comap_mono hc
  have hC1 := h1 p (templateDepth ι κ Unit n s) N yv (TruePointWord κ n L) (TruePointWord κ n i') (Kw κ n x i')
  have hzero := hC1.2.2.2.2.1 hAw
  have htri := hC1.2.2.2.2.2.1
  have hcard := card_var_templateDepth_le (ι := ι) (κ := κ) (φ := Unit) hι hκ (by simp only [Fintype.card_unit]; omega) hnk hsk
  have hb : (Fintype.card (Var (templateDepth ι κ Unit n s)) : ℝ) ≤ N :=
    (Nat.cast_le.2 (hcard.trans h11f)).trans hN
  have hR := finrank_ratio (p := p) (dep := templateDepth ι κ Unit n s) (K := JetTheory.Kb p) hθ hNpos hb
  have hD := finrank_degreeLT_pos p (templateDepth ι κ Unit n s) hNpos
  have hlow : (thC k s / 2) ^ Fintype.card (Var (templateDepth ι κ Unit n s)) ≤
      (Module.finrank (JetTheory.Kb p) (weightedDegreeLT p (templateDepth ι κ Unit n s) (JetTheory.Kb p) 1 (thC k s * N)) : ℝ) /
        Module.finrank (JetTheory.Kb p) (TruncatedDistribution p (templateDepth ι κ Unit n s) (JetTheory.Kb p) N) :=
    (le_div_iff₀ (by exact_mod_cast hD)).2 hR
  have hrB : rB k s (i' : ℕ) / (Size.sz k : ℝ) ≤ rB k s s / (Size.sz k : ℝ) :=
    div_le_div_of_nonneg_right (latticeBound_mono (by simp only [i']; omega)) (size_pos k).le
  linarith

end AbcNumberFields.BlockC.Gridded.Over
