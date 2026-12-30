module

public import AbcConjecture.Foundations.HarderNarasimhan.FiberLaws
public import AbcConjecture.Foundations.HarderNarasimhan.Additivity
import AbcConjecture.Foundations.HarderNarasimhan.RoundedLabels.LimitLemmas

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard HarderNarasimhan RoundedLabels
variable {K : Type} [Field K] [Infinite K] {M : FiniteLengthSystem.{0} K}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → FiberFiltration M) (s : OnePoint K)
theorem hInf_degen {M' : FiniteLengthSystem.{0} K} (d : FiniteLengthSystem.Degen M M') (s') :
    nrm (hInf p N z s) ≤ nrm (hInf p N (fun v => d.fil (z v)) s') := by
  have smul : ∀ (c : ℝ≥0) x, d.fil (c • x) = c • d.fil x := Fil.mapVal_smul _ _ _
  have cont : Continuous d.fil := (Fil.mapVal_lip _ (d.lengthGr Unit) (d.gr_top Unit)).continuous
  have lim := tendsto_hInf p N (fun v _ => (cont.tendsto _).comp (tendsto_roundedLabel p (z v))) s'
  refine le_of_tendsto_of_tendsto' ((tendsto_strongFiber_roundedLabel p N z s).dist tendsto_const_nhds)
    (lim.dist tendsto_const_nhds) fun f => ?_
  obtain ⟨D, hD⟩ := exists_isLevel_roundedLabel p N f z
  obtain ⟨D', hD'⟩ := exists_isLevel p N f (y := fun v => d.fil (lab p f (z v))) fun v _ =>
    ⟨_, smul _ _ ▸ intLab_degen d (isIntegerLabel_roundedLabel p f (z v))⟩
  have level := norm_harderNarasimhan_fiber_le_degeneration d D D' (hD'.g.trans hD.g.symm) (fun v => by rw [hD'.z, hD.z, smul]) _ _
    (pt_ne_zero (root p f s)) (pt_ne_zero (root p f s'))
  rw [hD.fib, hD'.fib, nrm_smul, nrm_smul] at level
  exact le_of_mul_le_mul_left level (NNReal.coe_pos.2 (pow_ne p f).bot_lt)
theorem hInf_keeps {n n' : FiberFiltration M} (hn : Fil.Opp n n') (hk : ∀ v ∈ N, Fil.Keeps n n' (z v)) :
    Fil.Keeps n n' (hInf p N z s) :=
  have kept := hn.keepsSub_lattice
  hInf_step_mem p N (𝒟 := {S | Fil.KeepsSub n n' S}) kept.2.1 kept.1 kept.2.2.2.2 (keeps_harderNarasimhan_fiber n n' hn) hk s
private theorem keep_level {n n' : FiberFiltration M} (hn : Fil.Opp n n') (hk : ∀ v ∈ N, Fil.Keeps n n' (z v)) (f : ℕ)
    (m : OnePoint K → ℕ) :
    hInf p N (fun v => lab p f (z v) ⊞₂ (m v / p ^ f : ℝ≥0) • lab p f n) s =
      hInf p N (fun v => lab p f (z v)) s ⊞₂ (∑ v ∈ N, m v / p ^ f : ℝ≥0) • lab p f n := by
  obtain ⟨c, -, hc, keeps⟩ := exists_cells hn (inv_ne_zero (pow_ne p f)) 0 (p ^ f * f)
  rw [inv_inv, Fil.addConst_zero, ← pow_smul_roundedLabel] at hc
  have kept := hn.keepsSub_lattice
  have mult : ∀ t : ℝ≥0, (p : ℝ≥0) ^ (f + f) • (t / p ^ f) • lab p f n = t • c.z := fun t => by
    rw [hc, smul_smul, smul_smul, pow_add, mul_assoc, mul_div_cancel₀ _ (pow_ne p f), mul_comm]
  have int : ∀ v, IsIntegerLabel ((p : ℝ≥0) ^ (f + f) • lab p f (z v)) (p ^ f * (p ^ f * f)) := fun v => by
    simpa only [pow_add, mul_smul, Nat.cast_pow] using (isIntegerLabel_roundedLabel p f (z v)).smul (p ^ f)
  obtain ⟨D, hD⟩ := exists_isLevel p N (f + f) (y := fun v => lab p f (z v)) fun v _ => ⟨_, int v⟩
  obtain ⟨D', hD'⟩ := exists_isLevel p N (f + f)
    (y := fun v => lab p f (z v) ⊞₂ (m v / p ^ f : ℝ≥0) • lab p f n) fun v _ =>
      ⟨_, by rw [smul_box, mult]; exact (int v).box (c.int.smul _)⟩
  have labels : ∀ v, Fil.Keeps c.z c.z' (D.z v) := fun v a => by
    rw [hD.z, Fil.smul_step (pow_ne p _)]
    exact keeps _ (roundedLabel_step_mem p (𝒟 := {S | Fil.KeepsSub n n' S}) kept.2.1 kept.1 (hk _ (node_mem N v)) f _)
  have level := hnCurve_fiber_boxAdd_level c D D' (hD'.g.trans hD.g.symm) labels (fun v => m (node N v))
    (fun v => by rw [hD'.z, hD.z, smul_box, mult]) _ (pt_ne_zero (root p (f + f) s))
  rw [hD.fib, hD'.fib, sum_node N m, ← mult, ← smul_box, Nat.cast_sum, Finset.sum_div] at level
  exact smul_cancel (pow_ne p _) level
theorem hInf_keep {n n' : FiberFiltration M} (hn : Fil.Opp n n') (hk : ∀ v ∈ N, Fil.Keeps n n' (z v)) (a : OnePoint K → ℝ≥0) :
    hInf p N (fun v => z v ⊞₂ a v • n) s = hInf p N z s ⊞₂ (∑ v ∈ N, a v) • n := by
  have left := tendsto_hInf p N
    (fun v _ => tendsto_box (tendsto_roundedLabel p (z v)) (tendsto_smul (tendsto_floor p (a v)) (tendsto_roundedLabel p n))) s
  have right := tendsto_box (tendsto_strongFiber_roundedLabel p N z s)
    (tendsto_smul (tendsto_finsetSum N fun v _ => tendsto_floor p (a v)) (tendsto_roundedLabel p n))
  exact tendsto_nhds_unique left (right.congr fun f => (keep_level p N z s hn hk f _).symm)
theorem hInf_add {𝒰 𝒰' : Set (Lat M)} (h : Indep 𝒰 𝒰') (hz : ∀ v ∈ N, ∀ a, PP.Word 𝒰 Unit ((z v).step a))
    (hz' : ∀ v ∈ N, ∀ a, PP.Word 𝒰' Unit ((z' v).step a)) :
    hInf p N (fun v => z v ⊞₂ z' v) s = hInf p N z s ⊞₂ hInf p N z' s := by
  refine tendsto_nhds_unique
    (tendsto_hInf p N (fun v _ => tendsto_box (tendsto_roundedLabel p (z v)) (tendsto_roundedLabel p (z' v))) s)
    ((tendsto_box (tendsto_strongFiber_roundedLabel p N z s) (tendsto_strongFiber_roundedLabel p N z' s)).congr fun f => ?_)
  obtain ⟨E, hE⟩ := exists_isLevel_roundedLabel p N f z
  obtain ⟨E', hE'⟩ := exists_isLevel_roundedLabel p N f z'
  obtain ⟨E'', hE''⟩ := exists_isLevel p N f (y := fun v => lab p f (z v) ⊞₂ lab p f (z' v)) fun v _ =>
    ⟨_, by rw [smul_box]; exact (isIntegerLabel_roundedLabel p f _).box (isIntegerLabel_roundedLabel p f _)⟩
  have words : ∀ {𝒱 : Set (Lat M)} {y : FiberFiltration M}, (∀ a, PP.Word 𝒱 Unit (y.step a)) →
      ∀ a, PP.Word 𝒱 Unit (((p : ℝ≥0) ^ f • lab p f y).step a) := fun hy a => by
    rw [Fil.smul_step (pow_ne p _)]
    exact roundedLabel_step_mem p (𝒟 := {A | PP.Word _ Unit A}) (PP.Word.top _) (.bot _) hy f _
  have level := HarderNarasimhan.add h E E' E'' (fun v => hE.z v ▸ words (hz _ (node_mem N v)))
    (fun v => hE'.z v ▸ words (hz' _ (node_mem N v))) ⟨hE'.g.trans hE.g.symm, hE''.g.trans hE.g.symm⟩
    (fun v => by rw [hE''.z, hE.z, hE'.z, smul_box]) _ (pt_ne_zero (root p f s))
  rw [hE.fib, hE'.fib, hE''.fib, ← smul_box] at level
  exact (smul_cancel (pow_ne p _) level).symm
end AbcFoundations.JetTheory
