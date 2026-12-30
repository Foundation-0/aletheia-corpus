module

public import AbcConjecture.Foundations.JetTheory.GradedStructure.Bundle
public import AbcConjecture.Foundations.JetTheory.GradedStructure.Tripod
import AbcConjecture.Foundations.HarderNarasimhan.LevelLimit.DestabilizingLine

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal
noncomputable section
namespace AbcFoundations.JetTheory.LevelLimit
open HCone HarderNarasimhan Matrix
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

theorem isIntegerLabel_autFiltration (u : M.toPP.defEndˣ) {x : M.F} {R : ℕ} (h : IsIntegerLabel x R) : IsIntegerLabel (autFiltration u x) R := by
  refine ⟨fun a => by rw [autFiltration_step, autFiltration_step, ← h.1], ?_, ?_⟩
  · rw [autFiltration_step, h.2.1]
    exact FiniteLengthSystem.eq_of_le_of_length_le₂ le_top (length_mapEnd_unit u _).ge
  · rw [autFiltration_step, h.2.2, PP.Sub.mapEnd_bot]

theorem isIntegerLabel_even_smul_wh {S : SL2Structure M} {m : ℕ} (hS : S.toIntGrading.Bdd m) (n : ℕ) (l : OnePoint K) :
    IsIntegerLabel (((2 * n : ℕ) : ℝ≥0) • S.wh l) (2 * n * m) := by
  rw [SL2Structure.wh, ← autFiltration_smul]
  exact isIntegerLabel_autFiltration _ (hS.intLab n)

theorem norm_wHat (S : SL2Structure M) (l : OnePoint K) : nrm (S.wh l) = nrm S.toIntGrading.w := by
  rw [← sq_eq_sq₀ (nrm_nonneg _) (nrm_nonneg _), ← coneInner_self, ← coneInner_self, SL2Structure.wh, inner_autF_autF]

variable (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] [IsAlgClosed K]

theorem hInf_eq_moved [DecidableEq K] (C : Finset (OnePoint (ZMod p))) {γ : GL (Fin 2) K}
    {b : OnePoint (ZMod p) → K} (hb : ∀ v, γ • (b v : OnePoint K) = rat p v) (z : OnePoint K → FiberFiltration M)
    (D : Data M C.card) (hg : ∀ v, D.g v = nodeMat (b (C.equivFin.symm v) : OnePoint K))
    (hz : ∀ v, D.z v = z (rat p (C.equivFin.symm v))) (s : OnePoint (ZMod p)) :
    hInf p (C.map (rat p)) z (rat p s) = D.hn.fib (b s, 1) := by
  classical
  have back : ∀ v, γ⁻¹ • rat p v = (b v : OnePoint K) := fun v => by rw [← hb, inv_smul_smul]
  rw [← strongFiber_mobius p _ z _ γ⁻¹, back]
  refine hInf_eq_fib p _ _ _ D (fun v => (b (C.equivFin.symm v) : OnePoint K)) (fun v => ?_) (fun v => ?_) fun v => ?_
  · simp only [Finset.mem_image, Finset.mem_map, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨C.equivFin ⟨u, hu⟩, by rw [Equiv.symm_apply_apply, back]⟩
    · rintro ⟨u, rfl⟩
      exact ⟨_, ⟨_, (C.equivFin.symm u).2, rfl⟩, back _⟩
  · simp [Data.lin, hg, nodeMat, pt]
  · rw [hz, inv_inv, hb]

omit [CharP K p] [IsAlgClosed K] in
theorem exists_data (C : Finset (OnePoint (ZMod p))) {b : OnePoint (ZMod p) → K} (hb : Function.Injective b)
    (z : OnePoint K → FiberFiltration M) (hz : ∀ v ∈ C, ∃ R, IsIntegerLabel (z (rat p v)) R) : ∃ D : Data M C.card,
      (∀ v, D.g v = nodeMat (b (C.equivFin.symm v) : OnePoint K)) ∧ ∀ v, D.z v = z (rat p (C.equivFin.symm v)) := by
  choose R hR using fun v : Fin C.card => hz _ (C.equivFin.symm v).2
  refine ⟨⟨fun v => nodeMat (b (C.equivFin.symm v) : OnePoint K), fun v => ?_, fun v w h => ?_, _, R, hR⟩,
    fun _ => rfl, fun _ => rfl⟩
  · rw [det_nodeMat]; exact one_ne_zero
  · simpa [nodeMat, hb.eq_iff, Subtype.val_inj, eq_comm] using h

theorem hInf_level {S : SL2Structure M} {m : ℕ} (hS : S.toIntGrading.Bdd m) (C : Finset (OnePoint (ZMod p)))
    {n : OnePoint (ZMod p) → ℕ} {f g : (ZMod p)[X]} (best : IsBest (fun v => 2 * n v) C f g)
    {z z' : OnePoint K → FiberFiltration M} (int : ∀ v ∈ C, ∃ R, IsIntegerLabel (z (rat p v)) R)
    (hy : ∀ v ∈ C, ∀ a, S.Stable ((z (rat p v)).step a))
    (hz : ∀ v ∈ C, z' (rat p v) = ((2 * n v : ℕ) : ℝ≥0) • S.wh (rat p v) ⊞₂ z (rat p v)) (s : OnePoint (ZMod p)) :
    hInf p (C.map (rat p)) z' (rat p s) = ((lineGap (fun v => 2 * n v) C f g).toNat : ℝ≥0) •
      S.wh (rat p (lineVal f g s)) ⊞₂ hInf p (C.map (rat p)) z (rat p s) := by
  classical
  obtain ⟨γ, b, hb⟩ := exists_mobius_points_finite (algebraMap (ZMod p) K)
  have inj : Function.Injective b := fun v w h => (rat (K := K) p).injective (by
    rw [← show γ • (b v : OnePoint K) = rat p v from hb v, h]; exact hb w)
  obtain ⟨F, G, co, gap, val, max⟩ := exists_moved (algebraMap (ZMod p) K) best γ (fun v => b v) hb
  obtain ⟨D, hg, hD⟩ := exists_data p C inj z int
  obtain ⟨D', hg', hD'⟩ := exists_data p C inj z' fun v hv => by
    obtain ⟨R, hR⟩ := int v hv
    exact ⟨_, hz v hv ▸ (isIntegerLabel_even_smul_wh hS _ _).box hR⟩
  have idx := gapAt_reindex (fun v => 2 * n v) C (fun v => (b v : OnePoint K)) (rat p)
  have := S.fib_eq hS D D' (fun v => b (C.equivFin.symm v)) (fun v => rat p (C.equivFin.symm v))
    (fun v => n (C.equivFin.symm v)) hg (funext fun v => by rw [hg, hg'])
    (fun v => hD v ▸ hy _ (C.equivFin.symm v).2) (fun v => by rw [hD, hD', hz _ (C.equivFin.symm v).2]) co
    (fun F' G' h => by rw [idx, idx]; exact (max F' G' h).trans gap.ge) (b s)
  rw [hInf_eq_moved p C hb z D hg hD, hInf_eq_moved p C hb z' D' hg' hD', this, idx, val]
  exact congrArg (fun t : ℤ => (t.toNat : ℝ≥0) • _ ⊞₂ _) gap

end AbcFoundations.JetTheory.LevelLimit
