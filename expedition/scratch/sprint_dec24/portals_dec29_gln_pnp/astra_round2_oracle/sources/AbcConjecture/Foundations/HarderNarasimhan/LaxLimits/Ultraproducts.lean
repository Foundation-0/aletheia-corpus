module

public import AbcConjecture.Foundations.HarderNarasimhan.LaxLimits.Limits
public import AbcConjecture.Foundations.HarderNarasimhan.LaxLimits.Subquotients

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.LaxLimits
open HCone HarderNarasimhan
variable {K : Type} [Field K] [Infinite K]
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (N : Finset (OnePoint K)) (s : OnePoint K)

theorem hInf_inv_smul [DecidableEq (OnePoint K)] {M : FiniteLengthSystem.{0} K} (w : OnePoint K → FiberFiltration M) (e : ℕ) :
    hInf p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • w v) s =
      ((p : ℝ≥0) ^ e)⁻¹ • hInf p (N.image (root p e)) (fun v => w ((Lev.frob K p).up e v)) (root p e s) := by
  have hQ : (p : ℝ≥0) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have := hInf_frob p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • w v) s e
  simp only [smul_smul, mul_inv_cancel₀ hQ, one_smul] at this
  rw [this, smul_smul, inv_mul_cancel₀ hQ, one_smul]

omit [Infinite K] in
theorem dist_approx_le {M : FiniteLengthSystem.{0} K} (x : M.F) {A Q : ℝ≥0} (hQ : Q ≠ 0) {R : ℕ} (hR : Q * A ≤ R) :
    dist x (Q⁻¹ • intPart R (Q • x.clip A)) ≤ dist x (x.clip A) + (Q⁻¹ : ℝ≥0) * √M.mass := by
  refine (dist_triangle _ (x.clip A) _).trans (add_le_add le_rfl ?_)
  have within : (Q • x.clip A).Within (R : ℝ≥0) := ((Fil.within_clip_self x A).smul Q).mono (by exact_mod_cast hR)
  have e : x.clip A = Q⁻¹ • Q • x.clip A := by rw [smul_smul, inv_mul_cancel₀ hQ, one_smul]
  rw [intPart, within.clip_eq_self]
  nth_rw 1 [e]
  rw [HCone.dist_smul]
  exact mul_le_mul_of_nonneg_left ((Fil.dist_round one_pos _).trans_eq (one_mul _)) (NNReal.coe_nonneg _)

omit [Infinite K] in
theorem within_of_intLab {M : FiniteLengthSystem.{0} K} {x : M.F} {R : ℕ} (h : IsIntegerLabel x R) : x.Within (R : ℝ≥0) := by
  refine ⟨fun a ha => top_unique (h.2.1.ge.trans (x.anti ha)), fun a ha => bot_unique ?_⟩
  rw [h.1 a]
  refine (x.anti ?_).trans h.2.2.le
  exact_mod_cast Int.lt_ceil.2 (show ((R : ℤ) : ℝ) < a from by exact_mod_cast ha)

variable {I : Type} {𝒰 : Ultrafilter I} {M : I → FiniteLengthSystem.{0} K} {M' : FiniteLengthSystem.{0} K} {U : FiniteLengthSystem.IsUltra 𝒰 M M'}
  {w : OnePoint K → ∀ i, (M i).F} {y : OnePoint K → FiberFiltration M'} {R : ℕ}

theorem isLim_int (hw : ∀ v ∈ N, ∀ i, IsIntegerLabel (w v i) R) (hy : ∀ v ∈ N, IsLim U (w v) (y v)) :
    IsLim U (fun i => hInf p N (fun v => w v i) s) (hInf p N y s) := by
  have int : ∀ v ∈ N, IsIntegerLabel (y v) R := fun v hv => (hy v hv).intLab (hw v hv)
  rw [hInf_int p N y s int, funext fun i => hInf_int p N (fun v => w v i) s fun v hv => hw v hv i]
  refine isLim_of_cls (cls_fib (D := fun i => ofNodes N (fun v => w v i) R) (fun _ => rfl) (fun _ => rfl)
    (fun v a => ?_) (pt_ne_zero s))
  have hv := (N.equivFin.symm v).2
  simp only [ofNodes, fun i => (hw _ hv i).intPart, (int _ hv).intPart]
  exact (hy _ hv).cls_step (hw _ hv) a

theorem isLim_inv_smul (hw : ∀ v ∈ N, ∀ i, IsIntegerLabel (w v i) R) (hy : ∀ v ∈ N, IsLim U (w v) (y v)) (e : ℕ) :
    IsLim U (fun i => hInf p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • w v i) s)
      (hInf p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • y v) s) := by
  classical
  have hQ : (p : ℝ≥0) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have mem : ∀ v ∈ N.image (root p e), (Lev.frob K p).up e v ∈ N := fun v hv => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
    rwa [Lev.up_root]
  simp only [hInf_inv_smul]
  exact (isLim_int p _ _ (fun v hv => hw _ (mem v hv)) fun v hv => hy _ (mem v hv)).smul (inv_ne_zero hQ)

omit [Infinite K] [CharP K p] [PerfectRing K p] in
theorem exists_approx {C : ℝ} (hC : ∀ i, (M i).mass ≤ C) {x : OnePoint K → ∀ i, (M i).F} (hx : ∀ v ∈ N, UniformlySquareIntegrableFamily 𝒰 (x v))
    {ε : ℝ} (hε : 0 < ε) : ∃ (e R : ℕ) (w : OnePoint K → ∀ i, (M i).F), (∀ v i, IsIntegerLabel (w v i) R) ∧
      ∀ᶠ i in (𝒰 : Filter I), ∀ v ∈ N, dist (x v i) (((p : ℝ≥0) ^ e)⁻¹ • w v i) ≤ ε := by
  obtain ⟨A, hA⟩ := exists_clip_of_uniformIntegrable N hx (half_pos hε)
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (√C / (ε / 2)) hp
  have hQ : (p : ℝ≥0) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  refine ⟨e, ⌈(p : ℝ≥0) ^ e * A⌉₊, fun v i => intPart _ ((p : ℝ≥0) ^ e • (x v i).clip A),
    fun v i => intLab_intPart _ _, hA.mono fun i hi v hv => (dist_approx_le _ hQ (Nat.le_ceil _)).trans ?_⟩
  have small : ((((p : ℝ≥0) ^ e)⁻¹ : ℝ≥0) : ℝ) * √(M i).mass ≤ ε / 2 := by
    push_cast
    rw [inv_mul_le_iff₀ (by positivity)]
    exact (Real.sqrt_le_sqrt (hC i)).trans ((div_lt_iff₀ (half_pos hε)).1 he).le
  linarith [hi v hv]

end AbcFoundations.JetTheory.LaxLimits
