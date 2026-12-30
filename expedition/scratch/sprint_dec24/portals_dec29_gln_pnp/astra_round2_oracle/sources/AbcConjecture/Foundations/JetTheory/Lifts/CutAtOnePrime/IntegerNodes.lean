module

public import AbcConjecture.Foundations.JetTheory.Lifts.Tower
import AbcConjecture.Foundations.HarderNarasimhan.FiberContinuity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone

section HZ
variable {K : Type} [Field K] [Infinite K] {M : FiniteLengthSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
  {k : ℕ} {c : Fin k → ℤ}

open Classical in
private def nodes (K : Type) [Field K] (c : Fin k → ℤ) : Finset (OnePoint K) :=
  Finset.univ.image fun i => ((c i : K) : OnePoint K)
open Classical in
private def labels (c : Fin k → ℤ) (z : Fin k → M.F) (v : OnePoint K) : M.F :=
  if h : ∃ i, ((c i : K) : OnePoint K) = v then z h.choose else 0
private theorem integerNodeFiber_eq_hInf (z : Fin k → M.F) (s : ℤ) :
    hZ p c z s = hInf p (nodes K c) (labels c z) ((s : K) : OnePoint K) := rfl
omit [Infinite K] in
private theorem mem_nodes {v : OnePoint K} : v ∈ nodes K c ↔ ∃ i, ((c i : K) : OnePoint K) = v := by simp [nodes]

variable (hc : Function.Injective fun i => (c i : K))
include hc
omit [Infinite K] in
private theorem labels_node (z : Fin k → M.F) (i : Fin k) : labels c z ((c i : K) : OnePoint K) = z i := by
  have h : ∃ i', ((c i' : K) : OnePoint K) = ((c i : K) : OnePoint K) := ⟨i, rfl⟩
  rw [labels, dite_eq_left h, hc (OnePoint.coe_injective h.choose_spec)]
omit [Infinite K] in
private theorem sum_nodes {A : Type} [AddCommMonoid A] (f : OnePoint K → A) :
    ∑ v ∈ nodes K c, f v = ∑ i, f ((c i : K) : OnePoint K) := by
  classical
  exact Finset.sum_image fun _ _ _ _ e => hc (OnePoint.coe_injective e)
private theorem integerNodeFiber_eq_hInf_of_eq {z : Fin k → M.F} {w : OnePoint K → M.F} (h : ∀ i, w ((c i : K) : OnePoint K) = z i)
    (s : ℤ) : hZ p c z s = hInf p (nodes K c) w ((s : K) : OnePoint K) := by
  refine hInf_congr p _ _ _ _ fun v hv => ?_
  obtain ⟨i, rfl⟩ := mem_nodes.1 hv
  exact (labels_node hc z i).trans (h i).symm

theorem lipschitz_dist_integerNodeFiber_le (z z' : Fin k → M.F) (s : ℤ) : dist (hZ p c z s) (hZ p c z' s) ≤ ∑ v, dist (z v) (z' v) := by
  refine (hInf_lip p (nodes K c) (labels c z) (labels c z') _).trans_eq ?_
  simp only [sum_nodes hc, labels_node hc]
theorem norm_integerNodeFiber_le (z : Fin k → M.F) (s : ℤ) : nrm (hZ p c z s) ≤ ∑ v, nrm (z v) := by
  refine (nrm_hInf_le p (nodes K c) (labels c z) _).trans_eq ?_
  simp only [sum_nodes hc, labels_node hc]
theorem integerNodeFiber_hom {N : FiniteLengthSystem.{0} K} (φ : M.toPP.Hom N.toPP)
    (hφ : ∀ S : M.Sub Unit, FiniteLengthSystem.lg (M := N) (φ.app Unit S) = FiniteLengthSystem.lg S) (z : Fin k → M.F) (s : ℤ) :
    hZ p c (fun v => FiniteLengthSystem.mapFiltration₂ φ hφ (z v)) s = FiniteLengthSystem.mapFiltration₂ φ hφ (hZ p c z s) := by
  rw [integerNodeFiber_eq_hInf_of_eq p hc (w := fun v => FiniteLengthSystem.mapFiltration₂ φ hφ (labels c z v)) fun i => by rw [labels_node hc]]
  exact hInf_hom p _ _ _ φ hφ
theorem integerNodeFiber_eq_fib (hM : M.mass = 1) (D : HarderNarasimhan.Data M k) (hg : ∀ v, D.g v = HarderNarasimhan.nodeMat ((c v : K) : OnePoint K)) (s : ℤ) :
    hZ p c D.z s = (D.h hM).fib ((s : K), 1) :=
  hInf_eq_fib p (nodes K c) (labels c D.z) _ D (fun i => ((c i : K) : OnePoint K)) (fun _ => mem_nodes)
    (fun v => by simp [HarderNarasimhan.Data.lin, hg, HarderNarasimhan.nodeMat, HarderNarasimhan.pt]) fun v => (labels_node hc _ v).symm
theorem integerNodeFiber_box_smul_level {a a' : M.F} (h : Fil.Opp a a') {y : Fin k → M.F} (hy : ∀ v, Fil.Keeps a a' (y v)) (α : ℝ≥0)
    (s : ℤ) : hZ p c (fun v => y v ⊞₂ α • a) s = hZ p c y s ⊞₂ ((k : ℝ≥0) * α) • a := by
  rw [integerNodeFiber_eq_hInf_of_eq p hc (w := fun v => labels c y v ⊞₂ α • a) fun i => by rw [labels_node hc],
    hInf_keep p _ _ _ h (fun v hv => ?_) fun _ => α, sum_nodes hc, integerNodeFiber_eq_hInf]
  · simp
  · obtain ⟨i, rfl⟩ := mem_nodes.1 hv
    rw [labels_node hc]
    exact hy i
end HZ

variable {p : ℕ} [Fact p.Prime] {W : ResData p} {Γ Δ : Type}
theorem smul_integerNodeFiber {k : ℕ} {c : Fin k → ℤ} (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p)))
    (g : Ren) (z : Fin k → W.M.F) (s : ℤ) : g • hZ p c z s = hZ p c (fun v => g • z v) s :=
  (integerNodeFiber_hom p hc (W.act.hom g) (W.act_length g Unit) z s).symm
theorem fix_integerNodeFiber {k : ℕ} {c : Fin k → ℤ} (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p)))
    {Z : NameSampleSpace → Γ} {z : Fin k → W.M.F} (hz : ∀ v, Fix Z (z v)) (s : ℤ) : Fix Z (hZ p c z s) := fun g hg => by
  rw [smul_integerNodeFiber hc]
  exact congrArg (hZ p c · s) (funext fun v => hz v g hg)
theorem threeNodes_injective_algebraicClosure (hp : 7 ≤ p) : Function.Injective fun i => ((n3 i : ℤ) : AlgebraicClosure (ZMod p)) := by
  intro i i' h
  have lt : ∀ i, n3 i ∈ Set.Iio p := fun i => by
    have : n3 i ≤ 3 := by revert i; decide
    exact Set.mem_Iio.2 (by omega)
  have inj : Function.Injective n3 := by decide
  simp only [Int.cast_natCast] at h
  exact inj (CharP.natCast_injOn_Iio (AlgebraicClosure (ZMod p)) p (lt i) (lt i') h)
variable [W.IsDense]
theorem integerNodeFiber_smul_FZ_box [Fintype Γ] {k : ℕ} {c : Fin k → ℤ}
    (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p))) {E : NameSampleSpace → Γ} {Z : NameSampleSpace → Δ} (hE : Unif E)
    (hi : Indep E Z) {y : Fin k → W.M.F} (hy : ∀ v, Fix Z (y v)) (α : ℝ≥0) (s : ℤ) :
    hZ p c (fun v => α • FZ W E ⊞₂ y v) s = ((k : ℝ≥0) * α) • FZ W E ⊞₂ hZ p c y s := by
  obtain ⟨B, hB, hZ'⟩ := hE.exists_blk hi
  simp only [← hB.top, box_comm (_ • B.top W)]
  exact integerNodeFiber_box_smul_level p hc B.opp (fun v => Blk.keeps_off ((hy v).off hZ')) α s

end AbcFoundations.JetTheory
