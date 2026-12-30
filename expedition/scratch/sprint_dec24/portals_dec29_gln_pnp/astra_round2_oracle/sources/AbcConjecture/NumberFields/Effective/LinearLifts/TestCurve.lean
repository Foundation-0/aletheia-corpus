import AbcConjecture.NumberFields.Effective.LinearLifts.Statement
import AbcConjecture.Foundations.Heights.Transfer.HarderNarasimhanInequalities
import AbcConjecture.Foundations.JetTheory.Lifts.CutAtOnePrime.IntegerNodes
import AbcConjecture.Foundations.JetTheory.Lifts.Doubling.OnePrime

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.LiftsS
open AbcFoundations AbcFoundations.JetTheory HCone
open AbcFoundations.JetTheory.Double (node)

section Nodes
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {k : ℕ} {c : Fin k → ℤ}

open Classical in
private def intNodes (K : Type) [Field K] (c : Fin k → ℤ) : Finset (OnePoint K) :=
  Finset.univ.image fun i => ((c i : K) : OnePoint K)

open Classical in
private def intLabels (c : Fin k → ℤ) (z : Fin k → M.F) (v : OnePoint K) : M.F :=
  if h : ∃ i, ((c i : K) : OnePoint K) = v then z h.choose else 0

private theorem integerCurve_eq_projectiveCurve [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (z : Fin k → M.F)
    (s : ℤ) : hZ p c z s = hInf p (intNodes K c) (intLabels c z) ((s : K) : OnePoint K) := rfl

private theorem mean_intLabels {z : Fin k → M.F} (hz : ∀ i, (z i).mean = 0) (v : OnePoint K) :
    (intLabels c z v).mean = 0 := by
  unfold intLabels
  split_ifs
  · exact hz _
  · exact Fil.mean_zero

variable (hc : Function.Injective fun i => (c i : K))
include hc

private theorem intLabels_node (z : Fin k → M.F) (i : Fin k) : intLabels c z ((c i : K) : OnePoint K) = z i := by
  have h : ∃ i', ((c i' : K) : OnePoint K) = ((c i : K) : OnePoint K) := ⟨i, rfl⟩
  rw [intLabels, dite_eq_left h, hc (OnePoint.coe_injective h.choose_spec)]

private theorem sum_intNodes {A : Type} [AddCommMonoid A] (f : OnePoint K → A) :
    ∑ v ∈ intNodes K c, f v = ∑ i, f ((c i : K) : OnePoint K) := by
  classical
  exact Finset.sum_image fun _ _ _ _ e => hc (OnePoint.coe_injective e)

private theorem card_intNodes : (intNodes K c).card = k := by
  classical
  rw [intNodes, Finset.card_image_of_injective _ fun _ _ e => hc (OnePoint.coe_injective e), Finset.card_univ,
    Fintype.card_fin]
end Nodes

private theorem intCast_ne {K : Type} [Ring K] {p : ℕ} [CharP K p] {a b : ℤ} (h0 : a < b) (hp : b - a < p) :
    (a : K) ≠ b := by
  intro e
  have h : ((b - a : ℤ) : K) = 0 := by rw [Int.cast_sub, e, sub_self]
  rw [CharP.intCast_eq_zero_iff K p] at h
  obtain ⟨m, hm⟩ := h
  rcases lt_trichotomy m 0 with hm0 | rfl | hm0
  · nlinarith
  · omega
  · nlinarith

private theorem nodes_apart (K : Type) [Field K] {p k h : ℕ} [CharP K p] (hp : h + 1 + k < p) :
    (Function.Injective fun i : Fin k => ((((i : ℕ) : ℤ) + 1 : ℤ) : K)) ∧
      (Function.Injective fun v : Fin (h + 2) => ((node (h + 2) v : ℤ) : K)) ∧
      ∀ (i : Fin k) (v : Fin (h + 2)), ((((i : ℕ) : ℤ) + 1 : ℤ) : K) ≠ ((node (h + 2) v : ℤ) : K) := by
  refine ⟨fun i j e => ?_, Double.node_injective K p (by omega), fun i v e => ?_⟩
  · rcases lt_trichotomy (i : ℕ) j with hij | hij | hij
    · exact absurd e (intCast_ne (by omega) (by omega))
    · exact Fin.ext hij
    · exact absurd e.symm (intCast_ne (by omega) (by omega))
  · refine intCast_ne (p := p) ?_ ?_ e.symm
    · simp only [node]; omega
    · simp only [node]; omega

theorem testCurve : TestCurve := by
  intro p _ _ V n t η l ν q room hν fam
  unfold LineFamily at fam
  have t0 : 0 < t := by linarith [room.big]
  have t1 : 1 ≤ t := by linarith [room.big]
  have hl : l ≤ ⌈l⌉₊ := Nat.le_ceil l
  have hkl : (⌈l⌉₊ : ℝ) < l + 1 := Nat.ceil_lt_add_one (by linarith [room.par.l2])
  have t7 : t ^ 7 + 3 ≤ l := by
    have a : t ≤ t ^ 7 := le_self_pow₀ t1 (by norm_num)
    have b : t ≤ t ^ 13 := le_self_pow₀ t1 (by norm_num)
    have : t ^ 7 * t ≤ t ^ 7 * t ^ 13 := mul_le_mul_of_nonneg_left b (by positivity)
    nlinarith [room.pow, pow_add t 7 13, room.big]
  have hh : (halves t : ℝ) < t ^ 7 + 1 := Nat.ceil_lt_add_one (by positivity)
  generalize hk : ⌈l⌉₊ = k at fam hl hkl
  generalize hH : halves t = h at hh ⊢
  have hp : h + 1 + k < p := by
    have : (h : ℝ) + 1 + k < p := by linarith [room.par.lp]
    exact_mod_cast this
  have k3 : 3 ≤ k := by
    have : (3 : ℝ) ≤ k := by linarith [pow_pos t0 7]
    exact_mod_cast this
  obtain ⟨hc', hc, hd⟩ := nodes_apart (AlgebraicClosure (ZMod p)) hp
  have k0 : (0 : ℝ) < k := by positivity
  set c' : Fin k → ℤ := fun i => ((i : ℕ) : ℤ) + 1
  set z : Fin k → V.M.F := fun i => q (c' i)
  set g : ℤ → V.M.F := hZ p c' z
  have hz : ∑ i, nrm (z i) = k * ν := by simp [z, fun σ => (fam σ).1]
  have gconst : ∀ σ, nrm (g σ) = nrm (g 0) := fun σ => by
    simp only [g, integerCurve_eq_projectiveCurve]
    exact hInf_nrm p _ _ _ _
  refine ⟨fun σ => (k : ℝ≥0)⁻¹ • g σ, (k : ℝ)⁻¹ * nrm (g 0), fun σ => ?_⟩
  obtain ⟨hq, -, hg⟩ := fam σ
  obtain ⟨low, near⟩ := hg (g σ) rfl
  have hnrm : nrm ((k : ℝ≥0)⁻¹ • g σ) = (k : ℝ)⁻¹ * nrm (g σ) := by rw [nrm_smul]; simp
  have hdist : dist ((k : ℝ≥0)⁻¹ • g σ) (q σ) ≤ 3 / t := by
    have e : q σ = (k : ℝ≥0)⁻¹ • ((k : ℝ≥0) • q σ) := by
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    rw [e, HCone.dist_smul]
    calc ((k : ℝ≥0)⁻¹ : ℝ) * dist (g σ) ((k : ℝ≥0) • q σ) ≤ (k : ℝ)⁻¹ * (3 * l / t) := by
          push_cast; gcongr
      _ = 3 / t * (l / k) := by ring
      _ ≤ 3 / t := mul_le_of_le_one_right (by positivity) ((div_le_one k0).2 hl)
  refine ⟨by rw [hnrm, gconst], hdist, fun a ha => ?_⟩
  set G := nrm (g σ) with hG
  have G0 : 0 ≤ G := nrm_nonneg _
  rw [← gconst σ, ← hG]
  have key : k * ν - G ≤ lineDegree η l / (ν - 1) := by
    have X0 : 0 ≤ k * ν - G := by linarith [(norm_integerNodeFiber_le p hc' z σ).trans_eq hz]
    have near' : ν - (k : ℝ)⁻¹ * G ≤ 3 / t := by
      have := Double.abs_nrm_sub_le (q σ) ((k : ℝ≥0)⁻¹ • g σ)
      rw [hq, hnrm, dist_comm] at this
      exact (le_abs_self _).trans (this.trans hdist)
    have t3 : 3 / t ≤ 2 := by rw [div_le_iff₀ t0]; linarith [room.big]
    have hGk : k * (ν - 2) ≤ G := by
      have : k * (ν - (k : ℝ)⁻¹ * G) ≤ k * 2 := mul_le_mul_of_nonneg_left (by linarith) k0.le
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ k0.ne', one_mul] at this
      linarith
    rw [le_div_iff₀ (by linarith)]
    have : 2 * k * ((k * ν - G) * (ν - 1)) ≤ 2 * k * lineDegree η l := by
      nlinarith [mul_le_mul_of_nonneg_left (show 2 * k * (ν - 1) ≤ k * ν + G by linarith) X0]
    exact le_of_mul_le_mul_left this (by positivity)
  have disj : Disjoint (intNodes (AlgebraicClosure (ZMod p)) (node (h + 2))) (intNodes _ c') := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [intNodes, Finset.mem_image, Finset.mem_univ, true_and] at hx hx'
    obtain ⟨v, rfl⟩ := hx
    obtain ⟨i, e⟩ := hx'
    exact hd i v (OnePoint.coe_injective e)
  have test := Heights.curve_test p V.mass _ _ disj (by rw [card_intNodes hc']; exact k3) (intLabels (node (h + 2)) a)
    (fun _ => 0) (intLabels c' z)
    (fun v => ⟨mean_intLabels ha v, Fil.mean_zero, mean_intLabels (fun i => (fam _).2.1) v⟩) (k : ℝ≥0)
    (by rw [card_intNodes hc']; simp) ((σ : AlgebraicClosure (ZMod p)) : OnePoint _)
  have hz' : ∑ v ∈ intNodes _ c', nrm (intLabels c' z v) = k * ν := by
    rw [sum_intNodes hc', ← hz]
    exact Finset.sum_congr rfl fun i _ => congrArg nrm (intLabels_node hc' z i)
  simp only [box_zero, coneInner_zero_right, Finset.sum_const_zero, add_zero, sum_intNodes hc, intLabels_node hc, hz',
    ← integerCurve_eq_projectiveCurve] at test
  change ∑ v, (G ^ 2 / ((k : ℝ≥0) : ℝ) - dist (a v) ((k : ℝ≥0)⁻¹ • g (node (h + 2) v)) * G) - G * (k * ν - G) ≤
    ip (hZ p (node (h + 2)) a σ) (g σ) at test
  change _ ≤ ip (hZ p (node (h + 2)) a σ) ((k : ℝ≥0)⁻¹ • g σ)
  rw [coneInner_smul_right]
  have e : ∑ v, (G ^ 2 / ((k : ℝ≥0) : ℝ) - dist (a v) ((k : ℝ≥0)⁻¹ • g (node (h + 2) v)) * G) =
      G * ∑ v, ((k : ℝ)⁻¹ * G - dist (a v) ((k : ℝ≥0)⁻¹ • g (node (h + 2) v))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by push_cast; ring
  rw [e] at test
  have main : G * (∑ v, ((k : ℝ)⁻¹ * G - dist (a v) ((k : ℝ≥0)⁻¹ • g (node (h + 2) v))) - lineDegree η l / (ν - 1))
      ≤ ip (hZ p (node (h + 2)) a σ) (g σ) := by
    nlinarith [mul_le_mul_of_nonneg_left key G0]
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left main (by positivity)

end AbcNumberFields.E.LiftsS
