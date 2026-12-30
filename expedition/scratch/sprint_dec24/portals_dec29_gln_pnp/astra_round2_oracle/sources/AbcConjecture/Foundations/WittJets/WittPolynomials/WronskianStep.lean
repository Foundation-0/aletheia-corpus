module
public import AbcConjecture.Foundations.WittJets.WittPolynomials.PolynomialRepresentations
import AbcConjecture.Foundations.WittJets.WittPolynomials.WronskianStep.InvariantDerivations

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

variable (p) in
def DerivativeIdeal₂ (c : ℝ) (Q : O K dep) : Ideal (O K dep) := Ideal.span {x | ∃ I : Mon dep, deg p 1 I ≤ c ∧ x = D p K I Q}

theorem elim_alpha [CharP K p] [Infinite K] {y : Var dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0)
    {Q : O K dep} {γ : ℝ} (hQ : Q ≠ 0) (hγ : Q ∈ dEq p dep K 1 γ) (hp : γ < p) :
    ∃ Q₁ γ₁, Q₁ ≠ 0 ∧ Q₁ ∈ dEq p dep K 1 γ₁ ∧ γ₁ ≤ (γ + 1) * γ ∧ Q₁ ∈ DerivativeIdeal₂ p 1 Q ∧
      Q₁ ∈ supported K {u : Var dep | u ≠ y} := by
  obtain ⟨x, hx, hxp⟩ := WronskianStep.exists_root (p := p) (K := K) hy hy0
  set E := D p K (Finsupp.single x 1) with hE
  set f := WronskianStep.θ K y Q with hf
  have hf0 : f ≠ 0 := fun h => hQ (by rw [← WronskianStep.ε_θ (y := y) Q, ← hf, h, map_zero])
  have hdy : (1 : ι → ℝ) y.1.1 * dv p y = 1 := by rw [WronskianStep.varDegree_eq_one_of_top hy, Pi.one_apply, one_mul]
  have hdx : deg p 1 (Finsupp.single x 1) = dv p x := by
    rw [WronskianStep.deg_single, Pi.one_apply, Nat.cast_one, one_mul, one_mul]
  have hd : (f.natDegree : ℝ) ≤ γ := by
    have h0 : (f.coeff f.natDegree : O K dep) ≠ 0 := fun h =>
      hf0 (Polynomial.leadingCoeff_eq_zero.1 (Subtype.ext h))
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have h1 := mem_dEq.1 (WronskianStep.coeff_θ_mem_dEq hγ f.natDegree) a ha
    have h2 := deg_nonneg (p := p) (ω := 1) (fun _ => zero_le_one) a
    rw [h1, hdy] at h2
    linarith
  have hdp : f.natDegree < p := by exact_mod_cast hd.trans_lt hp
  have : CharP (WronskianStep.Off K y) p := charP_of_injective_algebraMap (algebraMap K (WronskianStep.Off K y)).injective p
  have htri : WronskianStep.Tri (WronskianStep.conj K y E) := WronskianStep.tri_conj hy x
  have hroot (g : Polynomial (WronskianStep.Off K y)) : (WronskianStep.conj K y E)^[p] g = Polynomial.derivative g := by
    rw [← WronskianStep.θ_ε g, WronskianStep.conj_iterate, hxp, WronskianStep.θ_pderiv]
  set M := Matrix.of fun i k : Fin (f.natDegree + 1) => ((WronskianStep.conj K y E)^[i] f).coeff k with hM
  refine ⟨(M.det : WronskianStep.Off K y), ∑ i : Fin (f.natDegree + 1), (γ - i * dv p x - i), ?_, ?_, ?_, ?_, M.det.2⟩
  · exact fun h => htri.det_ne_zero hroot hf0 hdp (Subtype.ext h)
  · have hdet : ((M.det : WronskianStep.Off K y) : O K dep) = ((WronskianStep.Off K y).val.mapMatrix M).det :=
      AlgHom.map_det (WronskianStep.Off K y).val M
    rw [hdet]
    refine WronskianStep.det_mem_dEq (c := fun k => (k : ℝ)) fun i k => ?_
    have := WronskianStep.coeff_θ_mem_dEq (y := y) (WronskianStep.D_pow_mem_dEq hγ (Finsupp.single x 1) i) k
    rwa [hdy, hdx, mul_one, ← WronskianStep.conj_iterate] at this
  · have hγ0 : 0 ≤ γ := (Nat.cast_nonneg _).trans hd
    calc ∑ i : Fin (f.natDegree + 1), (γ - i * dv p x - i) ≤ ∑ _i : Fin (f.natDegree + 1), γ :=
          Finset.sum_le_sum fun i _ => by
            have h1 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
            have h2 := mul_nonneg h1 (varDegree_pos (p := p) x).le
            linarith
      _ = (f.natDegree + 1) * γ := by simp
      _ ≤ (γ + 1) * γ := by gcongr
  · obtain ⟨g, hg⟩ := WronskianStep.C_det_eq fun i : Fin (f.natDegree + 1) => htri.natDegree_iterate_le f i
    rw [← WronskianStep.ε_C, hM, hg, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, WronskianStep.conj_iterate, WronskianStep.ε_θ]
    refine Ideal.mul_mem_left _ _ (WronskianStep.D_pow_mem_ideal _ _ ?_ Q)
    have hi : ((i : ℕ) : ℝ) ≤ p := Nat.cast_le.2 (Nat.lt_succ_iff.1 i.2 |>.trans hdp.le)
    rw [hdx, ← hx, mul_comm]
    exact mul_le_mul_of_nonneg_left hi (varDegree_pos x).le

end AbcFoundations.WittJets.WittPolynomials
