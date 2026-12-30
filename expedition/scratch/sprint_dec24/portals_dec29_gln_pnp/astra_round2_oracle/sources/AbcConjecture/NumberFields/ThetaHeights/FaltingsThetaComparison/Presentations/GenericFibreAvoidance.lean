module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.GenericFibreStatements

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

variable {ι : Type} {d : ℕ}

public theorem genericFibreAvoidsOf_holds : GenericFibreAvoidsOf := by
  intro hN hF ι _ P h d 𝒢 hP hpres g p hg
  obtain ⟨N, hN0, hNx⟩ := hN ι P h d 𝒢 hP hpres g hg
  choose E hEm hEx using hpres.2.2.2.2.1
  filter_upwards [hF ι d 𝒢.coord E N hEm hN0 p] with a ha
  intro x hx hgx
  exact ha x ⟨fun i => hEx i x hx.1, hNx x hx.1 hgx⟩ hx.2

private lemma continuous_evalPair_comp {Z : Type} [TopologicalSpace Z]
    (F : Polynomial (MvPolynomial (Fin d) ℂ)) {s : Z → Fin d → ℂ} {y : Z → ℂ}
    (hs : Continuous s) (hy : Continuous y) : Continuous fun z => evalPair F (s z) (y z) := by
  have : (fun z => evalPair F (s z) (y z)) = fun z =>
      ∑ k ∈ Finset.range (F.natDegree + 1), eval (s z) (F.coeff k) * y z ^ k := by
    funext z
    rw [evalPair, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  rw [this]
  exact continuous_finsetSum _ fun k _ =>
    ((MvPolynomial.continuous_eval _).comp hs).mul (hy.pow k)

private lemma isClosed_coverOverHypersurface (coord : Fin d → MvPolynomial ι ℂ)
    (E : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : MvPolynomial (Fin d) ℂ) :
    IsClosed (coverOverHypersurface coord E N) := by
  have hs : Continuous fun x : ι → ℂ => fun j => eval x (coord j) :=
    continuous_pi fun j => MvPolynomial.continuous_eval _
  have : coverOverHypersurface coord E N =
      (⋂ i, {x | evalPair (E i) (fun j => eval x (coord j)) (x i) = 0}) ∩
        {x | eval (fun j => eval x (coord j)) N = 0} := by
    ext x
    simp [coverOverHypersurface]
  rw [this]
  exact (isClosed_iInter fun i =>
    isClosed_eq (continuous_evalPair_comp (E i) hs (continuous_apply i)) continuous_const).inter
    (isClosed_eq ((MvPolynomial.continuous_eval N).comp hs) continuous_const)

public theorem finiteOverHypersurfaceFibreAvoidsOf_holds :
    FiniteOverHypersurfaceFibreAvoidsOf := by
  intro hA hB ι _ d coord E N hE hN p
  exact hA ι d _ p (isClosed_coverOverHypersurface coord E N)
    fun i₀ b => hB ι d coord E N hE hN p i₀ b

end AbcNumberFields.ThetaHeights
