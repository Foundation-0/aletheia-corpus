import AbcConjecture.NumberFields.Effective.IntegerVariables.Statement
import AbcConjecture.Foundations.JetTheory.FiniteVariables.Independence

open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
namespace AbcNumberFields.E.Var
open AbcFoundations AbcFoundations.Heights AbcFoundations.Heights.ShearDivision

theorem dependsOn_tuple {ρ : Type} {Z : ρ → IVar} {I : Finset Name} (h : ∀ α, DependsOn (Z α) (I : Set Name)) :
    DependsOn (fun ω α => Z α ω) (I : Set Name) := by
  intro x y hxy
  exact funext fun α => h α hxy

theorem map_prod_eq_prod_of_disjoint {Γ Δ : Type} [MeasurableSpace Γ] [MeasurableSpace Δ] [DiscreteMeasurableSpace Γ]
    [DiscreteMeasurableSpace Δ] [Countable Γ] [Countable Δ] {f : NameSampleSpace → Γ} {g : NameSampleSpace → Δ} {I I' : Finset Name}
    (hf : DependsOn f (I : Set Name)) (hg : DependsOn g (I' : Set Name)) (hd : Disjoint I I') :
    UniformNameMeasure.map (fun ω => (f ω, g ω)) = (UniformNameMeasure.map f).prod (UniformNameMeasure.map g) :=
  (indepFun_of_indep (AbcFoundations.JetTheory.indep_of_disjoint hf hg hd)).map_prod_eq_prod_map_map
    (loc_measurable ⟨I, hf⟩).aemeasurable (loc_measurable ⟨I', hg⟩).aemeasurable

theorem map_add_prod_le {σ τ : Type} [Fintype σ] [Fintype τ] (Zt : NameSampleSpace → σ → ℤ) (Yt Vt : NameSampleSpace → τ → ℤ) (w N : τ → ℝ)
    (lZ : Loc Zt) (lY : Loc Yt) (lV : Loc Vt) (hN : ∀ β, 0 ≤ N β)
    (hind : UniformNameMeasure.map (fun ω => (Vt ω, (Zt ω, Yt ω))) =
      (Measure.pi fun β => boxLaw (w β)).prod (UniformNameMeasure.map fun ω => (Zt ω, Yt ω))) :
    tv (UniformNameMeasure.map fun ω => (Vt ω + Yt ω, (Zt ω, Yt ω)))
        ((Measure.pi fun β => boxLaw (w β)).prod (UniformNameMeasure.map fun ω => (Zt ω, Yt ω))) ≤
      (∑ β, 2 * N β / Real.exp (w β)) + UniformNameMeasure.real {ω | ∃ β, N β < |(Yt ω β : ℝ)|} := by
  have lA : Loc fun ω => (Zt ω, Yt ω) := lZ.pair lY
  have lVA : Loc fun ω => (Vt ω, (Zt ω, Yt ω)) := lV.pair lA
  have hm : (UniformNameMeasure.map fun ω => (Vt ω + Yt ω, (Zt ω, Yt ω))) =
      ((Measure.pi fun β => boxLaw (w β)).prod (UniformNameMeasure.map fun ω => (Zt ω, Yt ω))).map
        (fun c => (c.1 + c.2.2, c.2)) := by
    rw [← hind, Measure.map_map Measurable.of_discrete (loc_measurable lVA)]
    rfl
  have hbad : (UniformNameMeasure.map fun ω => (Zt ω, Yt ω)).real {v | ∃ β, N β < |(v.2 β : ℝ)|} =
      UniformNameMeasure.real {ω | ∃ β, N β < |(Yt ω β : ℝ)|} := by
    rw [map_measureReal_apply (loc_measurable lA) MeasurableSet.of_discrete]
    rfl
  rw [hm, ← hbad]
  refine totalVariation_shear_le (Measure.pi fun β => boxLaw (w β)) (Measure.pi fun β => boxLaw (w β))
    (UniformNameMeasure.map fun ω => (Zt ω, Yt ω)) (fun v x => x + v.2) {v | ∃ β, N β < |(v.2 β : ℝ)|}
    (Finset.sum_nonneg fun β _ => by have := hN β; positivity) fun v hv => ?_
  have hv' : ∀ β, |(v.2 β : ℝ)| ≤ N β := fun β => not_lt.1 fun h => hv ⟨β, h⟩
  have e : (Measure.pi fun β => boxLaw (w β)).map (fun x => x + v.2) =
      Measure.pi fun β => (boxLaw (w β)).map (· + v.2 β) := by
    rw [← Measure.pi_map_pi (f := fun β (x : ℤ) => x + v.2 β) fun _ => Measurable.of_discrete.aemeasurable]
    rfl
  rw [e]
  refine (totalVariation_pi_le _ _).trans (Finset.sum_le_sum fun β _ => (totalVariation_boxLaw_shift_le (w β) (v.2 β)).trans ?_)
  gcongr
  exact hv' β

theorem map_sumElim_add_le {σ τ : Type} [Fintype σ] [Fintype τ] (Zt : NameSampleSpace → σ → ℤ) (Yt Vt : NameSampleSpace → τ → ℤ) (z : σ → ℝ)
    (w N : τ → ℝ) (π π' : ℝ) (lZ : Loc Zt) (lY : Loc Yt) (lV : Loc Vt) (hN : ∀ β, 0 ≤ N β)
    (hind : UniformNameMeasure.map (fun ω => (Vt ω, (Zt ω, Yt ω))) =
      (Measure.pi fun β => boxLaw (w β)).prod (UniformNameMeasure.map fun ω => (Zt ω, Yt ω)))
    (hc : tv (UniformNameMeasure.map Zt) (Measure.pi fun α => boxLaw (z α)) ≤ π)
    (hbad : UniformNameMeasure.real {ω | ∃ β, N β < |(Yt ω β : ℝ)|} ≤ π') :
    tv (UniformNameMeasure.map fun ω i => Sum.elim (Zt ω) (Vt ω + Yt ω) i) (Measure.pi fun i => boxLaw (Sum.elim z w i)) ≤
      π + π' + ∑ β, 2 * N β / Real.exp (w β) := by
  have lA : Loc fun ω => (Zt ω, Yt ω) := lZ.pair lY
  have lS : Loc fun ω => (Vt ω + Yt ω, (Zt ω, Yt ω)) := (lV.pair lA).comp fun c => (c.1 + c.2.2, c.2)
  set P := Measure.pi fun β => boxLaw (w β) with hP
  set g : (τ → ℤ) × ((σ → ℤ) × (τ → ℤ)) → (σ ⊕ τ → ℤ) := fun c => Sum.elim c.2.1 c.1 with hg
  set h : (σ → ℤ) × (τ → ℤ) → (σ ⊕ τ → ℤ) := fun c => Sum.elim c.1 c.2 with hh
  have h1 := map_add_prod_le Zt Yt Vt w N lZ lY lV hN hind
  have h2 := totalVariation_map_le (UniformNameMeasure.map fun ω => (Vt ω + Yt ω, (Zt ω, Yt ω))) (P.prod (UniformNameMeasure.map fun ω => (Zt ω, Yt ω))) g
  have e1 : (UniformNameMeasure.map fun ω => (Vt ω + Yt ω, (Zt ω, Yt ω))).map g =
      UniformNameMeasure.map fun ω i => Sum.elim (Zt ω) (Vt ω + Yt ω) i := by
    rw [Measure.map_map Measurable.of_discrete (loc_measurable lS)]
    rfl
  have e2 : (P.prod (UniformNameMeasure.map fun ω => (Zt ω, Yt ω))).map g = ((UniformNameMeasure.map Zt).prod P).map h := by
    calc (P.prod (UniformNameMeasure.map fun ω => (Zt ω, Yt ω))).map g
        = ((P.prod (UniformNameMeasure.map fun ω => (Zt ω, Yt ω))).map Prod.swap).map
            (fun c : ((σ → ℤ) × (τ → ℤ)) × (τ → ℤ) => Sum.elim c.1.1 c.2) := by
          rw [Measure.map_map Measurable.of_discrete measurable_swap]
          rfl
      _ = ((UniformNameMeasure.map fun ω => (Zt ω, Yt ω)).prod P).map
            (fun c : ((σ → ℤ) × (τ → ℤ)) × (τ → ℤ) => Sum.elim c.1.1 c.2) := by
          rw [Measure.prod_swap]
      _ = (((UniformNameMeasure.map fun ω => (Zt ω, Yt ω)).prod P).map (Prod.map Prod.fst id)).map h := by
          rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
          rfl
      _ = (((UniformNameMeasure.map fun ω => (Zt ω, Yt ω)).map Prod.fst).prod (P.map id)).map h := by
          rw [Measure.map_prod_map _ _ Measurable.of_discrete measurable_id]
      _ = ((UniformNameMeasure.map Zt).prod P).map h := by
          rw [Measure.map_id, Measure.map_map measurable_fst (loc_measurable lA)]
          rfl
  have e3 : Measure.pi (fun i => boxLaw (Sum.elim z w i)) = ((Measure.pi fun α => boxLaw (z α)).prod P).map h := by
    rw [hh, hP, ProductLaws.prod_map_sumElim]
    congr 1
    funext i
    cases i <;> rfl
  have h3 := totalVariation_map_le ((UniformNameMeasure.map Zt).prod P) ((Measure.pi fun α => boxLaw (z α)).prod P) h
  have h4 := totalVariation_prod_le (UniformNameMeasure.map Zt) (Measure.pi fun α => boxLaw (z α)) P P
  rw [totalVariation_self, add_zero] at h4
  rw [e1, e2] at h2
  rw [e3]
  have h5 := totalVariation_triangle (UniformNameMeasure.map fun ω i => Sum.elim (Zt ω) (Vt ω + Yt ω) i) (((UniformNameMeasure.map Zt).prod P).map h)
    (((Measure.pi fun α => boxLaw (z α)).prod P).map h)
  linarith

theorem freshConf : FreshConfiguration := by
  intro σ τ _ _ Z z π π' V Y w N I I' hV hd hY hZ hc hN hbad
  have dZ := dependsOn_tuple hZ
  have dY := dependsOn_tuple hY
  have dV := dependsOn_tuple hV.1
  have dA : DependsOn (fun ω => ((fun α => Z α ω), fun β => Y β ω)) (I : Set Name) := by
    intro x y hxy
    exact Prod.ext (dZ hxy) (dY hxy)
  have hind := map_prod_eq_prod_of_disjoint dV dA hd.symm
  have hVl : (UniformNameMeasure.map fun ω β => V β ω) = Measure.pi fun β => boxLaw (w β) := hV.2
  rw [hVl] at hind
  refine ⟨?_, ?_⟩
  · rintro (α | β)
    · exact hc.1 α
    · exact (JetTheory.Loc.pair ⟨I', hV.1 β⟩ ⟨I, hY β⟩).comp fun c => c.1 + c.2
  · have e : law (Sum.elim Z fun β ω => V β ω + Y β ω) =
        UniformNameMeasure.map fun ω i => Sum.elim (fun α => Z α ω) ((fun β => V β ω) + fun β => Y β ω) i := by
      unfold law
      congr 1
      funext ω i
      cases i <;> rfl
    rw [e]
    exact map_sumElim_add_le (fun ω α => Z α ω) (fun ω β => Y β ω) (fun ω β => V β ω) z w N π π' ⟨I, dZ⟩ ⟨I, dY⟩
      ⟨I', dV⟩ hN hind hc.2 hbad

end AbcNumberFields.E.Var
