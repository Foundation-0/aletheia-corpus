import PCurvature.ReductionToIrreducible.StableProjector
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace PCurvatureTheory.Reduce
open Polynomial Matrix NumberField
open scoped PowerSeries

variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem exists_numberField [CharZero K] {S : Sys K ι} (h : S.Arithmetic) {μ : Type} [Finite μ] (g : μ → K[X]) (hg : ∀ m k, IsAlgebraic ℤ ((g m).coeff k)) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (f : F →+* K) (T : Sys F ι) (e : μ → F[X]), T.map f = S ∧ ∀ m, (e m).map f = g m := by
  let G : μ ⊕ Option (ι × ι) → K[X] := Sum.elim g fun o => o.elim S.q fun ij => S.A ij.1 ij.2
  have hG : ∀ m k, IsAlgebraic ℤ ((G m).coeff k) := by
    rintro (m | _ | ij) k
    exacts [hg m k, (h k).1, (h k).2 _ _]
  let F := IntermediateField.adjoin ℚ (Set.range fun x : Σ m, (G m).support => (G x.1).coeff x.2)
  have : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨x, rfl⟩
    exact ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).1 (hG _ _)).isIntegral)
  have lift (m) : ∃ e : F[X], e.map (algebraMap F K) = G m := (mem_lifts _).1 <| (lifts_iff_coeff_lifts _).2 fun k => by
    by_cases hk : k ∈ (G m).support
    · exact ⟨⟨_, IntermediateField.subset_adjoin _ _ ⟨⟨m, k, hk⟩, rfl⟩⟩, rfl⟩
    · exact ⟨0, (notMem_support_iff.1 hk).symm⟩
  choose e he using lift
  have hq : (e (.inr none)).map (algebraMap F K) = S.q := he _
  refine ⟨F, inferInstance, {}, algebraMap F K, ⟨e (.inr none), .of fun i j => e (.inr (i, j)), by simpa [← hq] using S.unit⟩, fun m => e (.inl m), ?_, fun m => he _⟩
  exact (Sys.mk.injEq _ _ _ S.q S.A S.unit).mpr ⟨hq, Matrix.ext fun i j => he _⟩

theorem pair_map [CharZero K] {L : Type} [Field L] [CharZero L] (f : K →+* L) (S : Sys K ι) (c : ι → K) (h : ι → K[X]) :
    pair (S.map f) (fun i => f (c i)) (fun i => (h i).map f) = PowerSeries.map f (pair S c h) := by
  simp [pair_apply, sol, mulVec, dotProduct, Sys.fund_map]

theorem algebraic_of_irred
    (h : ∀ (K ι : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K] [Fintype ι] [DecidableEq ι] (S : Sys K ι), S.Flat → S.Irred → S.Algebraic)
    [CharZero K] {S : Sys K ι} (hS : S.Flat) : S.Algebraic := by
  induction hn : Fintype.card ι using Nat.strong_induction_on generalizing K ι with | _ n ih
  obtain ⟨F, _, _, f, T, -, rfl, -⟩ := exists_numberField hS.1 Empty.elim nofun
  obtain ⟨L, _, _, _, _, ⟨g⟩⟩ : ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (_ : Algebra.IsAlgebraic ℚ L), Nonempty (F →+* L) :=
    ⟨AlgebraicClosure F, inferInstance, inferInstance, inferInstance, by convert Algebra.IsAlgebraic.trans ℚ F (AlgebraicClosure F), ⟨algebraMap _ _⟩⟩
  rw [Sys.algebraic_map, ← Sys.algebraic_map g]
  rw [Sys.flat_map, ← Sys.flat_map g] at hS
  generalize T.map g = S at hS
  refine by_contra fun hn' => hn' (h L ι S hS (irred_of_pair S fun c hc v hv => by_contra fun h0 => hn' ?_))
  obtain ⟨E, _, _, φ, U, e, rfl, he⟩ := exists_numberField hS.1 (Sum.elim v fun i => C (c i))
    fun _ _ => (IsFractionRing.isAlgebraic_iff ℤ ℚ L).2 (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨c, rfl⟩ : ∃ d : ι → E, (fun i => φ (d i)) = c := ⟨fun i => (e (.inr i)).coeff 0, funext fun i => by rw [← coeff_map, he]; simp⟩
  obtain ⟨v, rfl⟩ : ∃ w : ι → E[X], (fun i => (w i).map φ) = v := ⟨fun i => e (.inl i), funext fun i => he _⟩
  rw [pair_map, map_eq_zero_iff _ (PowerSeries.map_injective φ φ.injective)] at hv
  exact (Sys.algebraic_map φ).2 (algebraic_of_pair (fun m hm V hV => ih m (hn ▸ hm) hV (by simp)) ((Sys.flat_map φ).1 hS)
    (fun h => hc (by ext; simp [h])) (fun h => h0 (by ext; simp [h])) hv)

theorem exists_flat [NumberField K] {q : (𝓞 K)[X]} {A : Matrix ι ι (𝓞 K)[X]} (hq : q ≠ 0) (h : ∃ p₀, ∀ p ≥ p₀, p.Prime → ZeroCurvature q A p) :
    ∃ (a : K) (S : Sys K ι), S.Flat ∧ ∀ i k, (taylor a (q.map (algebraMap _ K)) : K[X]) * PowerSeries.derivative (S.fund i k) =
      ∑ j, (taylor a ((A i j).map (algebraMap _ K)) : K[X]) * S.fund j k := by
  obtain ⟨a, ha⟩ : ∃ a, q.eval a ≠ 0 := not_forall.1 fun h => hq (Polynomial.funext (by simpa using h))
  obtain ⟨p₀, h⟩ := h
  let S : Sys K ι := ⟨(taylor a q).map (algebraMap _ K), (A.map (taylor a)).map (Polynomial.map (algebraMap _ K)), by
    rw [coeff_map]; simpa using ha⟩
  refine ⟨algebraMap _ K a, S, ⟨S.arithmetic, p₀.factorial, p₀.factorial_pos, fun p hp i j k => ?_⟩, fun i k => ?_⟩
  · obtain ⟨c, hc⟩ : (p : 𝓞 K) ∣ p₀.factorial ^ p * (taylor a (higher q A p i j)).coeff k := by
      obtain h' | h' := le_total p p₀
      · exact (dvd_pow (Nat.cast_dvd_cast (Nat.dvd_factorial hp.pos h')) hp.ne_zero).mul_right _
      · obtain ⟨g, hg⟩ := (C_dvd_iff_dvd_coeff _ _).2 (h p h' hp i j)
        exact Dvd.dvd.mul_left (by rw [hg, taylor_mul, taylor_C, coeff_C_mul]; simp) _
    refine ⟨c, c.2, ?_⟩
    simp only [S, higher_map, higher_taylor, map_apply, coeff_map]
    simpa using congrArg (algebraMap _ K) hc
  · simpa only [S, Matrix.smul_apply, smul_eq_mul, mul_apply, map_apply, map_taylor] using congrFun₂ S.solves_fund i k

end PCurvatureTheory.Reduce
