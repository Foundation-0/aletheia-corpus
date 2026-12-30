import PCurvature.TraceFormula.PoleReduction.FormalIntegration

namespace PCurvatureTheory.Trace.Poles
open Polynomial Finset
open scoped PowerSeries LaurentSeries
variable {K ι : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K] [Fintype ι] [DecidableEq ι] {S : Sys K ι}

theorem parametrix (hq : Unital S.q) (apart : Apart S.q) (tame : S.Tame) (solvable : Solvable S) :
    ∃ (h : Module.End K (ι → K⟦X⟧)) (c : ℕ), Banded S.q h ∧ ∀ n f, (∀ i, f i ∈ poles S.q n) →
      ∀ i, f i - nabla S (h f) i ∈ poles S.q c ∧ f i - h (nabla S f) i ∈ poles S.q c := by
  classical
  have h0 : S.q ≠ 0 := fun e => by simpa [e] using S.unit
  let J := {p // Place S.q p}
  have : Fintype J := Fintype.subtype (insertNone S.q.roots.toFinset) fun p => by simp [Place, h0]
  choose G c hG using fun p : J => exists_green hq apart tame solvable p.2
  obtain ⟨N, hN⟩ := Finite.exists_le c
  obtain ⟨h, eq⟩ : ∃ h : Module.End K (ι → K⟦X⟧), ∀ f i, h f i = ∑ p : J, aeval (simple p.1) (polar (c p) (G p f i)) :=
    ⟨.pi fun i => ∑ p : J, (aeval (simple p.1)).toLinearMap ∘ₗ polar (c p) ∘ₗ .proj i ∘ₗ G p, by simp⟩
  have hr (f i) : h f i ∈ rat S.q := by
    simp only [eq, aeval_eq_sum_range]
    exact sum_mem fun p _ => sum_mem fun k _ => Subalgebra.smul_mem _ (pow_mem (p.2.rat (unital_ne hq)) _) _
  have near (p : J) (f i) : at' p.1 (h f i) - G p f i ∈ ge K (-c p) := by
    rw [eq, map_sum, ← add_sum_erase _ _ (mem_univ p), add_sub_right_comm]
    refine add_mem (fun k hk => ?_) (sum_mem fun r hr => ?_)
    · rw [at_aeval _ _ h0 (p.2.rat (unital_ne hq)), p.2.at_self (unital_ne hq), HahnSeries.coeff_sub, sub_eq_zero]
      refine (coeff_ev_none _ k).trans ?_
      rw [coeff_polar]
      split_ifs <;> first | omega | (congr 1; omega)
    obtain ⟨g, -, e⟩ := r.2.at_other hq apart p.2 (Subtype.coe_ne_coe.2 (ne_of_mem_erase hr))
    rw [at_aeval _ _ h0 (r.2.rat (unital_ne hq)), e, eval₂_eq_sum_range]
    exact sum_mem fun k _ => ge_mul (ge_single 0 _) (ge_pow (ge_coe g) k) (by simp)
  have mem (n : ℕ) {f} (hf : f ∈ rat S.q) (h : ∀ p : J, at' p.1 f ∈ ge K (-(n * weight S.q p.1) - c p - c p)) :
      f ∈ poles S.q (n + (2 * N + 1)) := poles_of_ge (n := n + 2 * N) h0 tame.1 hf fun p hp =>
    ge_mono (h ⟨p, hp⟩) (by have := hN ⟨p, hp⟩; zify at this; push_cast; nlinarith [hp.one_le h0])
  refine ⟨h, 0 + (2 * N + 1), ⟨⟨_, fun n f hf i => mem n (hr f i) fun p => ?_⟩, fun ε hε => ?_⟩, fun n f hf i => ?_⟩
  · rw [← sub_add_cancel (at' _ _) (G p f i)]
    exact add_mem (ge_mono (near p f i) (by nlinarith [p.2.one_le h0]))
      (ge_mono ((hG p).order _ f (fun i => ge_of_poles h0 (hf i) _) i) (by omega))
  · choose C hC using fun p => (hG p).bound ε hε
    obtain ⟨D, hD⟩ := Finite.exists_le C
    refine ⟨|D|, fun n f hf b b0 hb i => ?_⟩
    simp only [eq, aeval_eq_sum_range]
    refine GaussNormLe₃.sum (by positivity) fun p _ => GaussNormLe₃.sum (by positivity) fun k _ => (((p.2.le hq apart).pow k).smul _).mono ?_
    rw [mul_one, coeff_polar]
    split_ifs
    · exact (hC p n f b hf hb i _ (by omega)).trans (by gcongr; exact (hD p).trans (le_abs_self D))
    · rw [norm_zero]; positivity
  replace hf := fun i => rat_of_poles (hf i)
  refine ⟨mem 0 (sub_mem (hf i) (rat_nabla (hr f) i)) fun p => ?_, mem 0 (sub_mem (hf i) (hr _ i)) fun p => ?_⟩
  · refine ge_mono ((hG p).back (f - nabla S (h f)) (fun j => ?_) i) (by simp)
    simpa using sub_mem ((hG p).inv _ (hr f) j) (near p f j)
  · exact ge_mono (a := -c p) (by simpa using sub_mem ((hG p).inv f hf i) (near p (nabla S f) i)) (by simp)

end PCurvatureTheory.Trace.Poles
