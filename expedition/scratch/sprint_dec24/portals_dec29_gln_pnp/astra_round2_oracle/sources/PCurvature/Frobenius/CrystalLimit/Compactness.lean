import PCurvature.Frobenius.Divisibility
import PCurvature.Frobenius.Defs
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Instances.Matrix

namespace PCurvatureTheory.Frob.Limit
open Polynomial Matrix PadicInt
open scoped PowerSeries PowerSeries.WithPiTopology
variable {p m b : ℕ} [Fact p.Prime] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

theorem adic : Adic ℤ_[p] p := ⟨Fact.out, irreducible_p⟩

local instance instCompactSpacePowerSeriesPadicInt : CompactSpace ℤ_[p]⟦X⟧ := Pi.compactSpace

theorem isClosed_dvd (c : ℤ_[p]⟦X⟧) : IsClosed {f | c ∣ f} := by
  convert (isCompact_range (f := (c * ·)) (by fun_prop)).isClosed using 1
  exact Set.ext fun _ => exists_congr fun _ => eq_comm

theorem isClosed_exists {α β : Type} [TopologicalSpace α] {s : Set β} (hs : s.Finite) {P : β → α → Prop} (h : ∀ i, IsClosed {x | P i x}) :
    IsClosed {x | ∃ i ∈ s, P i x} := by
  convert hs.isClosed_biUnion fun i _ => h i using 1
  ext; simp

theorem isClosed_forall {α : Type} {β : Sort*} [TopologicalSpace α] {P : β → α → Prop} (h : ∀ i, IsClosed {x | P i x}) : IsClosed {x | ∀ i, P i x} := by
  convert isClosed_iInter h using 1
  ext; simp

theorem isClosed_degree (q : ℤ_[p][X]) (j d : ℕ) : IsClosed {f | Degree p q j d f} := by
  have : IsClosed {f : ℤ_[p]⟦X⟧ | ∃ G : ℤ_[p][X], G.natDegree ≤ d ∧ (p : ℤ_[p]⟦X⟧) ^ j ∣ f - G} := by
    have := PowerSeries.WithPiTopology.continuous_C (R := ℤ_[p])
    convert (isCompact_range (f := fun a : (ℕ → ℤ_[p]) × ℤ_[p]⟦X⟧ =>
      (p : ℤ_[p]⟦X⟧) ^ j * a.2 + ∑ i ∈ .range (d + 1), PowerSeries.C (a.1 i) * .X ^ i) (by fun_prop)).isClosed using 1
    have e (a : ℕ → ℤ_[p]) : ∑ i ∈ .range (d + 1), PowerSeries.C (a i) * .X ^ i = (∑ i ∈ .range (d + 1), C (a i) * X ^ i : ℤ_[p][X]) := by
      rw [← coeToPowerSeries.ringHom_apply, map_sum]; simp
    refine Set.ext fun f => ⟨fun ⟨G, l, r, h⟩ => ⟨(G.coeff, r), ?_⟩, fun ⟨a, h⟩ => ⟨∑ i ∈ .range (d + 1), C (a.1 i) * X ^ i, ?_, a.2, ?_⟩⟩
    · simp only [e, ← h, ← G.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le l), sub_add_cancel]
    · exact natDegree_sum_le_of_forall_le _ _ fun i l => (natDegree_C_mul_X_pow_le _ _).trans (Finset.mem_range_succ_iff.1 l)
    · simp only [← h, e, add_sub_cancel_right]
  simp only [Degree, exists_and_left]
  exact isClosed_exists (Set.finite_Iic d) fun n => this.preimage (f := ((q : ℤ_[p]⟦X⟧) ^ n * ·)) (by fun_prop)

theorem isClosed_map_eq (y : (ZMod p)⟦X⟧) : IsClosed {f : ℤ_[p]⟦X⟧ | f.map toZMod = y} := by
  obtain ⟨y, rfl⟩ := PowerSeries.map_surjective _ (ZMod.ringHom_surjective (toZMod (p := p))) y
  convert (isClosed_dvd (p : ℤ_[p]⟦X⟧)).preimage (continuous_sub_right y) using 1
  ext f; simp [← adic.series_map_eq_zero (toZMod (p := p)), sub_eq_zero]

theorem finite_cartier (T T' : Framed (ZMod p) ι κ m b) : {G | Cartier p T T' G}.Finite := by
  refine .of_finite_image (f := fun G i j (n : Fin ((b + 1) * (2 * b + 1) * p + 1)) => (G i j).coeff n) (Set.toFinite _) fun G h G' h' e => ?_
  ext1 i j
  exact (ext_iff_natDegree_le (h.degree i j) (h'.degree i j)).2 fun n l => congr($e i j ⟨n, Nat.lt_succ_of_le l⟩)

theorem continuous_defect (T T' : Sys ℤ_[p] ι) (i j) : Continuous fun g => defect p T T' g i j := by
  have : Continuous (PowerSeries.derivative (R := ℤ_[p])) := continuous_iff_continuousAt.2 fun f =>
    (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto _ _ _ _).2 fun n => by
      simp only [PowerSeries.coeff_derivative]
      exact ((PowerSeries.WithPiTopology.continuous_coeff _ _).tendsto f).mul_const _
  have entry (i j) : Continuous fun g : Matrix ι ι ℤ_[p]⟦X⟧ => g i j := continuous_id.matrix_elem i j
  simp only [defect, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, map_apply, mul_apply, smul_eq_mul]
  fun_prop

theorem exists_limit {T T' : Framed ℤ_[p] ι κ m b} (h : Tower p toZMod T T') :
    ∃ g G, Cartier p (T.map toZMod) (T'.map toZMod) G ∧ Reduces p toZMod T g G ∧
      defect p T.toSys T'.toSys g = 0 ∧ ∀ i j, Overconvergent T.q (g i j) := by
  obtain ⟨C, h⟩ := h
  have : CompactSpace (Matrix ι ι ℤ_[p]⟦X⟧) := inferInstanceAs (CompactSpace (ι → ι → _))
  let K (l) := {g | (∃ G, Cartier p (T.map toZMod) (T'.map toZMod) G ∧ Reduces p toZMod T g G) ∧
    ∀ i j, (p : ℤ_[p]⟦X⟧) ^ l ∣ defect p T.toSys T'.toSys g i j ∧ ∀ l' ≤ l, Degree p T.q l' (C * l') (g i j)}
  have entry (i j) : Continuous fun g : Matrix ι ι ℤ_[p]⟦X⟧ => g i j := continuous_id.matrix_elem i j
  have closed (l) : IsClosed (K l) := by
    refine .and (isClosed_exists (finite_cartier _ _) fun G => ?_) ?_ <;> refine isClosed_forall fun i => isClosed_forall fun j => ?_
    · simpa using (isClosed_map_eq (G i j : (ZMod p)⟦X⟧)).preimage ((entry i j).const_mul ((T.q : ℤ_[p]⟦X⟧) ^ ((2 * b + 1) * p)))
    · exact .and ((isClosed_dvd _).preimage (continuous_defect _ _ i j))
        (isClosed_forall fun _ => isClosed_forall fun _ => (isClosed_degree _ _ _).preimage (entry i j))
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    (fun l g h => ⟨h.1, fun i j => ⟨(pow_dvd_pow _ l.le_succ).trans (h.2 i j).1, fun _ e => (h.2 i j).2 _ (e.trans l.le_succ)⟩⟩)
    (fun l => (h l).imp fun _ ⟨G, c, r, h⟩ => ⟨⟨G, c, r⟩, h⟩) (closed 0).isCompact closed
  rw [Set.mem_iInter] at hg
  obtain ⟨G, c, r⟩ := (hg 0).1
  refine ⟨g, G, c, r, ?_, fun i j => ⟨C, fun l => ((hg l).2 i j).2 l le_rfl⟩⟩
  refine Matrix.ext fun i j => PowerSeries.ext fun n => ext_of_toZModPow.1 fun l => ?_
  simpa [← Ideal.mem_span_singleton, ← ker_toZModPow] using pow_dvd_series.1 ((hg l).2 i j).1 n

end PCurvatureTheory.Frob.Limit
