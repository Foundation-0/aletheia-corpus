import AbcConjecture.NumberFields.CurveHeightBound.WittAlgebraStatements

noncomputable section

namespace AbcNumberFields.D

namespace Projector

variable {K B : Type} [Field K] [CommRing B] [Algebra K B] (nab : Derivation K B B)

theorem nabla_mul₂ (a b : B) : nab (a * b) = a * nab b + b * nab a := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

theorem projectorSeq_one (g u : B) : pj nab g u 1 = nab u := rfl

theorem projectorIterate_add_two (g u : B) (j : ℕ) :
    pj nab g u (j + 2) =
      g * nab (pj nab g u (j + 1)) - ((2 * j + 1 : ℕ) : B) * (nab g * pj nab g u (j + 1)) := rfl

theorem projectorIterate_succ_succ (g u : B) (j : ℕ) :
    pj nab g u (j + 1 + 1) =
      g * nab (pj nab g u (j + 1)) - ((2 * j + 1 : ℕ) : B) * (nab g * pj nab g u (j + 1)) := rfl

theorem projectorIterate_const_mul {c : B} (hc : nab c = 0) (g u : B) (j : ℕ) :
    pj nab g (c * u) j = c * pj nab g u j := by
  have key : ∀ j, pj nab g (c * u) j = c * pj nab g u j ∧
      pj nab g (c * u) (j + 1) = c * pj nab g u (j + 1) := by
    intro j
    induction j with
    | zero => exact ⟨rfl, by rw [zero_add, projectorSeq_one, projectorSeq_one, nabla_mul₂, hc, mul_zero, add_zero]⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      rw [projectorIterate_succ_succ, projectorIterate_succ_succ, ih.2, nabla_mul₂, hc]
      ring
  exact (key j).1

theorem projectorIterate_add (g u v : B) (j : ℕ) : pj nab g (u + v) j = pj nab g u j + pj nab g v j := by
  have key : ∀ j, pj nab g (u + v) j = pj nab g u j + pj nab g v j ∧
      pj nab g (u + v) (j + 1) = pj nab g u (j + 1) + pj nab g v (j + 1) := by
    intro j
    induction j with
    | zero => exact ⟨rfl, by rw [zero_add, projectorSeq_one, projectorSeq_one, projectorSeq_one, map_add]⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      rw [projectorIterate_succ_succ nab g (u + v), projectorIterate_succ_succ nab g u, projectorIterate_succ_succ nab g v, ih.2, map_add]
      ring
  exact (key j).1

theorem proj_const_mul (p : ℕ) (g w0 : B) {c : B} (hc : nab c = 0) (u : B) :
    proj p nab g w0 (c * u) = c * proj p nab g w0 u := by
  simp only [proj, projectorIterate_const_mul nab hc, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun j _ => by ring

theorem proj_add (p : ℕ) (g w0 u v : B) :
    proj p nab g w0 (u + v) = proj p nab g w0 u + proj p nab g w0 v := by
  simp only [proj, projectorIterate_add, mul_add, Finset.sum_add_distrib]
  ring

theorem proj_sub_mem (p : ℕ) (g w0 u : B) :
    proj p nab g w0 u - g ^ (2 * p) * u ∈ Ideal.span {w0} := by
  rw [proj, add_sub_cancel_left]
  refine Ideal.sum_mem _ fun j hj => Ideal.mem_span_singleton.mpr ?_
  have hj1 : j ≠ 0 := by have := (Finset.mem_Ico.mp hj).1; omega
  exact (((dvd_pow (dvd_neg.mpr dvd_rfl) hj1).mul_right _).mul_right _).mul_right _

theorem nabla_mem_span_pow {w0 x : B} (n : ℕ) (hx : x ∈ Ideal.span {w0 ^ n}) :
    nab x ∈ Ideal.span {w0 ^ (n - 1)} := by
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  rw [nabla_mul₂, Derivation.leibniz_pow]
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ ?_) (Ideal.mul_mem_right _ _ ?_)
  · rw [smul_eq_mul, nsmul_eq_mul]
    exact Ideal.mem_span_singleton.mpr ⟨(n : B) * nab w0, by ring⟩
  · exact Ideal.mem_span_singleton.mpr (pow_dvd_pow w0 (Nat.sub_le n 1))

theorem projectorIterate_primitive_mul_one (g w0 E : B) (hw0 : nab w0 = g) :
    pj nab g (w0 * E) 1 = w0 * pj nab g E 1 + g * E := by
  rw [projectorSeq_one, projectorSeq_one, nabla_mul₂, hw0]
  ring

theorem projectorIterate_primitive_mul_add_two (g w0 E : B) (hw0 : nab w0 = g) (i : ℕ) :
    pj nab g (w0 * E) (i + 2) =
      w0 * pj nab g E (i + 2) + ((i + 2 : ℕ) : B) * (g * g) * pj nab g E (i + 1) := by
  induction i with
  | zero =>
    rw [projectorIterate_add_two nab g (w0 * E) 0, projectorIterate_add_two nab g E 0]
    simp only [zero_add, projectorIterate_primitive_mul_one nab g w0 E hw0, projectorSeq_one, map_add, nabla_mul₂, hw0]
    push_cast
    ring
  | succ i ih =>
    have hY := projectorIterate_add_two nab g E i
    rw [projectorIterate_add_two nab g (w0 * E) (i + 1), projectorIterate_add_two nab g E (i + 1), show i + 1 + 1 = i + 2 from rfl, ih]
    simp only [map_add, nabla_mul₂, hw0, Derivation.map_natCast]
    push_cast at hY ⊢
    linear_combination (-((i : B) + 2) * (g * g)) * hY

theorem projectorIterate_mul_sub_mem_span_pow (p : ℕ) (g w0 w1 E : B) (hw1 : nab w1 = -(w0 ^ (p - 1) * g)) (j : ℕ) :
    pj nab g (w1 * E) j - w1 * pj nab g E j ∈ Ideal.span {w0 ^ (p - j)} := by
  have key : ∀ j, (pj nab g (w1 * E) j - w1 * pj nab g E j ∈ Ideal.span {w0 ^ (p - j)}) ∧
      (pj nab g (w1 * E) (j + 1) - w1 * pj nab g E (j + 1) ∈ Ideal.span {w0 ^ (p - (j + 1))}) := by
    intro j
    induction j with
    | zero =>
      refine ⟨?_, ?_⟩
      · show w1 * E - w1 * E ∈ _
        rw [sub_self]
        exact Ideal.zero_mem _
      · rw [zero_add, projectorSeq_one, projectorSeq_one, nabla_mul₂, hw1, add_sub_cancel_left]
        exact Ideal.mem_span_singleton.mpr ⟨-(E * g), by ring⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      have hD := nabla_mem_span_pow nab _ ih.2
      rw [Nat.sub_sub] at hD
      have heq : pj nab g (w1 * E) (j + 1 + 1) - w1 * pj nab g E (j + 1 + 1) =
          g * nab (pj nab g (w1 * E) (j + 1) - w1 * pj nab g E (j + 1)) +
            g * (pj nab g E (j + 1) * nab w1) -
            ((2 * j + 1 : ℕ) : B) * nab g * (pj nab g (w1 * E) (j + 1) - w1 * pj nab g E (j + 1)) := by
        rw [projectorIterate_succ_succ nab g (w1 * E) j, projectorIterate_succ_succ nab g E j, map_sub, nabla_mul₂ nab w1]
        ring
      rw [heq]
      refine Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hD)
        (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ ?_)))
        (Ideal.mul_mem_left _ _
          (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow w0 (by omega)) ih.2))
      rw [hw1]
      exact neg_mem (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton.mpr (pow_dvd_pow w0 (by omega))))
  exact (key j).1

theorem sum_w0_telescope (p : ℕ) [CharP K p] (g w0 v E : B) (hw0 : nab w0 = g)
    (hv : v = -w0) (n : ℕ) (hn : n + 2 ≤ p) :
    g ^ (2 * p) * (w0 * E) + ∑ j ∈ Finset.Ico 1 (n + 2),
        v ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) * pj nab g (w0 * E) j =
      v ^ (n + 1) * w0 * algebraMap K B (((n + 1).factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * (n + 1)) *
        pj nab g E (n + 1) := by
  induction n with
  | zero =>
    simp only [zero_add]
    rw [show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton, projectorIterate_primitive_mul_one nab g w0 E hw0]
    have hA : algebraMap K B (((Nat.factorial 1 : ℕ) : K)⁻¹) = 1 := by simp
    have hg : g ^ (2 * p) = g ^ (2 * p + 1 - 2 * 1) * g := by
      rw [← pow_succ]
      congr 1
      omega
    linear_combination (w0 * E) * hg + (v * g ^ (2 * p + 1 - 2 * 1) * g * E) * hA +
      (g ^ (2 * p + 1 - 2 * 1) * g * E) * hv
  | succ n ih =>
    rw [show n + 1 + 2 = n + 2 + 1 by omega, Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 2), ← add_assoc,
      ih (by omega), show n + 1 + 1 = n + 2 from rfl, projectorIterate_primitive_mul_add_two nab g w0 E hw0 n]
    have hn2 : ((n + 2 : ℕ) : K) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff K p]
      intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    have hfac : (n + 2).factorial = (n + 2) * (n + 1).factorial := Nat.factorial_succ (n + 1)
    have ha : algebraMap K B (((n + 2).factorial : K)⁻¹) * ((n + 2 : ℕ) : B) =
        algebraMap K B (((n + 1).factorial : K)⁻¹) := by
      rw [← map_natCast (algebraMap K B) (n + 2), ← map_mul]
      congr 1
      rw [hfac, Nat.cast_mul, mul_inv, mul_right_comm, inv_mul_cancel₀ hn2, one_mul]
    have hg1 : g ^ (2 * p + 1 - 2 * (n + 1)) = g ^ (2 * p + 1 - 2 * (n + 2)) * (g * g) := by
      rw [← sq, ← pow_add]
      congr 1
      omega
    linear_combination (v ^ (n + 2) * g ^ (2 * p + 1 - 2 * (n + 2)) * (g * g) * pj nab g E (n + 1)) * ha -
      (v ^ (n + 1) * v * algebraMap K B (((n + 1).factorial : K)⁻¹) * pj nab g E (n + 1)) * hg1 +
      (v ^ (n + 1) * algebraMap K B (((n + 1).factorial : K)⁻¹) * pj nab g E (n + 1) *
        g ^ (2 * p + 1 - 2 * (n + 1))) * hv

theorem proj_w0_mem (p : ℕ) [hp : Fact p.Prime] [CharP K p] (g w0 E : B) (hw0 : nab w0 = g) :
    proj p nab g w0 (w0 * E) ∈ Ideal.span {w0 ^ p} := by
  have h2 := hp.out.two_le
  have key := sum_w0_telescope nab p g w0 (-w0) E hw0 rfl (p - 2) (by omega)
  rw [show p - 2 + 2 = p by omega] at key
  rw [proj, key, neg_pow]
  refine Ideal.mem_span_singleton.mpr ⟨(-1) ^ (p - 2 + 1) * algebraMap K B (((p - 2 + 1).factorial : K)⁻¹) *
    g ^ (2 * p + 1 - 2 * (p - 2 + 1)) * pj nab g E (p - 2 + 1), ?_⟩
  have hw : w0 ^ p = w0 ^ (p - 2 + 1) * w0 := by
    rw [← pow_succ]
    congr 1
    omega
  rw [hw]
  ring

theorem proj_w1_mem (p : ℕ) (g w0 w1 E : B) (hw1 : nab w1 = -(w0 ^ (p - 1) * g)) :
    proj p nab g w0 (w1 * E) ∈ Ideal.span {w0 ^ p, w1} := by
  have h1 : w1 ∈ Ideal.span ({w0 ^ p, w1} : Set B) := Ideal.subset_span (by simp)
  have h0 : w0 ^ p ∈ Ideal.span ({w0 ^ p, w1} : Set B) := Ideal.subset_span (by simp)
  rw [proj]
  refine Ideal.add_mem _ ?_ (Ideal.sum_mem _ fun j hj => ?_)
  · rw [mul_comm w1 E, ← mul_assoc]
    exact Ideal.mul_mem_left _ _ h1
  · have hjp : j ≤ p := (Finset.mem_Ico.mp hj).2.le
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp (projectorIterate_mul_sub_mem_span_pow nab p g w0 w1 E hw1 j)
    have hX : pj nab g (w1 * E) j = pj nab g E j * w1 + z * w0 ^ (p - j) := by
      rw [hz]
      ring
    have hpow : w0 ^ p = w0 ^ j * w0 ^ (p - j) := by rw [← pow_add, Nat.add_sub_cancel' hjp]
    rw [hX, neg_pow]
    have hsplit : (-1) ^ j * w0 ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) *
        (pj nab g E j * w1 + z * w0 ^ (p - j)) =
        ((-1) ^ j * w0 ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) * pj nab g E j) * w1 +
        ((-1) ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) * z) * w0 ^ p := by
      rw [hpow]
      ring
    rw [hsplit]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h0)

end Projector

theorem projector : Projector := by
  unfold Projector
  intro p _ K _ _ B _ _ _ nab g w0 w1 _ hw0 hw1
  refine ⟨fun c u hc => Projector.proj_const_mul nab p g w0 hc u, fun u v => Projector.proj_add nab p g w0 u v,
    fun u => Projector.proj_sub_mem nab p g w0 u, fun E => ⟨?_, Projector.proj_w1_mem nab p g w0 w1 E hw1⟩⟩
  exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
    (Projector.proj_w0_mem nab p g w0 E hw0)

end AbcNumberFields.D
