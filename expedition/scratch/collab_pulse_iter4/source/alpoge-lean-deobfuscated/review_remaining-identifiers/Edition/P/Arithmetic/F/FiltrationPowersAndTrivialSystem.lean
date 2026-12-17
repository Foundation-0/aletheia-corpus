/- Reading edition
The filtration estimates give a one-variable elimination step and a filtration
built from generators. The proof also relaxes weight bounds, identifies
the constant lift with a shift and constructs the trivial tangent system.
-/

import P.Arithmetic.S.SlotDegreeFormulasAndRescalingBounds
import P.Vojta.P.ProductBoundForGrowthIterates
import P.Arithmetic.W.WittStageCoefficientBoundReductions
import P.Arithmetic.R.RelativeHeightInequalityAndDescent

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)
open Fintype (card)
open LayeredLineStatement

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
private lemma indexWeight_add (a b : WittMultiIndex fun _ : Fin 1 => m + 1) :
    indexWeight p (1 : Fin 1 → ℝ) (a + b) = indexWeight p (1 : Fin 1 → ℝ) a + indexWeight p (1 : Fin 1 → ℝ) b := by
  unfold indexWeight
  exact map_add _ _ _

private lemma pow_coeff_mem_filtration {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (N : ℝ → Submodule K S) (hN : Monotone N) (h1 : (1 : S) ∈ N 0)
    (hmul : ∀ a b y z, y ∈ N a → z ∈ N b → y * z ∈ N (a + b)) (d : ℕ)
    (P : CoordPolynomial S fun _ : Fin 1 => m + 1) (hP : ∀ J, P.coeff J ∈ N d) (k : ℕ) :
    ∀ J, (P ^ k).coeff J ∈ N (k * d : ℕ) := by
  classical
  induction k with
  | zero =>
    intro J
    rw [pow_zero, coeff_one]
    split_ifs
    · simpa using h1
    · exact Submodule.zero_mem _
  | succ k ih =>
    intro J
    rw [pow_succ', coeff_mul]
    refine Submodule.sum_mem _ fun q _ => ?_
    exact hN (le_of_eq (by push_cast; ring)) (hmul _ _ _ _ (hP q.1) (ih q.2))

omit [Fact p.Prime] in
private lemma pow_coeff_mem_base_mul {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (N : ℝ → Submodule K S) (hN : Monotone N) (h1 : (1 : S) ∈ N 0)
    (hmul : ∀ a b y z, y ∈ N a → z ∈ N b → y * z ∈ N (a + b)) (𝔅 : Submodule K S) (d : ℕ)
    (P : CoordPolynomial S fun _ : Fin 1 => m + 1) (hP : ∀ J, P.coeff J ∈ N d)
    (hB : ∀ J, indexWeight p (1 : Fin 1 → ℝ) J ≤ 1 → P.coeff J ∈ 𝔅) (c : ℕ) :
    ∀ J, indexWeight p (1 : Fin 1 → ℝ) J ≤ (c + 1 : ℕ) →
        (P ^ (c + 1)).coeff J ∈ 𝔅 * N ((c + 1) * d : ℕ) := by
  classical
  have hNN : ∀ a b, N a * N b ≤ N (a + b) := fun a b =>
    Submodule.mul_le.mpr fun y hy z hz => hmul _ _ _ _ hy hz
  induction c with
  | zero =>
    intro J hIndexJ
    rw [zero_add, pow_one]
    have hb := hB J (by simpa using hIndexJ)
    have hOneMem : (1 : S) ∈ N ((0 + 1) * d : ℕ) := hN (by positivity) h1
    simpa using Submodule.mul_mem_mul hb hOneMem
  | succ c ih =>
    intro J hIndexJ
    rw [pow_succ', coeff_mul]
    refine Submodule.sum_mem _ fun q hq => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    have hWeightAdd : indexWeight p (1 : Fin 1 → ℝ) J = indexWeight p 1 q.1 + indexWeight p 1 q.2 := by
      rw [← hq]; exact indexWeight_add _ _
    by_cases hLeOne12 : indexWeight p (1 : Fin 1 → ℝ) q.1 ≤ 1
    · have hm := Submodule.mul_mem_mul (hB _ hLeOne12)
        (pow_coeff_mem_filtration N hN h1 hmul d P hP (c + 1) q.2)
      refine mul_le_mul' le_rfl (hN ?_) hm
      push_cast; nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    · have h2 : indexWeight p (1 : Fin 1 → ℝ) q.2 ≤ (c + 1 : ℕ) := by
        push_cast at hIndexJ ⊢; linarith
      have hm := Submodule.mul_mem_mul (ih q.2 h2) (hP q.1)
      rw [mul_assoc] at hm
      rw [mul_comm (P.coeff q.1)]
      have hle : N (((c + 1) * d : ℕ) : ℝ) * N (d : ℝ) ≤ N (((c + 1 + 1) * d : ℕ) : ℝ) :=
        (hNN _ _).trans (hN (le_of_eq (by push_cast; ring)))
      have hle' : 𝔅 * (N (((c + 1) * d : ℕ) : ℝ) * N (d : ℝ)) ≤ 𝔅 * N (((c + 1 + 1) * d : ℕ) : ℝ) :=
        mul_le_mul' le_rfl hle
      exact hle' hm

private lemma imported_level_step_bound (additionLawsExistIff : GrowthIterationProperties) (m d e : ℕ)
    (he : e ≤ importedProjectiveLevelBound (m + 2) 1 (4 * (m + 1) * d)) :
    e + 4 * (m + 1) * d + 1 ≤ importedProjectiveLevelBound (m + 2) 2 d := by
  obtain ⟨hF, -, hG⟩ := additionLawsExistIff (m + 2)
  obtain ⟨hFirst2, -, hsum, -⟩ := hG _ hF
  unfold importedProjectiveLevelBound at he ⊢
  rw [pow_one] at he
  rw [show (9 : ℕ) ^ 2 = 81 by norm_num]
  set F := baseGrowth (m + 2)
  set k := 4 * (m + 1) * d
  have h1 : k ≤ F^[9] k := hFirst2 0 9 k k (by norm_num) le_rfl
  have h2 := (hsum 9 k e k he h1).1
  have h3 : k ≤ F^[1] d := by
    change k ≤ baseGrowth (m + 2) d
    unfold baseGrowth
    have hsq : 4 * (m + 1) * d ≤ (m + 2 + d + 2) ^ 2 := by
      zify; nlinarith [sq_nonneg ((m : ℤ) + 1 - d)]
    refine hsq.trans (Nat.pow_le_pow_right (by omega) ?_)
    nlinarith
  have h4 : F^[9 + 1] k ≤ F^[10] (F^[1] d) := hFirst2 _ 10 _ _ (by norm_num) h3
  rw [← Function.iterate_add_apply] at h4
  have h5 : F^[10 + 1] d ≤ F^[81] d := hFirst2 _ 81 d d (by norm_num) le_rfl
  have hLinLe : e + k + 1 ≤ 1000 * (e + k + e * k + 1) := by nlinarith
  calc e + k + 1 ≤ 1000 * (e + k + e * k + 1) := hLinLe
    _ ≤ F^[9 + 1] k := h2
    _ ≤ F^[10 + 1] d := h4
    _ ≤ F^[81] d := h5

private lemma pow_mem_filtration {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (N : ℝ → Submodule K S) (h1 : (1 : S) ∈ N 0)
    (hmul : ∀ a b y z, y ∈ N a → z ∈ N b → y * z ∈ N (a + b)) {y : S} {a : ℝ} (hy : y ∈ N a) :
    ∀ n : ℕ, y ^ n ∈ N (n * a) := by
  intro n
  induction n with
  | zero => simpa using h1
  | succ n ih =>
    rw [pow_succ]
    have := hmul _ _ _ _ ih hy
    convert this using 2
    push_cast
    ring

private lemma mul_mem_base_mul_filtration {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (N : ℝ → Submodule K S) (hmul : ∀ a b y z, y ∈ N a → z ∈ N b → y * z ∈ N (a + b))
    (𝔅 : Submodule K S) {u v : ℝ} {a X : S} (ha : a ∈ N u) (hX : X ∈ 𝔅 * N v) :
    a * X ∈ 𝔅 * N (v + u) := by
  rw [mul_comm a X]
  have h1 : X * a ∈ 𝔅 * N v * N u := Submodule.mul_mem_mul hX ha
  rw [mul_assoc] at h1
  have hle : N v * N u ≤ N (v + u) := Submodule.mul_le.2 fun y hy z hz => hmul _ _ _ _ hy hz
  have hle' : 𝔅 * (N v * N u) ≤ 𝔅 * N (v + u) :=
    Submodule.mul_le.2 fun b hb w hw => Submodule.mul_mem_mul hb (hle hw)
  exact hle' h1

theorem one_var_elimination_bound : LayeredLineStatement := by
  intro span additionLawsExistIff elim m d
  obtain ⟨e, he, H⟩ := elim (m + 2) 1 (m + 1) (4 * (m + 1) * d) (by omega) (by omega)
  have hG := imported_level_step_bound additionLawsExistIff m d e he
  refine ⟨e, by dsimp only; omega, ?_⟩
  intro p _ hp K S ι _ _ _ _ _ _ _ Q x 𝔅 l t hQ hDeg hLast
  dsimp only at hp ⊢
  classical
  obtain ⟨b₀, hb₀, hmax⟩ := Q.support.exists_max_image
    (fun b => Finsupp.weight (offWeight (p := p) l) b)
    (Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hQ))
  have hPowPos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr (Nat.Prime.pos Fact.out)) m
  obtain ⟨α, hAlphaDef⟩ : ∃ α, α = eraseSlot l b₀ := ⟨_, rfl⟩
  have hWeightEq : Finsupp.weight (offWeight (p := p) l) α =
      Finsupp.weight (offWeight (p := p) l) b₀ := by
    have h := retarget_slot_add_erase_eq l b₀
    rw [← hAlphaDef] at h
    conv_rhs => rw [← h]
    suffices h0 : Finsupp.weight (offWeight (p := p) l)
        (Finsupp.mapDomain (includeWittSlot l) (slotMultiIndex l b₀)) = 0 by
      rw [map_add, h0, zero_add]
    rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (fun _ => by simp)
      (fun _ _ _ => by rw [add_smul])]
    refine Finset.sum_eq_zero fun v _ => ?_
    simp [offWeight, includeWittSlot]
  have hα : ∀ b ∈ Q.support, Finsupp.weight (offWeight (p := p) l) b ≤
      Finsupp.weight (offWeight (p := p) l) α := fun b hb => hWeightEq ▸ hmax b hb
  have hAlphaZero : ∀ v : CoordIndex (fun _ : ι => m + 1), v.1.1 = l → α v = 0 := by
    intro v hWitness
    simp [hAlphaDef, eraseSlot, hWitness]
  obtain ⟨f, hfDef⟩ : ∃ f, f = slotCoefficient l α Q := ⟨_, rfl⟩
  have hf : f ≠ 0 := by rw [hfDef, hAlphaDef]; exact slot_coefficient_ne_zero_of_mem l Q hb₀
  have hSuppLe : ∀ a ∈ f.support, slotDegree p a 0 ≤ d * p ^ m := hfDef ▸ slot_coefficient_degree_le l α Q hDeg
  have hWeightLe : ∀ a ∈ f.support, indexWeight p (1 : Fin 1 → ℝ) a ≤ d := by
    intro a ha
    rw [AdaptedRescalingRepresentation.indexWeight_eq_sum, Fin.sum_univ_one, div_le_iff₀ hPowPos]
    exact_mod_cast hSuppLe a ha
  have hPowMem : ∀ n : ℕ, f ^ n ∈ weightAtMost p (fun _ : Fin 1 => m + 1) K 1 (n * d : ℕ) := by
    intro n
    induction n with
    | zero =>
      refine mem_weightAtMost_iff.2 fun a ha => ?_
      rw [pow_zero, support_one, Finset.mem_singleton] at ha
      subst ha
      simp [indexWeight]
    | succ n ih =>
      rw [pow_succ]
      have := mul_mem_weightAtMost ih (mem_weightAtMost_iff.2 hWeightLe)
      convert this using 2
      push_cast
      ring
  have hep : e < p := by omega
  obtain ⟨M, J, A, h, hHeight, hDegreeBound, hFrob, hExists⟩ := H p hep K (f ^ (4 * (m + 1))) (pow_ne_zero _ hf)
    (by simpa [mul_assoc] using hPowMem (4 * (m + 1)))
  obtain ⟨y, hyDef⟩ : ∃ y : CoordinateFamily p (Fin 1) S, y = fun _ => x l := ⟨_, rfl⟩
  obtain ⟨z, hzDef⟩ : ∃ z : S, z = (x l).coeff 0 ^ p ^ m := ⟨_, rfl⟩
  obtain ⟨hSpan, hYBound, hYAux, hGenTop3, -, -, -, hSpanY⟩ := span p K (m + 1) (Fin 1) S y
  obtain ⟨-, -, -, hGenTop, -, -, -, hSpanY2⟩ := span p K (m + 1) ι S x
  obtain ⟨basisVec, hBasisVec⟩ : ∃ basisVec : Unit → WittVector p S,
      basisVec = fun _ => WittVector.teichmuller p ((x l).coeff 0) := ⟨_, rfl⟩
  obtain ⟨hPowMono, hFirst3, hSpanAux, hGen, -, -, -, -⟩ := span p K (m + 1) Unit S basisVec
  have hYX : ∀ k : ℝ, evalSpace p K (m + 1) y k ≤ evalSpace p K (m + 1) x k := by
    intro k
    have := hSpanY2 (Fin 1) y 1 k (fun _ => by simpa [hyDef] using hGenTop l)
    simpa using this
  have hTY : ∀ k : ℝ, evalSpace p K (m + 1) basisVec k ≤ evalSpace p K (m + 1) y k := by
    intro k
    have := hSpanY Unit basisVec 1 k (fun _ j hj => by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp only [hBasisVec, WittVector.teichmuller_coeff_zero]
        simpa [hyDef] using hGenTop3 0 0 (Nat.succ_pos m)
      · simp only [hBasisVec, WittVector.teichmuller_coeff_pos _ _ _ hj0]
        exact Submodule.zero_mem _)
    simpa using this
  have hPowMem2 : ∀ k : ℕ, z ^ k ∈ evalSpace p K (m + 1) basisVec k := by
    intro k
    have h0 := hGen () 0 (Nat.succ_pos m)
    have e0 : (basisVec ()).coeff 0 = (x l).coeff 0 := by rw [hBasisVec, WittVector.teichmuller_coeff_zero]
    rw [e0] at h0
    have := pow_mem_filtration _ hFirst3 hSpanAux h0 (p ^ m * k)
    rw [hzDef, ← pow_mul]
    convert this using 2
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero Fact.out)
    push_cast
    field_simp
    ring
  obtain ⟨P, hPEq⟩ : ∃ P, P = shift p m y f := ⟨_, rfl⟩
  have hPc : ∀ I, P.coeff I = ev K _ y (D p K I f) :=
      fun I => hPEq ▸ AdaptedRescalingRepresentation.coeff_shift_eq_ev_D y f I
  have hPN : ∀ I, P.coeff I ∈ evalSpace p K (m + 1) y (d : ℕ) := by
    intro I
    rw [hPc]
    refine Submodule.mem_map.2 ⟨D p K I f, mem_weightAtMost_iff.2 fun a ha => ?_, rfl⟩
    obtain ⟨b, hb, hbt⟩ := slot_degree_of_mem_diff_support ha
    have h1 := hSuppLe b hb
    have h2 : slotDegree p a 0 ≤ slotDegree p b 0 := by rw [hbt, Pi.add_apply]; exact Nat.le_add_right _ _
    rw [AdaptedRescalingRepresentation.indexWeight_eq_sum, Fin.sum_univ_one, div_le_iff₀ hPowPos]
    exact_mod_cast h2.trans h1
  have hCoeffMem : ∀ I, indexWeight p (1 : Fin 1 → ℝ) I ≤ 1 → P.coeff I ∈ 𝔅 := by
    intro I hI
    rw [hPc, hyDef, hfDef, ev_D_of_maximal_off_slot_weight l x Q α hα hAlphaZero I, ← AdaptedRescalingRepresentation.coeff_shift_eq_ev_D]
    refine hLast _ ?_
    have := index_weight_retarget_add_erase_le (p := p) l I b₀ (hDeg b₀ hb₀)
    rw [← hAlphaDef] at this
    push_cast at this ⊢
    linarith
  have hBound := pow_coeff_mem_base_mul _ hSpan hYBound hYAux 𝔅 d P hPN hCoeffMem (4 * m + 3)
  have h4 : 4 * m + 3 + 1 = 4 * (m + 1) := by ring
  rw [h4] at hBound
  have hEvalEq : ev K (fun _ : Fin 1 => m + 1) y (wittFrobeniusSubstitution p _ K h) = aeval (fun _ : Fin 1 => z) h := by
    simp only [wittFrobeniusSubstitution]
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    refine congrArg (fun g => aeval g h) (funext fun i => ?_)
    rw [Nat.add_sub_cancel, map_pow, hzDef]
    congr 1
    have hu := AdaptedRescalingRepresentation.witt_variables_coeff_eq_X (p := p) (m := m) (S := K)
      (⟨(i, 0), Nat.succ_pos m⟩ : CoordIndex fun _ : Fin 1 => m + 1)
    simp only at hu
    rw [hu]
    simp only [ev, hyDef]
    exact aeval_X _ _
  have hAevalMemProduct : aeval (fun _ : Fin 1 => z) h ∈ 𝔅 * evalSpace p K (m + 1) y
      ((4 * (m + 1) * d : ℕ) + e) := by
    rw [← hEvalEq, hFrob, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_mul]
    have hA : ev K _ y (A i) ∈ evalSpace p K (m + 1) y e := Submodule.mem_map.2 ⟨A i, (hExists i).2, rfl⟩
    have hD : ev K _ y (D p K (J i) (f ^ (4 * (m + 1)))) = (P ^ (4 * (m + 1))).coeff (J i) := by
      rw [← AdaptedRescalingRepresentation.coeff_shift_eq_ev_D, hPEq, hfDef, shift, shift, map_pow]
    rw [hD]
    have hIndexJ := (hExists i).1
    have := mul_mem_base_mul_filtration _ hYAux 𝔅 hA (hBound (J i) (by push_cast at hIndexJ ⊢; linarith))
    simpa [mul_assoc] using this
  obtain ⟨s₀, hs₀, hMin⟩ := h.support.exists_min_image (fun s => s 0)
    (Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hHeight))
  have hc₀ : h.coeff s₀ ≠ 0 := mem_support_iff.mp hs₀
  have hsum : ∀ s : Fin 1 →₀ ℕ, (s.sum fun _ n => n) = s 0 := by
    intro s
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_one]
  have hle : ∀ s ∈ h.support, s 0 ≤ e := by
    intro s hs
    have := le_totalDegree hs
    rw [hsum] at this
    omega
  have hProdPow : ∀ s : Fin 1 →₀ ℕ, (s.prod fun _ k => z ^ k) = z ^ s 0 := by
    intro s
    rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_one]
  have hgt : ∀ s ∈ h.support.erase s₀, s₀ 0 + 1 ≤ s 0 := by
    intro s hs
    obtain ⟨hsNe, hs⟩ := Finset.mem_erase.mp hs
    have h1 := hMin s hs
    have h2 : s 0 ≠ s₀ 0 := fun heq =>
      hsNe (Finsupp.ext fun i => by rw [Subsingleton.elim i 0]; exact heq)
    omega
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : S,
      w₀ = ∑ s ∈ h.support.erase s₀, h.coeff s • z ^ (s 0 - s₀ 0 - 1) := ⟨_, rfl⟩
  have hH : aeval (fun _ : Fin 1 => z) h = h.coeff s₀ • z ^ s₀ 0 + z ^ (s₀ 0 + 1) * w₀ := by
    conv_lhs => rw [h.as_sum]
    rw [map_sum, ← Finset.add_sum_erase _ _ hs₀, hw₀, Finset.mul_sum]
    congr 1
    · rw [aeval_monomial, hProdPow, Algebra.smul_def]
    · refine Finset.sum_congr rfl fun s hs => ?_
      rw [aeval_monomial, hProdPow, Algebra.smul_def, mul_left_comm, ← pow_add]
      have := hgt s hs
      rw [show s₀ 0 + 1 + (s 0 - s₀ 0 - 1) = s 0 by omega]
  have hw0Mem : w₀ ∈ evalSpace p K (m + 1) basisVec e := by
    rw [hw₀]
    refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ (hPowMono ?_ (hPowMem2 _))
    have h2 := hle s (Finset.mem_of_mem_erase hs)
    exact_mod_cast (by omega : s 0 - s₀ 0 - 1 ≤ e)
  have hMono : ∀ a b : ℝ, a ≤ b →
      𝔅 * evalSpace p K (m + 1) y a ≤ 𝔅 * evalSpace p K (m + 1) y b := fun a b hab =>
    Submodule.mul_le.2 fun u hu w hw => Submodule.mul_mem_mul hu (hSpan hab hw)
  have hPowExists : ∀ n : ℕ, ∃ q ∈ evalSpace p K (m + 1) basisVec (n * e : ℕ),
      ∃ β ∈ 𝔅 * evalSpace p K (m + 1) y (((4 * (m + 1) * d : ℕ) + e) + n * (e + 1) : ℝ),
        z ^ e = z ^ (e + n) * q + β := by
    intro n
    induction n with
    | zero => exact ⟨1, by simpa using hFirst3, 0, Submodule.zero_mem _, by simp⟩
    | succ n ih =>
      obtain ⟨q, hq, β, hβ, hSpec70⟩ := ih
      obtain ⟨k, hk⟩ : ∃ k, k = e + n - s₀ 0 := ⟨_, rfl⟩
      have hLe := hle s₀ hs₀
      have hPowSplit : z ^ (e + n) = z ^ k * z ^ s₀ 0 := by rw [← pow_add]; congr 1; omega
      have hPowSplitSucc : z ^ (e + (n + 1)) = z ^ k * z ^ (s₀ 0 + 1) := by rw [← pow_add]; congr 1; omega
      refine ⟨-((h.coeff s₀)⁻¹ • (w₀ * q)), ?_,
        β + (h.coeff s₀)⁻¹ • (z ^ k * q * aeval (fun _ : Fin 1 => z) h), ?_, ?_⟩
      · refine Submodule.neg_mem _ (Submodule.smul_mem _ _ ?_)
        refine hPowMono ?_ (hSpanAux _ _ _ _ hw0Mem hq)
        push_cast
        exact le_of_eq (by ring)
      · have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
        refine Submodule.add_mem _ (hMono _ _ ?_ hβ) (Submodule.smul_mem _ _ ?_)
        · push_cast
          linarith
        · have hMulMem : z ^ k * q ∈ evalSpace p K (m + 1) y ((k : ℝ) + (n * e : ℕ)) :=
            hYAux _ _ _ _ (hTY _ (hPowMem2 k)) (hTY _ hq)
          refine hMono _ _ ?_ (mul_mem_base_mul_filtration _ hYAux 𝔅 hMulMem hAevalMemProduct)
          have hk' : (k : ℝ) ≤ e + n := by exact_mod_cast (by omega : k ≤ e + n)
          have hNNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          push_cast at hk' ⊢
          linarith
      · rw [hSpec70, hPowSplit, hPowSplitSucc, hH]
        have hai : algebraMap K S (h.coeff s₀)⁻¹ * algebraMap K S (h.coeff s₀) = 1 := by
          rw [← map_mul, inv_mul_cancel₀ hc₀, map_one]
        simp only [Algebra.smul_def]
        linear_combination (-(z ^ k * z ^ s₀ 0 * q)) * hai
  obtain ⟨q, hq, β, hβ, hSpec70⟩ := hPowExists t
  have hxz : ∀ n : ℕ, (x l).coeff 0 ^ (n * p ^ m) = z ^ n := fun n => by
    rw [hzDef, ← pow_mul, mul_comm]
  rw [hxz, hxz, hSpec70]
  obtain ⟨G, hGEq⟩ : ∃ G, G = importedProjectiveLevelBound (m + 2) 2 d := ⟨_, rfl⟩
  rw [← hGEq] at hG ⊢
  have hN : 4 * (m + 1) * d + e + t * (e + 1) ≤ G * (t + 1) := by
    have := Nat.mul_le_mul_left t (show e + 1 ≤ G by omega)
    nlinarith
  have hN' : t * e ≤ G * (t + 1) := by
    have := Nat.mul_le_mul_left t (show e ≤ G by omega)
    nlinarith
  refine Submodule.add_mem_sup (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) ?_) ?_
  · have := hPowMono (show ((t * e : ℕ) : ℝ) ≤ ((G * (t + 1) : ℕ) : ℝ) from
      by exact_mod_cast hN') hq
    rwa [hBasisVec] at this
  · refine (Submodule.mul_le.2 fun u hu w hw => Submodule.mul_mem_mul hu (hYX _ (hSpan ?_ hw))) hβ
    have hR : ((4 * (m + 1) * d + e + t * (e + 1) : ℕ) : ℝ) ≤ ((G * (t + 1) : ℕ) : ℝ) := by
      exact_mod_cast hN
    push_cast at hR ⊢
    linarith

end ArithmeticCore.FixedDegree2

end

namespace ArithmeticCore.FixedDegree2

theorem span_filtration_exists : StageCriterionFromGenerators := by
  intro K S φ _ _ _ 𝒪 𝓡 𝓕 len G h1 hG hlast
  refine ⟨fun a => Submodule.span K (⋃ b < a, G b), by simp, fun a ha => ⟨?_, fun f => ?_⟩, hlast⟩
  · rw [Submodule.span_le, Set.iUnion₂_subset_iff]
    intro b hb y hy
    exact (hG b (by omega) y hy).1
  · rw [Submodule.span_le, Set.iUnion₂_subset_iff]
    intro b hb y hy
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb | rfl
    · have hySpan : y ∈ Submodule.span K (⋃ b < a, G b) :=
        Submodule.subset_span (Set.mem_iUnion₂.mpr ⟨b, hb, hy⟩)
      have hmul := Submodule.mul_mem_mul (Submodule.mem_sup_left hySpan : y ∈ _ ⊔ 𝓡) h1
      rw [mul_one] at hmul
      exact Submodule.mem_sup_right hmul
    · exact (hG b ha y hy).2 f

end ArithmeticCore.FixedDegree2

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial squareThickening)

namespace WeightBoundRelaxation

private theorem weightAtLeast_antitone {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {t t' : ℝ}
    (h : t' ≤ t) :
    weightAtLeast p dep K 1 t ≤ weightAtLeast p dep K 1 t' :=
  restrictSupport_mono K fun _ ha => le_trans h ha

private theorem weightAtMost_mono2 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {k k' : ℝ}
    (h : k ≤ k') :
    weightAtMost p dep K 1 k ≤ weightAtMost p dep K 1 k' :=
  restrictSupport_mono K fun _ ha => le_trans ha h

private theorem weightBound_mono (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    {ι κ : Type}
    {t t' : ℝ} {k k' : ℕ} (ht : t' ≤ t) (hk : k ≤ k') (r : CoordinateFamily p κ (WittCoordinatePolynomial K n ι)) :
    squareThickening p K n t k r ≤ squareThickening p K n t' k' r :=
  Submodule.map_mono (inf_le_inf (weightAtLeast_antitone ht) (weightAtMost_mono2 (by exact_mod_cast hk)))

end WeightBoundRelaxation

open WeightBoundRelaxation in
theorem weight_bound_relax : WeightBoundRelaxation := by
  intro p _ m K σ ν _ _ _ _ ρ θ θ' k k' Q hθ hk ⟨E, hE, hQ⟩
  exact ⟨E, hE.trans hk, mul_le_mul' (weightBound_mono p K (m + 1) (by exact_mod_cast hθ) hk _)
    (weightAtMost_mono2 (by exact_mod_cast hk)) hQ⟩

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses

theorem ev_constant_lift : IdentitySegmentEqualsShift := by
  intro p _ m K S ι _ _ _ _ _ x Q
  show ev K _ _ Q = ev K _ _ Q
  have h : (fun l => WittVector.map (C : S →+* CoordPolynomial S fun _ : ι => m + 1) (x l) +
      ∑ k, WittVector.map C ((1 : Matrix ι ι (WittVector p S)) l k) * wittVariables p
          (fun _ : ι => m + 1) S k) =
      CoordinateFamily.map (C : S →+* CoordPolynomial S fun _ : ι => m + 1) x + wittVariables p _ S := by
    funext l
    simp only [Matrix.one_apply, apply_ite (WittVector.map _), map_one, map_zero, ite_mul, one_mul,
        zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.add_apply]
    rfl
  exact congrArg (fun y => ev K _ y Q) h

end ArithmeticCore.FixedDegree2

end

namespace ArithmeticCore.FixedDegree2
open ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ArithmeticCore.UniformExplicitBoundsForm

namespace TrivialSystemExists

private noncomputable def trivialTangentSystem (d : ℕ) : RationalPolynomialData (Fin d) 0 :=
  RationalPolynomialData.mk Empty Empty.elim d (Function.Embedding.refl _) (fun _ => 0) Fin.elim0

private theorem mem_map_trivialSystem (d : ℕ) (i : Fin d) :
    i ∈ Finset.map (trivialTangentSystem d).e Finset.univ := by
  simp only [trivialTangentSystem, Finset.mem_map]
  exact ⟨i, Finset.mem_univ i, rfl⟩

private theorem trivialSystem_size_zero (d : ℕ) : (trivialTangentSystem d).Size2 0 := by
  refine ⟨(Fintype.card_eq_zero : Fintype.card Empty = 0).le, fun _ => ?_, fun i => Fin.elim0 i⟩
  simp [trivialTangentSystem, Bounded2]

private theorem height_empty_eq_one (k : Type) [Field k] [NumberField k] (c : Empty → k) :
    parameterHeight c = 1 := by
  simp [parameterHeight]

private theorem trivialSystem_solves (k : Type) [Field k] (d : ℕ) (c : (trivialTangentSystem d).γ → k)
    (a : Fin d → k) : isRegularAtPoint (trivialTangentSystem d) c a := by
  refine ⟨fun i hi => absurd (mem_map_trivialSystem d i) hi, fun v hWitness _ => funext fun l => hWitness l (mem_map_trivialSystem d l)⟩

end TrivialSystemExists

open TrivialSystemExists in
theorem trivial_system_exists : TrivialSystemExists := fun k _ _ d =>
  ⟨trivialTangentSystem d, Empty.elim, rfl, trivialSystem_size_zero d, height_empty_eq_one k _, trivialSystem_solves k d _⟩

end ArithmeticCore.FixedDegree2
