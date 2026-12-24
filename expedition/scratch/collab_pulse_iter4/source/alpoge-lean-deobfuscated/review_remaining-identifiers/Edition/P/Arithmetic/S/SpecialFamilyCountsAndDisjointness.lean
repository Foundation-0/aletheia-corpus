/- Reading edition
Counts the line family and the special δ, β, γ family of octic components as injective
images of root sets, and proves the two families are disjoint.
-/

import P.Arithmetic.E.ExceptionalQuadrupleFiniteness
import P.Arithmetic.P.PlaneOcticReductionStatements

noncomputable section

namespace ArithmeticCore.PlaneOctic2

open NumberField IsDedekindDomain Height Module ArithmeticCore.DiophantineExamples ArithmeticCore.DiophantineExamples.Field ArithmeticCore.PadicCubicGrowth ArithmeticCore.GaussNorm

namespace closing_condition_holds

variable {k : Type} [Field k]

theorem ncard_roots_eq [CharZero k] [IsAlgClosed k] {n : ℕ} (hn : 0 < n) {a : k} (ha : a ≠ 0) :
    {z : k | z ^ n = a}.ncard = n := by
  classical
  have hRootsSet : {z : k | z ^ n = a} = ↑(Polynomial.nthRoots n a).toFinset := by
    ext z; simp [Polynomial.mem_nthRoots hn]
  rw [hRootsSet, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup]
  · rw [Polynomial.nthRoots, IsAlgClosed.card_roots_eq_natDegree, Polynomial.natDegree_X_pow_sub_C]
  · exact Polynomial.nodup_roots (Polynomial.separable_X_pow_sub_C a (by exact_mod_cast hn.ne') ha)

theorem comp_swap_involutive {R : Type} (y : Fin 4 → R) (j : Fin 3) :
    (y ∘ swapOneSucc j) ∘ swapOneSucc j = y := by
  funext i; simp [swapOneSucc]

def lineFamilySet (p : Fin 3 × k × k) : Set (Fin 4 → k) := {x | HasPairedRatios p.2.1 p.2.2 (x ∘ swapOneSucc p.1)}

def specialFamilySet (p : Fin 3 × k × k × k) : Set (Fin 4 → k) :=
  {x | SatisfiesOcticQuadrics p.2.1 p.2.2.1 p.2.2.2 (x ∘ swapOneSucc p.1)}

theorem lineFamily_eq_image (N : ℕ) : pairedPowerCones k N =
    lineFamilySet '' (Set.univ ×ˢ ({z : k | z ^ N = -1} ×ˢ {z : k | z ^ N = -1})) := by
  ext C
  simp only [pairedPowerCones, lineFamilySet, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_univ, true_and,
    Prod.exists]
  constructor
  · rintro ⟨j, ζ, η, hζ, hη, rfl⟩; exact ⟨j, ζ, η, ⟨hζ, hη⟩, rfl⟩
  · rintro ⟨j, ζ, η, ⟨hζ, hη⟩, rfl⟩; exact ⟨j, ζ, η, hζ, hη, rfl⟩

theorem specialFamily_eq_image : octicQuadricCones k =
    specialFamilySet '' (Set.univ ×ˢ ({z : k | z ^ 2 = -2} ×ˢ ({z : k | z ^ 8 = 4} ×ˢ
      {z : k | z ^ 8 = 4}))) := by
  ext C
  simp only [octicQuadricCones, specialFamilySet, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_univ,
    true_and, Prod.exists]
  constructor
  · rintro ⟨j, δ, β, γ, hδ, hβ, hγ, rfl⟩; exact ⟨j, δ, β, γ, ⟨hδ, hβ, hγ⟩, rfl⟩
  · rintro ⟨j, δ, β, γ, ⟨hδ, hβ, hγ⟩, rfl⟩; exact ⟨j, δ, β, γ, hδ, hβ, hγ, rfl⟩

theorem lineFamilySet_injOn {N : ℕ} (hN : 0 < N) :
    Set.InjOn (lineFamilySet (k := k)) (Set.univ ×ˢ ({z : k | z ^ N = -1} ×ˢ {z : k | z ^ N = -1})) := by
  rintro ⟨j, ζ, η⟩ ⟨-, hζ, hη⟩ ⟨j', ζ', η'⟩ ⟨-, hζ', hEtaPrime⟩ h
  simp only [Set.mem_ofPred_eq] at hζ hη hζ' hEtaPrime
  have hZetaNe3 : ζ ≠ 0 := by rintro rfl; simp [zero_pow hN.ne'] at hζ
  have hMemLine : (![ζ, 1, 0, 0] ∘ swapOneSucc j) ∈ lineFamilySet (j', ζ', η') := by
    rw [← h]; show HasPairedRatios ζ η ((![ζ, 1, 0, 0] ∘ swapOneSucc j) ∘ swapOneSucc j)
    rw [comp_swap_involutive]; simp [HasPairedRatios]
  have hSecondPointMem : (![0, 0, η, 1] ∘ swapOneSucc j) ∈ lineFamilySet (j', ζ', η') := by
    rw [← h]; show HasPairedRatios ζ η ((![0, 0, η, 1] ∘ swapOneSucc j) ∘ swapOneSucc j)
    rw [comp_swap_involutive]; simp [HasPairedRatios]
  have hj : j = j' := by
    have hA := hMemLine.1
    fin_cases j <;> fin_cases j' <;> simp [swapOneSucc, Equiv.swap_apply_def] at hA ⊢ <;> exact hZetaNe3 hA
  subst hj
  have hA := hMemLine.1
  have hB := hSecondPointMem.2
  simp only [comp_swap_involutive] at hA hB
  simp at hA hB
  simp [hA, hB]

theorem special_eighth_power_relations [CharZero k] {δ β γ : k} (hδ : δ ^ 2 = -2) (hβ : β ^ 8 = 4) (hγ : γ ^ 8 = 4)
    {y : Fin 4 → k} (hy : SatisfiesOcticQuadrics δ β γ y) (h0 : y 0 = 0) :
    y 2 ^ 8 = y 3 ^ 8 ∧ y 1 ^ 8 = -2 * y 3 ^ 8 := by
  obtain ⟨e1, e2⟩ := hy
  simp only [smul_eq_mul, h0] at e1 e2
  have h2 : δ * y 2 ^ 2 = -(β ^ 2 * y 3 ^ 2) := by linear_combination e2
  have h1 : γ ^ 2 * y 1 ^ 2 = -(δ * β * (y 2 * y 3)) := by linear_combination -e1
  have hDeltaFour : δ ^ 4 = 4 := by linear_combination (δ ^ 2 - 2) * hδ
  have f1 : γ ^ 8 * y 1 ^ 8 = δ ^ 4 * β ^ 4 * y 2 ^ 4 * y 3 ^ 4 := by
    have := congrArg (· ^ 4) h1; linear_combination this
  have f2 : δ ^ 2 * y 2 ^ 4 = β ^ 4 * y 3 ^ 4 := by
    have := congrArg (· ^ 2) h2; linear_combination this
  have hDeltaPowEq : δ ^ 4 * y 2 ^ 8 = β ^ 8 * y 3 ^ 8 := by
    have := congrArg (· ^ 4) h2; linear_combination this
  have g1 : 4 * y 1 ^ 8 = 4 * (β ^ 4 * y 2 ^ 4 * y 3 ^ 4) := by
    linear_combination f1 - y 1 ^ 8 * hγ + β ^ 4 * y 2 ^ 4 * y 3 ^ 4 * hDeltaFour
  have g2 : β ^ 4 * y 2 ^ 4 = -2 * y 3 ^ 4 := by
    linear_combination (-1 / 2 : k) * (β ^ 4 * f2 - β ^ 4 * y 2 ^ 4 * hδ + y 3 ^ 4 * hβ)
  constructor
  · linear_combination (1 / 4 : k) * (hDeltaPowEq - y 2 ^ 8 * hDeltaFour + y 3 ^ 8 * hβ)
  · linear_combination (1 / 4 : k) * g1 + y 3 ^ 4 * g2

theorem specialFamilySet_injOn [CharZero k] [IsAlgClosed k] :
    Set.InjOn (specialFamilySet (k := k)) (Set.univ ×ˢ ({z : k | z ^ 2 = -2} ×ˢ ({z : k | z ^ 8 = 4} ×ˢ
      {z : k | z ^ 8 = 4}))) := by
  rintro ⟨j, δ, β, γ⟩ ⟨-, hδ, hβ, hγ⟩ ⟨j', δ', β', γ'⟩ ⟨-, hDeltaPrime, hβ', hγ'⟩ h
  simp only [Set.mem_ofPred_eq] at hδ hβ hγ hDeltaPrime hβ' hγ'
  have hDeltaNe26 : δ ≠ 0 := by rintro rfl; norm_num at hδ
  have hBetaNe : β ≠ 0 := by rintro rfl; norm_num at hβ
  have hGammaNe17 : γ ≠ 0 := by rintro rfl; norm_num at hγ
  have hDeltaPrimeNe : δ' ≠ 0 := by rintro rfl; norm_num at hDeltaPrime
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (-β ^ 2 / δ) two_pos
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-(δ * β * r) / γ ^ 2) two_pos
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (γ ^ 2 / δ) two_pos
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (δ * γ * t / β ^ 2) two_pos
  have a2 : δ * r ^ 2 + β ^ 2 = 0 := by rw [hr]; field_simp; ring
  have a1 : -(γ ^ 2 * s ^ 2) = δ * β * r := by rw [hs]; field_simp
  have hQuadT : δ * t ^ 2 - γ ^ 2 = 0 := by rw [ht]; field_simp; ring
  have hQuadU : β ^ 2 * u ^ 2 = δ * γ * t := by rw [hu]; field_simp
  have hFirstQuadrics : SatisfiesOcticQuadrics δ β γ ![0, s, r, 1] := by
    constructor
    · simp; linear_combination a1
    · simp; linear_combination a2
  have hPointOnCurve : SatisfiesOcticQuadrics δ β γ ![t, 1, 0, u] := by
    constructor
    · simp; linear_combination hQuadT
    · simp; linear_combination hQuadU
  have hREighth : r ^ 8 = 1 := by
    have := (special_eighth_power_relations hδ hβ hγ hFirstQuadrics rfl).1; simpa using this
  have hSEighth : s ^ 8 = -2 := by
    have := (special_eighth_power_relations hδ hβ hγ hFirstQuadrics rfl).2; simpa using this
  have mem : ∀ y : Fin 4 → k, SatisfiesOcticQuadrics δ β γ y → y ∘ swapOneSucc j ∈ specialFamilySet (j', δ', β', γ') := by
    intro y hy
    rw [← h]; show SatisfiesOcticQuadrics δ β γ ((y ∘ swapOneSucc j) ∘ swapOneSucc j)
    rwa [comp_swap_involutive]
  have hj : j = j' := by
    have hA := special_eighth_power_relations hDeltaPrime hβ' hγ' (mem _ hFirstQuadrics) (by fin_cases j <;> rfl)
    fin_cases j <;> fin_cases j' <;> simp [swapOneSucc, Equiv.swap_apply_def, hREighth, hSEighth] at hA ⊢ <;>
      norm_num at hA
  subst hj
  have hFirstPointMem := mem _ hFirstQuadrics
  have hPhiMem := mem _ hPointOnCurve
  simp only [specialFamilySet, Set.mem_ofPred_eq, comp_swap_involutive] at hFirstPointMem hPhiMem
  obtain ⟨a1Prime, a2'⟩ := hFirstPointMem
  obtain ⟨hQuadTPrime, hQuadUPrime⟩ := hPhiMem
  simp at a1Prime a2' hQuadTPrime hQuadUPrime
  have hr0 : r ≠ 0 := by rintro rfl; apply hBetaNe; simpa using a2
  have htNe : t ≠ 0 := by rintro rfl; apply hGammaNe17; simpa using hQuadT
  have hBetaDeltaCross : β ^ 2 * δ' = β' ^ 2 * δ := by linear_combination δ' * a2 - δ * a2'
  have gg : γ ^ 2 * δ' = γ' ^ 2 * δ := by linear_combination -δ' * hQuadT + δ * hQuadTPrime
  have hDeltaSqDiff : (δ' - δ) * (δ' + δ) = 0 := by linear_combination hDeltaPrime - hδ
  rcases mul_eq_zero.1 hDeltaSqDiff with hd | hd
  · have hd : δ' = δ := by linear_combination hd
    subst hd
    have hBetaSq4 : β' ^ 2 = β ^ 2 := mul_right_cancel₀ hDeltaPrimeNe (by linear_combination -hBetaDeltaCross)
    have hGammaSq2 : γ' ^ 2 = γ ^ 2 := mul_right_cancel₀ hDeltaPrimeNe (by linear_combination -gg)
    have e1 : δ' * r * (β - β') = 0 := by linear_combination -a1 + a1Prime + s ^ 2 * hGammaSq2
    have e2 : δ' * t * (γ - γ') = 0 := by linear_combination -hQuadU + hQuadUPrime - u ^ 2 * hBetaSq4
    simp only [mul_eq_zero, hDeltaPrimeNe, hr0, htNe, false_or, sub_eq_zero] at e1 e2
    rw [e1, e2]
  · have hd : δ' = -δ := by linear_combination hd
    subst hd
    have hBetaSq4 : β' ^ 2 = -β ^ 2 := mul_right_cancel₀ hDeltaNe26 (by linear_combination -hBetaDeltaCross)
    have hGammaSq2 : γ' ^ 2 = -γ ^ 2 := mul_right_cancel₀ hDeltaNe26 (by linear_combination -gg)
    have e1 : δ * r * (β - β') = 0 := by linear_combination -a1 - a1Prime - s ^ 2 * hGammaSq2
    simp only [mul_eq_zero, hDeltaNe26, hr0, false_or, sub_eq_zero] at e1
    subst e1
    exact absurd (by linear_combination (1 / 2 : k) * hBetaSq4 : β ^ 2 = 0) (pow_ne_zero 2 hBetaNe)

theorem lineFamily_disjoint_special [CharZero k] : Disjoint (pairedPowerCones k 8) (octicQuadricCones k) := by
  rw [Set.disjoint_left]
  rintro C ⟨j, ζ, η, hζ, hη, rfl⟩ ⟨j', δ, β, γ, hδ, hβ, hγ, hC⟩
  have hZetaNe3 : ζ ≠ 0 := by rintro rfl; norm_num at hζ
  have hDeltaNe26 : δ ≠ 0 := by rintro rfl; norm_num at hδ
  have hGammaNe17 : γ ≠ 0 := by rintro rfl; norm_num at hγ
  have hMemLine : (![ζ, 1, 0, 0] ∘ swapOneSucc j) ∈ {x : Fin 4 → k | SatisfiesOcticQuadrics δ β γ (x ∘ swapOneSucc j')} := by
    rw [← hC]; show HasPairedRatios ζ η ((![ζ, 1, 0, 0] ∘ swapOneSucc j) ∘ swapOneSucc j)
    rw [comp_swap_involutive]; simp [HasPairedRatios]
  obtain ⟨e1, e2⟩ := hMemLine
  fin_cases j <;> fin_cases j' <;> simp [swapOneSucc, Equiv.swap_apply_def] at e1 e2 <;>
    simp_all

end closing_condition_holds

open closing_condition_holds in
theorem closing_condition_holds : CountingAndHeightBounds := by
  intro k _ _ _
  refine ⟨fun N hN => ?_, ?_, lineFamily_disjoint_special⟩
  · rw [lineFamily_eq_image, (lineFamilySet_injOn hN).ncard_image, Set.ncard_prod, Set.ncard_prod,
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin,
      ncard_roots_eq hN (neg_ne_zero.2 one_ne_zero)]
    ring
  · rw [specialFamily_eq_image, specialFamilySet_injOn.ncard_image, Set.ncard_prod, Set.ncard_prod,
      Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin,
      ncard_roots_eq two_pos (by norm_num), ncard_roots_eq (by norm_num) (by norm_num)]
    norm_num

end ArithmeticCore.PlaneOctic2
