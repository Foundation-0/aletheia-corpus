module

public import AbcConjecture.Foundations.Heights.Transfer.ZetaCone
public import AbcConjecture.Foundations.JetTheory.Jets
public import AbcConjecture.Foundations.JetTheory.Lifts.Variables
public import AbcConjecture.Foundations.Heights.ShearDivision.Residues
public import AbcConjecture.Foundations.Heights.LiftSum.Rounding
import AbcConjecture.Foundations.Heights.ProductLaws.BoxLaw

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights.LiftSum
open HCone

theorem loc_sized (z : ℝ) : Loc (JetTheory.sized z 0) := ⟨_, JetTheory.dependsOn_sized z 0⟩

theorem totalVariation_sized_boxLaw_nonpos {z : ℝ} (hz : 0 ≤ z) : tv (UniformNameMeasure.map (JetTheory.sized z 0)) (boxLaw z) ≤ 0 := by
  classical
  obtain ⟨I, hI, h⟩ := JetTheory.hasSize_sized (J := 0) le_rfl hz 0
  refine ciSup_le fun S => ?_
  have dep : DependsOn (fun ω => JetTheory.sized z 0 ω ∈ S) (I : Set Name) := fun ω ω' e => by
    simp only [JetTheory.dependsOn_iff_on.2 hI e]
  have card : ((ProductLaws.box z).card : ℝ) = 2 * ⌊Real.exp z⌋ + 1 := by
    have := Int.card_Icc_of_le (a := -⌊Real.exp z⌋) (b := ⌊Real.exp z⌋)
      (by linarith [Int.floor_nonneg.2 (Real.exp_pos z).le])
    rw [ProductLaws.box, ← Int.cast_natCast, this]
    push_cast
    ring
  have inter : (ProductLaws.box z : Set ℤ) ∩ S = ((ProductLaws.box z).filter (· ∈ S) : Finset ℤ) := by
    ext x
    simp
  rw [map_measureReal_apply (loc_measurable (loc_sized z)) MeasurableSet.of_discrete, ProductLaws.boxLaw_eq,
    uniformOn_real (Finset.finite_toSet _), inter, Set.ncard_coe_finset, Set.ncard_coe_finset, card]
  have := h S
  rw [← JetTheory.prob_eq_probOn dep] at this
  simpa [pr, ProductLaws.box, Set.preimage] using this

theorem exists_hat_sized (z : ℝ) (q : ℕ) [NeZero q] : ∃ E : Unit → NameSampleSpace → ZMod q, (Unif fun ω α => E α ω) ∧
    (0 ≤ z → (pr fun ω => ∃ α, E α ω ≠ (JetTheory.sized z 0 ω : ZMod q)) ≤ 2 * q / Real.exp z) := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have := resLaw_prob (u := q) (by exact_mod_cast hq)
  obtain ⟨E, hE, h⟩ := ShearDivision.exists_hat_index (q := q) (Z := fun _ : Unit => JetTheory.sized z 0) fun _ => loc_sized z
  refine ⟨E, hE, fun hz => h.trans ?_⟩
  rw [ShearDivision.totalVariation_pi_unit (Z := fun ω => JetTheory.sized z 0 ω % (q : ℤ)) ((loc_sized z).comp (· % (q : ℤ)))]
  refine (totalVariation_triangle _ ((boxLaw z).map (· % (q : ℤ))) _).trans ?_
  linarith [ShearDivision.totalVariation_comp_le (loc_sized z) (· % (q : ℤ)) (boxLaw z), totalVariation_sized_boxLaw_nonpos hz, totalVariation_boxLaw_emod_le z hq]

abbrev eta (J : ℝ) : ℝ := (Real.log J)⁻¹ ^ 2
theorem eta_mem {J : ℝ} (h : 3 ≤ Real.log J) : 0 < eta J ∧ eta J < 1 / 4 := by
  refine ⟨by positivity, ?_⟩
  rw [eta, inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]
  nlinarith
abbrev primes (J : ℝ) : ℕ := ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime).card
abbrev JetFam (A : Arith) (n : ℕ) (J : ℝ) (Λ : Finset ℝ) : Type 1 :=
  ∀ p : Nat.Primes, J ^ 10 ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ 10 → JetTheory.Jets (p := p) (A.res p) n (eta J) Λ

variable {A : Arith} (d : Degree A) {n : ℕ} {J : ℝ} {Λ : Finset ℝ} (𝒥 : JetFam A n J Λ)

open Classical in
def IsLift (C : ℕ) (l : Λ) (j : Fin n) (z : ℝ) (L : NameSampleSpace → ℤ) (y : A.M.F) (bad : Finset ℕ) : Prop :=
  A.Fin' y ∧ y.mean = 0 ∧ y.step (Real.log J + 2) = ⊥ ∧ y.step (-(Real.log J + 2)) = ⊤ ∧
    d.D y ≤ (1 + 3 / √(Real.log J)) * (j + 1) * JetTheory.lo (eta J) l * JetTheory.wd (eta J) * z + Real.log J ^ C ∧
    (bad.card : ℝ) ≤ (Real.log J)⁻¹ ^ 5 * primes J ∧
    ∀ (p : Nat.Primes) h h', p.1 ∉ bad → ∀ (E : NameSampleSpace → ZMod ((p : ℕ) ^ n)) (I : Finset Name), Unif E →
      Var.IsVariableOn (Setoid.ker E) I → Var.IsVariableOn (Setoid.ker L) I → JetTheory.nameCountingProb I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
      dist (A.reduceFiltration p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
        2 * (Real.log J)⁻¹ ^ 5

abbrev kap (J : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, JetTheory.lo (eta J) l ^ 2 * JetTheory.wd (eta J)
abbrev kap₁ (J : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, JetTheory.lo (eta J) l * JetTheory.wd (eta J)

structure Tiled (b C : ℕ) (J : ℝ) (Λ : Finset ℝ) (ζ : ∀ P : Nat.Primes, Comb (p := P) (A.res P) n) : Prop where
  large : 3 ≤ Real.log J
  mem : ∀ l ∈ Λ, 0 < l ∧ JetTheory.hi (eta J) l ≤ Real.log J ^ b
  card : (Λ.card : ℝ) ≤ 2 * Real.log J ^ 2
  jets : ∃ 𝒥 : JetFam A n J Λ, (∀ P h h', (𝒥 P h h').CurveNorms ∧ @ζ P = @tile _ _ _ _ _ _ _ (𝒥 P h h')) ∧
    ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : NameSampleSpace → ℤ), C * Real.log J ≤ z → z ≤ 2 * J → JetTheory.HasSize J z L →
      ∃ y bad, IsLift d 𝒥 C l j z L y bad

structure IsSumLift (c : ℝ) (b C : ℕ) (J κ : ℝ) (ζ : ∀ P : Nat.Primes, Comb (p := P) (A.res P) n) (j : Fin n) (z : ℝ)
    (L : NameSampleSpace → ℤ) (y : A.M.F) (bad : Finset ℕ) (err : Nat.Primes → ℝ) : Prop where
  mean : |y.mean| ≤ 4 * Real.log J ^ 2
  err_nonneg : ∀ P, 0 ≤ err P
  height : ∀ T : Finset Nat.Primes, d.D y + ∑ P ∈ T, err P * Real.log P ≤
    (1 + 3 / √(Real.log J)) * (j + 1) * κ * z +
      2 * Real.log J ^ 2 * (Real.log J ^ b * Real.log J ^ C + 2 * c * (Real.log J ^ (b + 5)) ^ 2)
  bad_le : (bad.card : ℝ) ≤ 2 * (Real.log J)⁻¹ ^ 3 * primes J
  red : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 → P.1 ∉ bad →
    ∀ E : Unit → NameSampleSpace → ZMod ((P : ℕ) ^ n), (Unif fun ω α => E α ω) →
    (pr fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4 → dist (A.reduceFiltration P y) (ζ P E (Pi.single ((), j) 1)) ≤
      2 * Real.log J ^ 2 * (2 + Real.log J ^ b * (2 * (Real.log J)⁻¹ ^ 5) + √(8 * Real.log J ^ (b + 5) * err P))

variable {d 𝒥} {C : ℕ} {l : Λ} {j : Fin n} {z : ℝ} {L : NameSampleSpace → ℤ} {y : A.M.F} {bad : Finset ℕ}

theorem IsLift.within (h : IsLift d 𝒥 C l j z L y bad) : y.Within (Real.log J + 2) :=
  ⟨fun _ ha => top_le_iff.1 (h.2.2.2.1.ge.trans (y.anti ha)),
    fun _ ha => le_bot_iff.1 ((y.anti ha.le).trans h.2.2.1.le)⟩

open Classical in
theorem IsLift.red (h : IsLift d 𝒥 C l j z L y bad) (hL : Loc L) {P : Nat.Primes} (h₁ h₂) (hP : P.1 ∉ bad)
    {E : Unit → NameSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : Unif fun ω α => E α ω)
    (hat : (pr fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4) :
    dist (A.reduceFiltration P y) ((𝒥 P h₁ h₂).comb E fun q => if q.2 = (l, j) then 1 else 0) ≤ 2 * (Real.log J)⁻¹ ^ 5 := by
  have hE' : Unif (E ()) := (JetTheory.unif_pi_iff.1 hE).1 ()
  obtain ⟨I, hI⟩ := hE'.1.pair hL
  have dE : DependsOn (E ()) (I : Set Name) := fun _ _ e => congrArg Prod.fst (hI e)
  have dL : DependsOn L (I : Set Name) := fun _ _ e => congrArg Prod.snd (hI e)
  have dep : DependsOn (fun ω => E () ω ≠ L ω) (I : Set Name) := fun _ _ e => by simp only [dE e, dL e]
  refine h.2.2.2.2.2.2 P h₁ h₂ hP (E ()) I hE' (JetTheory.dependsOn_iff_on.1 dE) (JetTheory.dependsOn_iff_on.1 dL) ?_
  rw [← JetTheory.prob_eq_probOn dep]
  exact (ShearDivision.residue_prob_mono fun ω hω => ⟨(), hω⟩).trans hat

open Classical in
theorem weights_tile (η : ℝ) (j : Fin n) :
    (fun q : Unit × Λ × Fin n => (Pi.single ((), j) 1 : Unit × Fin n → ℝ≥0) (q.1, q.2.2) * (JetTheory.lo η q.2.1).toNNReal) =
      ∑ l : Λ, (JetTheory.lo η l).toNNReal • fun q : Unit × Λ × Fin n => if q.2 = (l, j) then (1 : ℝ≥0) else 0 := by
  funext ⟨u, l, j'⟩
  rw [Finset.sum_apply, Finset.sum_eq_single l (fun l' _ ne => by simp [ne.symm]) (by simp)]
  by_cases e : j' = j <;> simp [e]

theorem range_le {t : ℝ} (ht : 3 ≤ t) (b : ℕ) {N : ℕ} (hN : (N : ℝ) ≤ 2 * t ^ 2) :
    N * (⌈t ^ b * (t + 2)⌉₊ + 1) ≤ ⌊t ^ (b + 5)⌋₊ := by
  have u : 1 ≤ t ^ b := one_le_pow₀ (by linarith)
  have ceil := (Nat.ceil_lt_add_one (show 0 ≤ t ^ b * (t + 2) by positivity)).le
  have cube : 2 * (t + 4) ≤ t ^ 3 := by nlinarith [mul_le_mul ht ht (by norm_num) (by linarith)]
  refine Nat.le_floor ?_
  push_cast
  calc (N : ℝ) * (⌈t ^ b * (t + 2)⌉₊ + 1) ≤ 2 * t ^ 2 * (t ^ b * (t + 4)) := by
        gcongr
        linarith
    _ = t ^ b * t ^ 2 * (2 * (t + 4)) := by ring
    _ ≤ t ^ b * t ^ 2 * t ^ 3 := by gcongr
    _ = t ^ (b + 5) := by ring

theorem Tiled.exists_isSumLift {c : ℝ} (hA : d.HeightLaws c) {b : ℕ} {ζ} (h : Tiled d b C J Λ ζ) (j : Fin n)
    (hz : C * Real.log J ≤ z) (hz' : z ≤ 2 * J) (size : JetTheory.HasSize J z L) : ∃ y bad err,
      (A.Fin' y ∧ HarderNarasimhan.IsIntegerLabel y ⌊Real.log J ^ (b + 5)⌋₊) ∧ IsSumLift d c b C J (kap J Λ) ζ j z L y bad err := by
  classical
  obtain ⟨ht, mem, card, 𝒥, hζ, h⟩ := h
  obtain ⟨hη, hη'⟩ := eta_mem ht
  have hΛ : ∀ l ∈ Λ, 0 ≤ JetTheory.lo (eta J) l ∧ JetTheory.lo (eta J) l ≤ Real.log J ^ b := fun l hl =>
    ⟨mul_nonneg (mem l hl).1.le (by linarith),
      le_trans (mul_le_mul_of_nonneg_left (by linarith) (mem l hl).1.le) (mem l hl).2⟩
  have hL := size.loc
  choose y₀ bad₀ lift using fun l => h l j z L hz hz' size
  choose y₁ fin lab ht₁ near using fun l : Λ =>
    exists_round_smul d (lift l).1 (lift l).within (JetTheory.lo (eta J) l).toNNReal
  have coe : ∀ l : Λ, ((JetTheory.lo (eta J) l).toNNReal : ℝ) = JetTheory.lo (eta J) l := fun l => Real.coe_toNNReal _ (hΛ l l.2).1
  simp only [coe] at lab ht₁
  set t := Real.log J
  have t₀ : 0 < t := by linarith
  have cardΛ : ((Finset.univ : Finset Λ).card : ℝ) ≤ 2 * t ^ 2 := by simpa using card
  have terms : ∀ {f : Λ → ℝ} {m : ℝ}, 0 ≤ m → (∀ l, f l ≤ m) → ∑ l, f l ≤ 2 * t ^ 2 * m := fun hm hf =>
    (Finset.sum_le_card_nsmul _ _ _ fun l _ => hf l).trans
      ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right cardΛ hm))
  have range := range_le ht b cardΛ
  have floor : (⌊t ^ (b + 5)⌋₊ : ℝ) ≤ t ^ (b + 5) := Nat.floor_le (by positivity)
  obtain ⟨y, err, labY, sum⟩ := exists_isSum d y₁ hA (r := ⌈t ^ b * (t + 2)⌉₊ + 1)
    (Nat.le_floor (by exact_mod_cast one_le_pow₀ (by linarith : 1 ≤ t))) fin
    (fun l => (lab l).of_le (by gcongr; exact (hΛ l l.2).2)) Finset.univ range
  refine ⟨y, Finset.univ.biUnion bad₀, err, ⟨sum.fin, labY.of_le range⟩, ?_, sum.err_nonneg, fun T => ?_, ?_,
    fun P h₁ h₂ hP E hE hat => ?_⟩
  ·
    have one : ∀ l, |(y₁ l).mean| ≤ 2 := fun l => by
      have := (Fil.abs_mean_sub_le (TameOperations.mass_one A) _ _).trans (near l)
      rwa [Fil.mean_smul, (lift l).2.1, mul_zero, sub_zero] at this
    rw [sum.mean]
    linarith [Finset.abs_sum_le_sum_abs (fun l => (y₁ l).mean) Finset.univ, terms zero_le_two one]
  ·
    have one : ∀ l : Λ, d.D (y₁ l) - (1 + 3 / √t) * (j + 1) * (JetTheory.lo (eta J) l ^ 2 * JetTheory.wd (eta J)) * z ≤
        t ^ b * t ^ C := fun l => by
      linarith [ht₁ l, mul_le_mul_of_nonneg_left (lift l).2.2.2.2.1 (hΛ l l.2).1,
        mul_le_mul_of_nonneg_right (hΛ l l.2).2 (pow_pos t₀ C).le]
    have all := terms (by positivity) one
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_coe_sort Λ fun l => JetTheory.lo (eta J) l ^ 2 * JetTheory.wd (eta J)] at all
    have margin : (Finset.univ : Finset Λ).card * (2 * c * (⌊t ^ (b + 5)⌋₊ : ℝ) ^ 2) ≤
        2 * t ^ 2 * (2 * c * (t ^ (b + 5)) ^ 2) := by
      have := hA.nonneg
      gcongr
    linarith [sum.height T]
  ·
    have union : ((Finset.univ.biUnion bad₀).card : ℝ) ≤ ∑ l, ((bad₀ l).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine union.trans ((terms (by positivity) fun l => (lift l).2.2.2.2.2.1).trans_eq ?_)
    change 2 * t ^ 2 * (t⁻¹ ^ 5 * _) = 2 * t⁻¹ ^ 3 * _
    field_simp
  ·
    have zero : (𝒥 P h₁ h₂).comb E 0 = 0 := by simpa using (𝒥 P h₁ h₂).comb_smul E 0 0 hE
    have main := sum.red P ((𝒥 P h₁ h₂).comb E)
      (fun l => (JetTheory.lo (eta J) l).toNNReal • fun q => if q.2 = (l, j) then (1 : ℝ≥0) else 0) zero
      fun u v => (𝒥 P h₁ h₂).comb_add E u v hE
    have one : ∀ l : Λ, dist (A.reduceFiltration P (y₁ l)) ((𝒥 P h₁ h₂).comb E
        ((JetTheory.lo (eta J) l).toNNReal • fun q => if q.2 = (l, j) then (1 : ℝ≥0) else 0)) ≤
        2 + t ^ b * (2 * t⁻¹ ^ 5) := fun l => by
      have round := ((Arith.lipschitz_reduceFil P).dist_le_mul _ _).trans ((one_mul _).trans_le (near l))
      have red := (lift l).red hL h₁ h₂ (fun hb => hP (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, hb⟩)) hE hat
      rw [(𝒥 P h₁ h₂).comb_smul E _ _ hE]
      rw [Arith.reduceFil_smul] at round
      refine (dist_triangle _ _ _).trans (add_le_add round ?_)
      rw [HCone.dist_smul, coe]
      exact mul_le_mul (hΛ l l.2).2 red dist_nonneg (by positivity)
    have defect : (Finset.univ : Finset Λ).card * √(8 * (⌊t ^ (b + 5)⌋₊ : ℝ) * err P) ≤
        2 * t ^ 2 * √(8 * t ^ (b + 5) * err P) := by
      have := sum.err_nonneg P
      gcongr
    rw [(hζ P h₁ h₂).2, tile, weights_tile]
    linarith [terms (by positivity) one]

end AbcFoundations.Heights.LiftSum
