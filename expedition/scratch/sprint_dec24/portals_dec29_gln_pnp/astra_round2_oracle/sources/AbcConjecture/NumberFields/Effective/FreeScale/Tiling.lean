module

public import AbcConjecture.Foundations.Heights.LiftSum.OneIndex
public import AbcConjecture.Foundations.WittJets.ExactJets.Existence.IntervalTiling
public import AbcConjecture.NumberFields.Effective.LiftsAtScale

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AbcNumberFields.E.FreeScale
open AbcFoundations AbcFoundations.Heights AbcFoundations.Heights.LiftSum HCone

abbrev eta (t : ℝ) : ℝ := t⁻¹ ^ 2
theorem eta_mem {t : ℝ} (h : 3 ≤ t) : 0 < eta t ∧ eta t < 1 / 4 := by
  refine ⟨by positivity, ?_⟩
  rw [eta, inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]
  nlinarith
abbrev lamOf (b : ℕ) (t : ℝ) : ℕ := ⌈t ^ b⌉₊
theorem le_lamOf {b : ℕ} {t : ℝ} : t ^ b ≤ lamOf b t := Nat.le_ceil _
abbrev JetFam (A : Arith) (n : ℕ) (J t : ℝ) (Λ : Finset ℝ) : Type 1 :=
  ∀ p : Nat.Primes, J ^ 10 ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ 10 → JetTheory.Jets (p := p) (A.res p) n (eta t) Λ

variable {A : Arith} (d : Degree A) {n : ℕ} {J t : ℝ} {Λ : Finset ℝ} (𝒥 : JetFam A n J t Λ)

open Classical in
def IsLift (C : ℕ) (l : Λ) (j : Fin n) (z : ℝ) (L : NameSampleSpace → ℤ) (y : A.M.F) (bad : Finset ℕ) : Prop :=
  A.Fin' y ∧ y.mean = 0 ∧ y.step (t + 2) = ⊥ ∧ y.step (-(t + 2)) = ⊤ ∧
    d.D y ≤ (1 + 3 / √t) * (j + 1) * JetTheory.lo (eta t) l * JetTheory.wd (eta t) * z + t ^ C ∧
    (bad.card : ℝ) ≤ t⁻¹ ^ 5 * primes J ∧
    ∀ (p : Nat.Primes) h h', p.1 ∉ bad → ∀ (E : NameSampleSpace → ZMod ((p : ℕ) ^ n)) (I : Finset Name), Unif E →
      Var.IsVariableOn (Setoid.ker E) I → Var.IsVariableOn (Setoid.ker L) I → JetTheory.nameCountingProb I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
      dist (A.reduceFiltration p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
        2 * t⁻¹ ^ 5

abbrev kap (t : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, JetTheory.lo (eta t) l ^ 2 * JetTheory.wd (eta t)
abbrev kap₁ (t : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, JetTheory.lo (eta t) l * JetTheory.wd (eta t)

structure Tiled (b C : ℕ) (J t : ℝ) (Λ : Finset ℝ) (ζ : ∀ P : Nat.Primes, Comb (p := P) (A.res P) n) : Prop where
  large : 3 ≤ t
  mem : ∀ l ∈ Λ, 0 < l ∧ JetTheory.hi (eta t) l ≤ t ^ b
  card : (Λ.card : ℝ) ≤ 2 * t ^ 2
  jets : ∃ 𝒥 : JetFam A n J t Λ, (∀ P h h', (𝒥 P h h').CurveNorms ∧ @ζ P = @tile _ _ _ _ _ _ _ (𝒥 P h h')) ∧
    ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : NameSampleSpace → ℤ), C * t ≤ z → z ≤ 2 * J → JetTheory.HasSize J z L →
      ∃ y bad, IsLift d 𝒥 C l j z L y bad

structure IsSumLift (c : ℝ) (b C : ℕ) (J t κ : ℝ) (ζ : ∀ P : Nat.Primes, Comb (p := P) (A.res P) n) (j : Fin n) (z : ℝ)
    (L : NameSampleSpace → ℤ) (y : A.M.F) (bad : Finset ℕ) (err : Nat.Primes → ℝ) : Prop where
  mean : |y.mean| ≤ 4 * t ^ 2
  err_nonneg : ∀ P, 0 ≤ err P
  height : ∀ T : Finset Nat.Primes, d.D y + ∑ P ∈ T, err P * Real.log P ≤
    (1 + 3 / √t) * (j + 1) * κ * z +
      2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2)
  bad_le : (bad.card : ℝ) ≤ 2 * t⁻¹ ^ 3 * primes J
  red : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 → P.1 ∉ bad →
    ∀ E : Unit → NameSampleSpace → ZMod ((P : ℕ) ^ n), (Unif fun ω α => E α ω) →
    (pr fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4 → dist (A.reduceFiltration P y) (ζ P E (Pi.single ((), j) 1)) ≤
      2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √(8 * t ^ (b + 5) * err P))

variable {d 𝒥} {C : ℕ} {l : Λ} {j : Fin n} {z : ℝ} {L : NameSampleSpace → ℤ} {y : A.M.F} {bad : Finset ℕ}

theorem IsLift.within (h : IsLift d 𝒥 C l j z L y bad) : y.Within (t + 2) :=
  ⟨fun _ ha => top_le_iff.1 (h.2.2.2.1.ge.trans (y.anti ha)),
    fun _ ha => le_bot_iff.1 ((y.anti ha.le).trans h.2.2.1.le)⟩

open Classical in
theorem IsLift.red (h : IsLift d 𝒥 C l j z L y bad) (hL : Loc L) {P : Nat.Primes} (h₁ h₂) (hP : P.1 ∉ bad)
    {E : Unit → NameSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : Unif fun ω α => E α ω)
    (hat : (pr fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4) :
    dist (A.reduceFiltration P y) ((𝒥 P h₁ h₂).comb E fun q => if q.2 = (l, j) then 1 else 0) ≤ 2 * t⁻¹ ^ 5 := by
  have hE' : Unif (E ()) := (JetTheory.unif_pi_iff.1 hE).1 ()
  obtain ⟨I, hI⟩ := hE'.1.pair hL
  have dE : DependsOn (E ()) (I : Set Name) := fun _ _ e => congrArg Prod.fst (hI e)
  have dL : DependsOn L (I : Set Name) := fun _ _ e => congrArg Prod.snd (hI e)
  have dep : DependsOn (fun ω => E () ω ≠ L ω) (I : Set Name) := fun _ _ e => by simp only [dE e, dL e]
  refine h.2.2.2.2.2.2 P h₁ h₂ hP (E ()) I hE' (JetTheory.dependsOn_iff_on.1 dE) (JetTheory.dependsOn_iff_on.1 dL) ?_
  rw [← JetTheory.prob_eq_probOn dep]
  exact (ShearDivision.residue_prob_mono fun ω hω => ⟨(), hω⟩).trans hat

theorem Tiled.exists_isSumLift {c : ℝ} (hA : d.HeightLaws c) {b : ℕ} {ζ} (h : Tiled d b C J t Λ ζ) (j : Fin n)
    (hz : C * t ≤ z) (hz' : z ≤ 2 * J) (size : JetTheory.HasSize J z L) : ∃ y bad err,
      (A.Fin' y ∧ HarderNarasimhan.IsIntegerLabel y ⌊t ^ (b + 5)⌋₊) ∧ IsSumLift d c b C J t (kap t Λ) ζ j z L y bad err := by
  classical
  obtain ⟨ht, mem, card, 𝒥, hζ, h⟩ := h
  obtain ⟨hη, hη'⟩ := eta_mem ht
  have hΛ : ∀ l ∈ Λ, 0 ≤ JetTheory.lo (eta t) l ∧ JetTheory.lo (eta t) l ≤ t ^ b := fun l hl =>
    ⟨mul_nonneg (mem l hl).1.le (by linarith),
      le_trans (mul_le_mul_of_nonneg_left (by linarith) (mem l hl).1.le) (mem l hl).2⟩
  have hL := size.loc
  choose y₀ bad₀ lift using fun l => h l j z L hz hz' size
  choose y₁ fin lab ht₁ near using fun l : Λ =>
    exists_round_smul d (lift l).1 (lift l).within (JetTheory.lo (eta t) l).toNNReal
  have coe : ∀ l : Λ, ((JetTheory.lo (eta t) l).toNNReal : ℝ) = JetTheory.lo (eta t) l := fun l => Real.coe_toNNReal _ (hΛ l l.2).1
  simp only [coe] at lab ht₁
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
    have one : ∀ l : Λ, d.D (y₁ l) - (1 + 3 / √t) * (j + 1) * (JetTheory.lo (eta t) l ^ 2 * JetTheory.wd (eta t)) * z ≤
        t ^ b * t ^ C := fun l => by
      linarith [ht₁ l, mul_le_mul_of_nonneg_left (lift l).2.2.2.2.1 (hΛ l l.2).1,
        mul_le_mul_of_nonneg_right (hΛ l l.2).2 (pow_pos t₀ C).le]
    have all := terms (by positivity) one
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_coe_sort Λ fun l => JetTheory.lo (eta t) l ^ 2 * JetTheory.wd (eta t)] at all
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
      (fun l => (JetTheory.lo (eta t) l).toNNReal • fun q => if q.2 = (l, j) then (1 : ℝ≥0) else 0) zero
      fun u v => (𝒥 P h₁ h₂).comb_add E u v hE
    have one : ∀ l : Λ, dist (A.reduceFiltration P (y₁ l)) ((𝒥 P h₁ h₂).comb E
        ((JetTheory.lo (eta t) l).toNNReal • fun q => if q.2 = (l, j) then (1 : ℝ≥0) else 0)) ≤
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

open AbcFoundations.WittJets AbcFoundations.WittJets.ExactSetup in
theorem exists_tiled_beside {b : ℕ} {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hb : 3 ≤ b) (ht : 3 ≤ t)
    (small : 3 * eta t < 1 - θ) (range : t ^ b ≤ J) (hJ : 2 ≤ J)
    (jets : AbcNumberFields.LiftsT.LiftsAt d (fun p _ _ _ 𝒥 => HasExact (p := p) 𝒥) n 10 2 b C J t) :
    ∃ ζ ζ' : ∀ P : Nat.Primes, Comb (p := P) (A.res P) n, Tiled d b C J t (windows θ (eta t) (t ^ b)) ζ ∧
      ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        Beside (eta t) (windows θ (eta t) (t ^ b)) (lamOf b t) (ζ' P) (ζ P) := by
  classical
  obtain ⟨hη, hη'⟩ := eta_mem ht
  have hL : 0 < t ^ b := by positivity
  have mem := windows_mem h0 h1 hη hη' hL
  have pos : ∀ l ∈ windows θ (eta t) (t ^ b), 0 < l := fun l hl => (half_pos hL).trans_le (mem l hl).1
  obtain ⟨𝒥, hKN, lifts⟩ := jets (windows θ (eta t) (t ^ b)) (fun l hl => ⟨(mem l hl).1,
    le_trans (le_mul_of_one_le_right (pos l hl).le (by linarith)) (mem l hl).2⟩) (windows_disjoint h0 hη hη' hL)
  have low : 27 ≤ t ^ b :=
    le_trans (by norm_num) ((pow_le_pow_left₀ (by norm_num) ht 3).trans (pow_le_pow_right₀ (by linarith) hb))
  have high : 2 * t ^ b ≤ J ^ 10 := by
    nlinarith [pow_le_pow_right₀ (by linarith : 1 ≤ J) (by norm_num : 2 ≤ 10)]
  choose ζ' beside using fun (P : Nat.Primes) (h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10) =>
    exists_beside (hKN P h.1 h.2).2 hη.le (windows_nonempty h0 h1 hη hη' hL small)
      (windows_subset h0 h1 hη hη' low (high.trans h.1)) (windows_card_wd h0 h1 hη hη') (lam := (lamOf b t))
      fun l hl => (mem l hl).2.trans le_lamOf
  refine ⟨fun P => if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then tile (𝒥 P h.1 h.2) else fun _ _ => 0,
    fun P => if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then ζ' P h else fun _ _ => 0,
    ⟨ht, fun l hl => ⟨pos l hl, (mem l hl).2⟩, (windows_card h0 h1 hη hη').trans_eq ?_, 𝒥,
      fun P h h' => ⟨(hKN P h h').1, ?_⟩, lifts⟩, fun P h h' => ?_⟩
  · rw [eta, inv_pow, div_inv_eq_mul]
  · funext σ _
    exact dite_eq_left ⟨h, h'⟩
  · refine (beside P ⟨h, h'⟩).congr ?_ ?_ <;> funext σ _ <;> exact dite_eq_left ⟨h, h'⟩

end AbcNumberFields.E.FreeScale
