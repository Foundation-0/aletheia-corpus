import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Homogeneous.VanishingTransfer.MembershipStatement
import AbcConjecture.NumberFields.Effective.Homogenization.KillTransfer
import AbcConjecture.NumberFields.Calculus.SubmoduleDegrees

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Homog
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial BlockC BlockC.Claim
open AbcNumberFields.E.Homog (Tw' tT qT homogenizationDegree kap kH tau' gam' omH HomogenizeAtWeight homogenisingSubst HomLaws PhiLaws StageDegree LargeWeight tFrobeniusPower null_mono)

section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ}

private theorem mem_dLe_of_le_add {ω ω₁ ω₂ : L → ℝ} {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ l, ω l ≤ x * ω₁ l + y * ω₂ l) {P : O K dep} (h₁ : P ∈ weightedDegreeLE p dep K ω₁ a) (h₂ : P ∈ weightedDegreeLE p dep K ω₂ b) :
    P ∈ weightedDegreeLE p dep K ω (x * a + y * b) := mem_dLe.2 fun m hm => by
  have e : ∀ m : Mon dep, deg p (fun l => x * ω₁ l + y * ω₂ l) m = x * deg p ω₁ m + y * deg p ω₂ m := fun m => by
    induction m using Finsupp.induction_linear with
    | zero => simp [deg]
    | add a b ha hb => rw [deg_add, deg_add, deg_add, ha, hb]; ring
    | single v c => simp only [deg, Finsupp.weight_single, nsmul_eq_mul]; ring
  refine (deg_mono h m).trans ((e m).le.trans (add_le_add ?_ ?_))
  · exact mul_le_mul_of_nonneg_left (mem_dLe.1 h₁ m hm) hx
  · exact mul_le_mul_of_nonneg_left (mem_dLe.1 h₂ m hm) hy

private theorem one_mem_dLe_of_nonneg {ω : L → ℝ} {x : ℝ} (hx : 0 ≤ x) : (1 : O K dep) ∈ weightedDegreeLE p dep K ω x := by
  refine weightedDegreeLE_mono hx ?_
  simpa using dLe_pow (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
end Degrees

private theorem relationDegree_add_le {n k : ℕ} (hk : 1 ≤ k) {γ : ℕ → ℝ} {j : ℕ} (h : γ j ≤ (k : ℝ) ^ 2 / 4) :
    StageDegree n k γ j + ((n + 1) * k ^ 2 * k + n * k) ≤ LargeWeight n k := by
  have h1 : ⌈(homogenizationDegree n k : ℝ) * γ j⌉₊ ≤ (n + 1) * k ^ 4 := Nat.ceil_le.2 (by
    refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans (le_of_eq ?_)
    rw [homogenizationDegree]
    push_cast
    ring)
  have pw : ∀ a ≤ 5, (n + 1) * k ^ a ≤ (n + 1) * k ^ 5 := fun a ha =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
  have h2 := pw 4 (by norm_num)
  have h3 := pw 3 (by norm_num)
  have h4 := pw 1 (by norm_num)
  have e : LargeWeight n k = 12 * ((n + 1) * k ^ 5) := by rw [LargeWeight, homogenizationDegree]; ring
  have e3 : (n + 1) * k ^ 2 * k = (n + 1) * k ^ 3 := by ring
  have e1 : (n + 1) * k ^ 1 = n * k + k := by ring
  rw [StageDegree, e, e3]
  omega

theorem claimOfW : ClaimOfW := by
  intro hH hΦ hR hP hB hN ι κ _ _ n s k hn c4 _ τ γ u g p _ ρ E hτ hγ hρ
  have hk : 1 ≤ k := by omega
  have hp : ((p : ℝ) ^ (n - 1)) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  obtain ⟨nτ, nγ, nE⟩ := hN ι n s k τ γ g hn c4 hτ hγ
  have law := hH ι Unit n s k hn τ p (JetTheory.Kb p)
  have phi := hΦ ι Unit n s k hn τ p (JetTheory.Kb p)
  have rel := hR ι κ n s k hn c4 τ u p ρ E hτ hρ
  have plc := hP ι κ n s k hn c4 τ u g p ρ E hτ
  have bet := fun j : Fin s => hB ι κ n s k hn hk τ u p ρ E j
  have nE' : 4 * (LargeWeight n k : ℝ) + 2 * k ≤ kH k := by exact_mod_cast nE
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have E0 : (0 : ℝ) ≤ LargeWeight n k := Nat.cast_nonneg _
  generalize homogenisingSubst (s := s) (φ := Unit) p (JetTheory.Kb p) n k τ = Φ at phi rel plc ⊢
  have mul : ∀ {a b : ℕ} {F G : O (JetTheory.Kb p) fun _ : Tw' ι Unit s => n}, F ∈ weightedDegreeLE p _ _ (omH n k τ) a →
      G ∈ weightedDegreeLE p _ _ (omH n k τ) b → HomogenizeAtWeight p _ n k hn τ (a + b) (F * G) = HomogenizeAtWeight p _ n k hn τ a F * HomogenizeAtWeight p _ n k hn τ b G := by
    intro a b F G hF hG
    rw [HomogenizeAtWeight, mul_add]
    exact (law _ _ F G).1 (((law 0 0 F F).2.2.2.2.2.2.2.1 a).1 hF) (((law 0 0 G G).2.2.2.2.2.2.2.1 b).1 hG)
  have dg : ∀ (a : ℕ) {d : ℝ} {F : O (JetTheory.Kb p) fun _ : Tw' ι Unit s => n}, F ∈ weightedDegreeLE p _ _ 1 d →
      HomogenizeAtWeight p _ n k hn τ a F ∈ weightedDegreeLE p _ _ 1 (d + a) := by
    intro a d F hF
    have := (law (p ^ (n - 1) * a) 0 F F).2.2.2.2.2.1 d hF
    rwa [Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _ hp] at this
  have cof : ∀ A ∈ weightedDegreeLE p (fun _ : ι => n) (JetTheory.Kb p) 1 k,
      Φ A ∈ weightedDegreeLE p _ _ (omH n k τ) ((n + 1) * k ^ 2 * k + n * k : ℕ) ∧ Φ A ∈ weightedDegreeLE p _ _ 1 (n * k) := fun A hA => by
    have h2 := (phi A).2.2.1 _ _ hA (mem_dLe_of_le_add (x := ((n + 1) * k ^ 2 : ℕ)) (Nat.cast_nonneg _) le_rfl
      (fun l => by rw [Pi.one_apply, mul_one, zero_mul, add_zero]; exact Nat.cast_le.2 (nτ l).2) hA hA)
    refine ⟨weightedDegreeLE_mono ?_ h2.1, h2.2⟩
    push_cast
    linarith
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi P hPn
  obtain ⟨d1, d2, d3⟩ := nγ i hi
  have d2' : (n : ℝ) * k + StageDegree n k γ i ≤ LargeWeight n k := by exact_mod_cast d2
  have wt : Φ P ∈ weightedDegreeLE p _ _ (omH n k τ) (StageDegree n k γ i) := by
    refine weightedDegreeLE_mono ?_ ((phi P).2.2.1 _ _ hPn.1.1 (mem_dLe_of_le_add (Nat.cast_nonneg (homogenizationDegree n k)) zero_le_one
      (fun l => by rw [Pi.one_apply, mul_one]; exact (nτ l).1) hPn.1.2 hPn.1.1)).1
    linarith
  have dP := weightedDegreeLE_mono d2' (dg (StageDegree n k γ i) (cof P hPn.1.1).2)
  refine ⟨wt, ?_⟩
  rw [null_succ]
  refine Submodule.mem_sup_right ⟨⟨weightedDegreeLE_mono (by linarith) dP, ?_⟩, (Submodule.mem_iInf _).2 fun f => ?_⟩
  · have h2 : HomogenizeAtWeight p _ n k hn τ (StageDegree n k γ i) (Φ P) ∈ weightedDegreeLE p _ _ (omH n k τ) (StageDegree n k γ i) :=
      ((law 0 0 _ 0).2.2.2.2.2.2.2.1 _).2 fun a ha => le_of_eq
        ((law _ 0 (Φ P) 0).2.2.2.2.1 (((law 0 0 _ 0).2.2.2.2.2.2.2.1 _).1 wt) ha)
    have h3 := (law (p ^ (n - 1) * StageDegree n k γ i) 0 (Φ P) 0).2.2.2.2.2.2.1 0 (phi P).2.1
    have t0 : 0 ≤ AbcNumberFields.E.Homog.homogenisingTowerWeight n k := by unfold AbcNumberFields.E.Homog.homogenisingTowerWeight AbcNumberFields.E.Homog.homogenisationEta; positivity
    refine weightedDegreeLE_mono (by linarith) (mem_dLe_of_le_add (y := ∑ l, |homogenisedWeights (s := s) n k τ u l|) t0
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun l => ?_) h2 h3)
    have h4 := (le_abs_self _).trans (Finset.single_le_sum (f := fun l => |homogenisedWeights (s := s) n k τ u l|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ l))
    rcases l with l | l | l
    · exact le_of_eq (by simp only [homogenisedWeights, tau', omH, AbcNumberFields.E.Homog.placeTowerIndicator]; ring)
    · exact le_of_eq (by simp only [homogenisedWeights, tau', omH, AbcNumberFields.E.Homog.placeTowerIndicator]; ring)
    · simpa only [omH, AbcNumberFields.E.Homog.placeTowerIndicator, mul_zero, mul_one, zero_add] using h4
  obtain ⟨S, hS⟩ : ∃ S, S = Submodule.span _ {placeVec p n (placeTower (ι := ι) s) g i f} ⊔
    null₀ p (JetTheory.Kb p) n (kH k) (relVec p n (relH n k τ E ρ u)) ⊔ null p (JetTheory.Kb p) n (kH k)
      (relVec p n (relH n k τ E ρ u)) (homogenisedWeights n k τ u) (gam' k γ) (placeVec p n (placeTower s) g) i := ⟨_, rfl⟩
  have s1 : Submodule.span _ {placeVec p n (placeTower (ι := ι) s) g i f} ⊔
    null₀ p (JetTheory.Kb p) n (kH k) (relVec p n (relH n k τ E ρ u)) ≤ S := hS ▸ le_sup_left
  have s2 : null p (JetTheory.Kb p) n (kH k) (relVec p n (relH n k τ E ρ u)) (homogenisedWeights n k τ u) (gam' k γ)
    (placeVec p n (placeTower s) g) i ≤ S := hS ▸ le_sup_right
  rw [← hS]
  obtain ⟨Z, hZ⟩ : ∃ Z : Submodule (JetTheory.Kb p) (O (JetTheory.Kb p) fun _ : ι => n),
      ∀ X, X ∈ Z ↔ HomogenizeAtWeight p _ n k hn τ (LargeWeight n k) (Φ X) ∈ S * weightedDegreeLE p _ _ 1 (2 * (LargeWeight n k : ℝ)) :=
    ⟨(S * weightedDegreeLE p _ _ 1 (2 * (LargeWeight n k : ℝ))).comap (({
      toFun := HomogenizeAtWeight p _ n k hn τ (LargeWeight n k)
      map_add' := fun F G => (law _ 0 F G).2.2.1
      map_smul' := fun c F => (law _ 0 F F).2.2.2.1 c } : _ →ₗ[JetTheory.Kb p] _) ∘ₗ Φ.toLinearMap), fun _ => Iff.rfl⟩
  have gk : g i ≤ k := (hγ i hi).1
  have old : ∀ j ≤ i, null p _ n k (relVec p n ρ) τ γ (placeVec p n u g) j * weightedDegreeLE p _ _ 1 k ≤ Z := by
    intro j hj
    induction j with
    | zero => exact (Submodule.bot_mul _).le.trans bot_le
    | succ j ihj =>
      rw [null_succ, Submodule.sup_mul]
      refine sup_le (ihj (by omega)) (Submodule.mul_le.2 fun Q hQ A hA => (hZ _).2 ?_)
      obtain ⟨w, hw⟩ := ih j hj (by omega) Q hQ
      have room := relationDegree_add_le (n := n) hk (hγ j (by omega)).2.2
      obtain ⟨b, hb⟩ : ∃ b, LargeWeight n k = StageDegree n k γ j + b := Nat.exists_eq_add_of_le (by omega)
      have hb' : (n : ℝ) * k + b ≤ 2 * LargeWeight n k := by exact_mod_cast (show n * k + b ≤ 2 * LargeWeight n k by omega)
      have e := mul w (weightedDegreeLE_mono (Nat.cast_le.2 (show _ ≤ b by omega)) (cof A hA).1)
      rw [← hb] at e
      rw [map_mul, e]
      exact Submodule.mul_mem_mul (s2 (null_mono p _ n _ _ _ _ _ hj hw)) (weightedDegreeLE_mono hb' (dg b (cof A hA).2))
  have big : P ∈ Z := by
    refine (?_ : _ ≤ Z) ((Submodule.mem_iInf _).1 hPn.2 f)
    rw [Submodule.sup_mul, Submodule.sup_mul]
    refine sup_le (sup_le ?_ ?_) (old i le_rfl) <;> refine Submodule.mul_le.2 fun c hc A hA => ?_
    · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hc
      rw [smul_mul_assoc]
      exact Z.smul_mem t ((hZ _).2 (mul_le_mul' s1 le_rfl (plc i hi gk A hA).2))
    · exact (hZ _).2 (mul_le_mul' (le_sup_right.trans s1) le_rfl (rel c hc A hA).2)
  obtain ⟨a, ha⟩ : ∃ a, LargeWeight n k = StageDegree n k γ i + a := Nat.exists_eq_add_of_le (by omega)
  have ha' : (a : ℝ) ≤ LargeWeight n k := Nat.cast_le.2 (by omega)
  have gk' : (g i : ℝ) ≤ k := Nat.cast_le.2 gk
  have e := mul wt (one_mem_dLe_of_nonneg (Nat.cast_nonneg a))
  have e1 : HomogenizeAtWeight (ι := ι) (φ := Unit) (s := s) p (JetTheory.Kb p) n k hn τ a 1 = tFrobeniusPower p _ n hn ^ a := by
    rw [tFrobeniusPower, ← pow_mul]
    exact (law 0 _ 0 0).2.1
  rw [← ha, mul_one, e1] at e
  rw [hZ, e] at big
  obtain ⟨α, β, γ', hα, hβ, hγ', hone⟩ := (bet ⟨i, hi⟩).2 a (g i)
  have eU : placeVec p n (placeTower (ι := ι) s) g i f = bar p _ _ (X (qT ⟨i, hi⟩ () 0)) ^ g i := by
    simp only [placeVec, placeTower, AbcNumberFields.E.Homog.pl', hi, dite_true]
  rw [← eU] at hone
  have hb := (bet ⟨i, hi⟩).1
  generalize HomogenizeAtWeight p (JetTheory.Kb p) n k hn τ (StageDegree n k γ i) (Φ P) = T at big dP ⊢
  rw [← mul_one T, hone, mul_add, mul_add, ← mul_assoc, mul_left_comm T, mul_left_comm T]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · have := Submodule.mul_mem_mul big hα
    rw [mul_assoc S] at this
    exact mul_le_mul' le_rfl (weightedDegreeLE_mul_le.trans (weightedDegreeLE_mono (by linarith))) this
  · exact Submodule.mul_mem_mul (s1 (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
      (weightedDegreeLE_mono (by linarith) (dLe_mul dP hβ))
  · exact Submodule.mul_mem_mul (s1 (Submodule.mem_sup_right hb)) (weightedDegreeLE_mono (by linarith) (dLe_mul dP hγ'))

end AbcNumberFields.DegreeFree.Homog
