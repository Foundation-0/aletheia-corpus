import AbcConjecture.NumberFields.Calculus.LocalAlgebraStatements
import AbcConjecture.NumberFields.Calculus.SubmodulePowerConstants
import AbcConjecture.Foundations.WittJets.WittPolynomials.PowerLocus.MonomialFactors

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.BlockC
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial
open AbcFoundations.WittJets (LatticeWord relativeFinrank)

namespace Claim

section Deg
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ} {ω : L → ℝ} {x y : ℝ}
  {S S' S'' Z : Submodule K (O K dep)}

theorem weightedDegreeLE_mono (h : x ≤ y) : weightedDegreeLE p dep K ω x ≤ weightedDegreeLE p dep K ω y :=
  fun _ hQ => mem_dLe.2 fun a ha => (mem_dLe.1 hQ a ha).trans h
theorem weightedDegreeLE_mul_le : weightedDegreeLE p dep K ω x * weightedDegreeLE p dep K ω y ≤ weightedDegreeLE p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ h _ h' => dLe_mul h h'
theorem pow_le_weightedDegreeLE (h : S ≤ weightedDegreeLE p dep K ω x) (b : ℕ) : S ^ b ≤ weightedDegreeLE p dep K ω (b * x) := by
  induction b with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using dLe_pow (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
  | succ b ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h).trans weightedDegreeLE_mul_le
theorem pow_le_weightedDegreeGE (h : S ≤ weightedDegreeGE p dep K ω x) (b : ℕ) : S ^ b ≤ weightedDegreeGE p dep K ω (b * x) := by
  induction b with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using dGe_pow (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
  | succ b ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h).trans (Submodule.mul_le.2 fun _ h _ h' => dGe_mul h h')

theorem piece (e f : ℕ) : (S * weightedDegreeLE p dep K ω x) ^ e * weightedDegreeLE p dep K ω y ^ f ≤ S ^ e * weightedDegreeLE p dep K ω (e * x + f * y) := by
  rw [mul_pow, mul_assoc]
  exact mul_le_mul' le_rfl ((mul_le_mul' (pow_le_weightedDegreeLE le_rfl e) (pow_le_weightedDegreeLE le_rfl f)).trans weightedDegreeLE_mul_le)

theorem expand {E b c : ℕ} (h : S ≤ weightedDegreeLE p dep K ω y) (h' : S' ≤ weightedDegreeLE p dep K ω y) (h'' : S'' ≤ weightedDegreeLE p dep K ω y)
    (z₁ : S ^ E * weightedDegreeLE p dep K ω (E * x + (b + c : ℕ) * (y + x)) ≤ Z)
    (z₂ : S' ^ b * weightedDegreeLE p dep K ω (b * x + (E + c : ℕ) * (y + x)) ≤ Z)
    (z₃ : S'' ^ c * weightedDegreeLE p dep K ω (c * x + (E + b : ℕ) * (y + x)) ≤ Z) :
    ((S ⊔ S' ⊔ S'') * weightedDegreeLE p dep K ω x) ^ (E + b + c) ≤ Z := by
  have w : ∀ {T : Submodule K (O K dep)}, T ≤ weightedDegreeLE p dep K ω y → T * weightedDegreeLE p dep K ω x ≤ weightedDegreeLE p dep K ω (y + x) :=
    fun hT => (mul_le_mul' hT le_rfl).trans weightedDegreeLE_mul_le
  rw [Submodule.sup_mul, Submodule.sup_mul]
  refine (sup_pow_le (sup_le (w h) (w h')) (w h'') _ _).trans (sup_le ?_ ((piece _ _).trans z₃))
  refine (mul_le_mul' (sup_pow_le (w h) (w h') _ _) le_rfl).trans ?_
  rw [Submodule.sup_mul, mul_assoc, mul_assoc, ← pow_add, ← pow_add]
  exact sup_le ((piece _ _).trans z₁) ((piece _ _).trans z₂)
end Deg

section Null
variable {ι κ φ : Type} {p : ℕ} [Fact p.Prime] {n k : ℕ}
  {r : Pt p κ (O (JetTheory.Kb p) fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ}
  {U : ℕ → φ → O (JetTheory.Kb p) fun _ : ι => n}

theorem null_succ (j : ℕ) : null p _ n k r τ γ U (j + 1) = null p _ n k r τ γ U j ⊔ newS p n k r τ γ U j := rfl
theorem newS_le (j : ℕ) : newS p n k r τ γ U j ≤ weightedDegreeLE p _ _ 1 k := inf_le_left.trans inf_le_left
theorem null_le (j : ℕ) : null p _ n k r τ γ U j ≤ weightedDegreeLE p _ _ 1 k := by
  induction j with
  | zero => exact bot_le
  | succ j ih => rw [null_succ]; exact sup_le ih (newS_le j)

theorem null_pow (m : ℕ → ℕ) {Z : Submodule (JetTheory.Kb p) (O (JetTheory.Kb p) fun _ : ι => n)} (i : ℕ) (y : ℝ)
    (h : ∀ j < i, newS p n k r τ γ U j ^ m j *
      weightedDegreeLE p _ _ 1 ((1 + ∑ a ∈ Finset.range i, m a : ℕ) * (k : ℝ) + y) ≤ Z) :
    null p _ n k r τ γ U i ^ (1 + ∑ a ∈ Finset.range i, m a) * weightedDegreeLE p _ _ 1 y ≤ Z := by
  induction i generalizing y with
  | zero =>
    rw [Finset.sum_range_zero, add_zero, pow_one]
    exact (Submodule.bot_mul _).le.trans bot_le
  | succ i ih =>
    rw [Finset.sum_range_succ, ← add_assoc] at h ⊢
    rw [null_succ]
    refine (mul_le_mul' (sup_pow_le (null_le i) (newS_le i) _ _) le_rfl).trans ?_
    rw [Submodule.sup_mul, mul_assoc, mul_assoc]
    refine sup_le ?_ ?_
    · refine (mul_le_mul' le_rfl ((mul_le_mul' (pow_le_weightedDegreeLE le_rfl _) le_rfl).trans weightedDegreeLE_mul_le)).trans (ih _ fun j hj => ?_)
      refine le_trans (mul_le_mul' le_rfl (weightedDegreeLE_mono (le_of_eq ?_))) (h j (by omega))
      push_cast
      ring
    · refine le_trans (mul_le_mul' le_rfl (((mul_le_mul' (pow_le_weightedDegreeLE le_rfl _) le_rfl).trans weightedDegreeLE_mul_le).trans
        (weightedDegreeLE_mono ?_))) (h i (by omega))
      have : (0 : ℝ) ≤ m i * k := by positivity
      push_cast
      linarith
end Null

section Words
variable {L V : Type} [Fintype L] [DecidableEq L] (p : ℕ) [Fact p.Prime] (dep : L → ℕ) (N : ℝ) (y : V → L → ℤ)

def AA (w : LatticeWord (Letter L V)) : Submodule (JetTheory.Kb p) (O (JetTheory.Kb p) dep) :=
  (WordSpace₂ p dep N y w).map (PolynomialsDegreeLT p dep (JetTheory.Kb p) N).subtype
variable {p dep N y}
theorem mem_wordSubmodule_iff {w : LatticeWord (Letter L V)} {Q : O (JetTheory.Kb p) dep} : Q ∈ AA p dep N y w ↔
    ∃ h : Q ∈ PolynomialsDegreeLT p dep (JetTheory.Kb p) N, (⟨Q, h⟩ : PolynomialsDegreeLT p dep (JetTheory.Kb p) N) ∈ WordSpace₂ p dep N y w :=
  ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨Q, h⟩, hx, rfl⟩⟩
theorem wordSubmodule_inf_eq_sup (w w' : LatticeWord (Letter L V)) : AA p dep N y (w ⊓ w') = AA p dep N y w ⊔ AA p dep N y w' :=
  Submodule.map_sup _ _ _
theorem mem_wordSubmodule_sups {w : LatticeWord (Letter L V)} {l : List (LatticeWord (Letter L V))} {Q : O (JetTheory.Kb p) dep}
    (h : Q ∈ AA p dep N y w) (hl : ∀ x ∈ l, Q ∈ AA p dep N y x) : Q ∈ AA p dep N y (.sups w l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := mem_wordSubmodule_iff.1 (hl x List.mem_cons_self)
    obtain ⟨h0, h3⟩ := mem_wordSubmodule_iff.1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact mem_wordSubmodule_iff.2 ⟨h1, h2, h3⟩
end Words

section Tpl
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem emb_iff {Q : O (JetTheory.Kb p) fun _ : ι => n} {x : ℝ} :
    emb (κ := κ) (φ := φ) (s := s) p n Q ∈ weightedDegreeLE p (templateDepth ι κ φ n s) _ 1 x ↔ Q ∈ weightedDegreeLE p _ _ 1 x := by
  classical
  have h : ∀ l : ι, (fun _ : ι => n) l = templateDepth ι κ φ n s (Sum.inl l) := fun _ => rfl
  refine ⟨fun hQ => mem_dLe.2 fun a ha => ?_, fun hQ => PowerLocus.rename_dLe h (ω := 1) hQ⟩
  have inj : Function.Injective (mainTowerVarEmbedding (ι := ι) (κ := κ) (φ := φ) (s := s) n) := fun v w e => by
    have e' := congrArg Subtype.val e
    have e1 : (Sum.inl v.1.1 : TemplateTower ι κ φ s) = Sum.inl w.1.1 := congrArg Prod.fst e'
    have e2 : (mainTowerVarEmbedding (κ := κ) (φ := φ) (s := s) n v).1.2 = (mainTowerVarEmbedding (κ := κ) (φ := φ) (s := s) n w).1.2 :=
      congrArg Prod.snd e'
    exact Subtype.ext (Prod.ext (Sum.inl.inj e1) e2)
  have := mem_dLe.1 hQ (Finsupp.mapDomain (mainTowerVarEmbedding n) a) (by
    rw [emb, support_rename_of_injective inj]
    exact Finset.mem_image_of_mem _ ha)
  exact (PowerLocus.deg_mapDomain h 1 a).symm.trans_le this

theorem indicator_stageTowers_mono {i j : Fin s} (h : j ≤ i) (l : TemplateTower ι κ φ s) : towerIndicator (StageTowers κ j) l ≤ towerIndicator (StageTowers κ i) l := by
  have sub : l ∈ StageTowers (ι := ι) (φ := φ) κ j → l ∈ StageTowers (ι := ι) (φ := φ) κ i := by
    simp only [StageTowers, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases l with l | l | l | ⟨a, l⟩ | l
    exacts [id, id, id, fun h' => h'.trans h, id]
  unfold towerIndicator
  split_ifs with h1 h2
  exacts [le_rfl, absurd (sub h1) h2, zero_le_one, le_rfl]

theorem stageWord_le_partialMeetWord {N : ℝ} {y : TemplatePoint ι s (bT ι n s k) → TemplateTower ι κ φ s → ℤ} (x : Idx ι φ s k) (j : Fin s) {i : ℕ}
    (h : (j : ℕ) < i) : AA p (templateDepth ι κ φ n s) N y (Kw κ n x j) ≤ AA p (templateDepth ι κ φ n s) N y (partialMeetWord κ n x i) := by
  induction i, h using Nat.le_induction with
  | base =>
    rw [partialMeetWord, dif_pos j.2, wordSubmodule_inf_eq_sup]
    exact le_sup_right
  | succ i _ ih =>
    rw [partialMeetWord]
    split_ifs
    · rw [wordSubmodule_inf_eq_sup]
      exact le_sup_of_le_left ih
    · exact ih
end Tpl

end Claim
end AbcNumberFields.BlockC
