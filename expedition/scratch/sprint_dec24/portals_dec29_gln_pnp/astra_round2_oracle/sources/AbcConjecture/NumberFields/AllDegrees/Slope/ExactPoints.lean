import AbcConjecture.NumberFields.AllDegrees.SingleScale.Implications
import AbcConjecture.Foundations.Preliminaries.Probability.NormalMoments
import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationOperations

open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.ExactPointLaws
open AbcFoundations AbcFoundations.Heights HCone
open AbcNumberFields.E.Scale (Sep)

theorem mean_eq_zero {L : Type} [RkLat L] {y : Fil L} (h : WittJets.Normal y) : y.mean = 0 := by
  rw [Fil.mean, h]
  exact integral_id_gaussianReal

theorem excess_sq_le {A : ℝ} (hA : 0 < A) (t : ℝ) : max (|t| - A) 0 ^ 2 ≤ t ^ 4 / A ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  have e : t ^ 4 = |t| ^ 2 * |t| ^ 2 := by rw [sq_abs]; ring
  rcases le_total (|t| - A) 0 with h | h
  · rw [max_eq_right h]
    have : (0 : ℝ) ≤ t ^ 4 := by positivity
    nlinarith
  · rw [max_eq_left h, e]
    have h₁ : (|t| - A) ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ h (by linarith) 2
    have h₂ : A ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ hA.le (by linarith) 2
    exact mul_le_mul h₁ h₂ (by positivity) (by positivity)

theorem dist_clip_le {L : Type} [RkLat L] {y : Fil L} (h : WittJets.Normal y) {A : ℝ≥0} (hA : 0 < A) :
    dist (y.clip A) y ≤ 2 * nrm y ^ 2 / A := by
  have hA' : (0 : ℝ) < A := hA
  have sq := Fil.dist_clip_sq A y
  rw [show y.law = _ from h, WittJets.Gauss.gaussianReal_sq (nrm y),
    integral_map (by fun_prop) (by fun_prop)] at sq
  have bound : ∫ z, max (|nrm y * z| - A) 0 ^ 2 ∂gaussianReal 0 1 ≤ ∫ z, nrm y ^ 4 / A ^ 2 * z ^ 4 ∂gaussianReal 0 1 :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => by positivity)
      ((integrable_pow_normal 4).const_mul _) (Filter.Eventually.of_forall fun z => by
        have := excess_sq_le hA' (nrm y * z)
        calc _ ≤ _ := this
          _ = _ := by ring)
  have four : ∫ z, z ^ 4 ∂gaussianReal 0 1 = 3 := by
    have := integral_even_pow_normal 2
    norm_num [Nat.doubleFactorial] at this
    exact this
  rw [integral_const_mul, four] at bound
  rw [dist_comm]
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  rw [sq]
  calc _ ≤ nrm y ^ 4 / A ^ 2 * 3 := bound
    _ ≤ 4 * nrm y ^ 4 / A ^ 2 := by
      have : 0 ≤ nrm y ^ 4 := by positivity
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = (2 * nrm y ^ 2 / A) ^ 2 := by ring


theorem linearIndependent_update_add {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
    [DecidableEq ι] {v : ι → V} (hv : LinearIndependent K v) {i j : ι} (hij : i ≠ j) (c : K) :
    LinearIndependent K (Function.update v i (v i + c • v j)) := by
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro g hg
  have sum : ∀ u : ι → K, ∑ k, u k • Function.update v i (v i + c • v j) k = ∑ k, u k • v k + (u i * c) • v j := by
    intro u
    have : ∀ k, u k • Function.update v i (v i + c • v j) k = u k • v k + if k = i then (u i * c) • v j else 0 := by
      intro k
      by_cases hk : k = i
      · subst hk
        simp [smul_add, mul_smul]
      · simp [hk]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [sum] at hg
  have hg' : ∑ k, ((g + Pi.single j (g i * c) : ι → K)) k • v k = 0 := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact hg
  have hi := hv _ hg' i
  simp only [Pi.add_apply, Pi.single_apply, hij, ite_false, add_zero] at hi
  intro k
  have hk := hv _ hg' k
  by_cases hkj : k = j
  · subst hkj
    simpa [hi] using hk
  · simpa [Pi.single_apply, hkj] using hk

theorem isFrame_updateRow {p : ℕ} [Fact p.Prime] {𝒜 σ : Type} [Fintype σ] [DecidableEq σ]
    {M : Matrix σ 𝒜 (Witt p)} (h : IsFrame M) {α γ : σ} (hne : α ≠ γ) (χ : Witt p) :
    IsFrame (M.updateRow α (M α + χ • M γ)) := by
  unfold IsFrame at h ⊢
  have e : (fun a l => ((M.updateRow α (M α + χ • M γ)) a l).coeff 0) =
      Function.update (fun a l => (M a l).coeff 0) α
        ((fun l => (M α l).coeff 0) + χ.coeff 0 • fun l => (M γ l).coeff 0) := by
    funext a l
    by_cases ha : a = α
    · subst ha
      simp [Matrix.updateRow_apply, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
    · simp [Matrix.updateRow_apply, ha]
  rw [e]
  exact linearIndependent_update_add h hne _

theorem shearO_bot {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] {top bot : B → σ} (hs : Sep top bot)
    (c : B → R) (w : σ → 𝒜 → R) (b : B) : shearO top bot c w (bot b) = w (bot b) := by
  funext l
  simp [shearO, hs.2]

theorem shearO_insert {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] [DecidableEq B]
    {top bot : B → σ} (hs : Sep top bot) (c : B → R) (w : σ → 𝒜 → R) {b : B} {s : Finset B} (hb : b ∉ s) :
    shearO top bot (fun β => if β ∈ insert b s then c β else 0) w =
      Function.update (shearO top bot (fun β => if β ∈ s then c β else 0) w) (top b)
        (shearO top bot (fun β => if β ∈ s then c β else 0) w (top b) + c b • w (bot b)) := by
  funext α l
  by_cases hα : α = top b
  · subst hα
    simp [shearO, hs.1.eq_iff, hb]
  · rw [Function.update_of_ne hα]
    simp only [shearO]
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases hβ : top β = α
    · have : β ≠ b := fun e => hα (e ▸ hβ.symm)
      simp [hβ, this]
    · simp [hβ]

section Gram
variable {A : Host} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem gam_symm (S : Window A n) (a b : σ × Fin n → ℝ) : Gam S a b = Gam S b a := by
  unfold Gam
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have : gram σ n S.κ y x = gram σ n S.κ x y := by
    unfold gram
    by_cases h : y.1 = x.1
    · simp [h, min_comm]
    · simp [h, Ne.symm h]
  rw [this]
  ring

theorem gam_sub (S : Window A n) (a b : σ × Fin n → ℝ) :
    Gam S (fun x => a x - b x) (fun x => a x - b x) = Gam S a a + Gam S b b - 2 * Gam S a b := by
  have h : Gam S (fun x => a x - b x) (fun x => a x - b x) = Gam S a a - Gam S a b - Gam S b a + Gam S b b := by
    simp only [Gam, sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [h, gam_symm S b a]
  ring

end Gram

theorem _root_.AbcNumberFields.DegreeFree.Layer.exactPointLawsOf_holds : ExactPointLawsOf₂ := by
  intro A n S P 𝒜 σ _ _ _ _ w E hP hw hU
  have C := (S.cont P hP).jets
  have hip : ∀ a b, ip (S.pt w a P E) (S.pt w b P E) = Gam S (fun x => (a x : ℝ)) fun x => (b x : ℝ) :=
    fun a b => C.gram E _ a b hU hw
  have hn : ∀ a, nrm (S.pt w a P E) = gd S a 0 := by
    intro a
    have h0 : (fun x => (a x : ℝ) - ((0 : σ × Fin n → ℝ≥0) x : ℝ)) = fun x => (a x : ℝ) := by
      funext x
      simp
    rw [gd, h0, ← hip, coneInner_self, Real.sqrt_sq (nrm_nonneg _)]
  have hnormal : ∀ a, WittJets.Normal (S.pt w a P E) := fun a => C.normal E _ a hU hw
  refine ⟨fun a b => ⟨?_, hn a, mean_eq_zero (hnormal a), hip a b⟩, ?_, ?_, ?_, ?_⟩
  · rw [gd, gam_sub, ← hip, ← hip, ← hip, coneInner_self, coneInner_self, ← dist_sq_eq, Real.sqrt_sq dist_nonneg]
  · intro a h hh
    rw [Window.pt, C.frameRuleEquivariant E _ a h hU hw]
    congr 1
    funext α
    exact hh α
  · intro τ _ f a b hf hab hzero
    refine ⟨hw.comp f hf, ?_⟩
    have e := C.sub E _ ⟨f, hf⟩ a hU hw hzero
    rw [Window.pt, Window.pt, e]
    congr 1
    funext q
    exact hab q.1 q.2
  · intro B _ top bot c hs
    classical
    have key : ∀ s : Finset B, FrameAt P (shearO top bot (fun β => if β ∈ s then c β else 0) w) ∧
        ∀ a : σ × Fin n → ℝ≥0, (∀ β, c β = 0 ∨ ∀ l, lev (fun j => a (top β, j)) l ≤ lev (fun j => a (bot β, j)) l) →
          S.pt (shearO top bot (fun β => if β ∈ s then c β else 0) w) a P E = S.pt w a P E := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have e : shearO top bot (fun β => if β ∈ (∅ : Finset B) then c β else 0) w = w := by
          funext α l
          simp [shearO]
        rw [e]
        exact ⟨hw, fun _ _ => rfl⟩
      | insert b s hb ih =>
        obtain ⟨frame, pts⟩ := ih
        set w₀ := shearO top bot (fun β => if β ∈ s then c β else 0) w with hw₀
        have hne : top b ≠ bot b := hs.2 b b
        have mat : (Matrix.of fun α l => P.2 (shearO top bot (fun β => if β ∈ insert b s then c β else 0) w α l)) =
            (Matrix.of fun α l => P.2 (w₀ α l)).updateRow (top b)
              ((Matrix.of fun α l => P.2 (w₀ α l)) (top b) +
                (((P.1 : ℕ) : Witt P.1) ^ 0 * P.2 (c b)) • (Matrix.of fun α l => P.2 (w₀ α l)) (bot b)) := by
          rw [shearO_insert hs c w hb]
          ext α l
          by_cases hα : α = top b
          · subst hα
            simp [Matrix.updateRow_apply, hw₀, shearO_bot hs]
          · simp [Matrix.updateRow_apply, hα, hw₀]
        refine ⟨?_, fun a cond => ?_⟩
        · unfold FrameAt
          rw [mat]
          exact isFrame_updateRow frame hne _
        · rw [← pts a cond, Window.pt, Window.pt, mat]
          rcases cond b with h0 | hl
          · simp [h0]
          · exact C.shear E _ a (top b) (bot b) 0 _ hne hU frame fun m => by simpa using hl m
    have e : shearO top bot (fun β => if β ∈ (Finset.univ : Finset B) then c β else 0) w = shearO top bot c w := by
      simp
    rw [← e]
    exact key Finset.univ
  · intro a x hx
    rw [← hn a]
    exact dist_clip_le (hnormal a) hx

end AbcNumberFields.DegreeFree.Layer.ExactPointLaws
