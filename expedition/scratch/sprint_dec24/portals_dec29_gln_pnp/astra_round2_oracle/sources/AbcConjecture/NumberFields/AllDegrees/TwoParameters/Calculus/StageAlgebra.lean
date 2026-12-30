import AbcConjecture.NumberFields.AllDegrees.TwoParameters.Calculus.Statement
import AbcConjecture.NumberFields.Calculus.SubmoduleDegrees

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.BlockC.Gridded.Over
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Calc BlockC.Claim
open AbcFoundations.WittJets (LatticeWord relativeFinrank)
variable [Size]

namespace AlgOfLeaves

theorem map_mem_of_monomial {K σ A : Type} [Field K] [CommRing A] [Algebra K A] (ψ : MvPolynomial σ K →ₐ[K] A)
    {Z : Submodule K A} {B : MvPolynomial σ K} (h : ∀ a ∈ B.support, ψ (monomial a 1) ∈ Z) : ψ B ∈ Z := by
  rw [B.as_sum, map_sum]
  refine Z.sum_mem fun a ha => ?_
  have e : (monomial a (B.coeff a) : MvPolynomial σ K) = B.coeff a • monomial a 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul]
  exact Z.smul_mem _ (h a ha)

section Words
variable {L V : Type} [Fintype L] [DecidableEq L] {p : ℕ} [Fact p.Prime] {dep : L → ℕ} {N : ℝ} {y : V → L → Witt p}

def wordSpace (p : ℕ) [Fact p.Prime] (dep : L → ℕ) (N : ℝ) (y : V → L → Witt p) (w : LatticeWord (Letter L V)) :
    Submodule (JetTheory.Kb p) (O (JetTheory.Kb p) dep) :=
  (aWord p dep N y w).map (PolynomialsDegreeLT p dep (JetTheory.Kb p) N).subtype

omit [Fintype L] in
theorem mem_wordSpace {w : LatticeWord (Letter L V)} {Q : O (JetTheory.Kb p) dep} :
    Q ∈ wordSpace p dep N y w ↔ InWord p dep N y w Q :=
  ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨Q, h⟩, hx, rfl⟩⟩

omit [Fintype L] in
theorem wordSpace_inf (w w' : LatticeWord (Letter L V)) :
    wordSpace p dep N y (w ⊓ w') = wordSpace p dep N y w ⊔ wordSpace p dep N y w' :=
  Submodule.map_sup _ _ _

omit [Fintype L] in
theorem mem_wordSpace_sups {w : LatticeWord (Letter L V)} {l : List (LatticeWord (Letter L V))} {Q : O (JetTheory.Kb p) dep}
    (h : Q ∈ wordSpace p dep N y w) (hl : ∀ x ∈ l, Q ∈ wordSpace p dep N y x) :
    Q ∈ wordSpace p dep N y (.sups w l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := mem_wordSpace.1 (hl x List.mem_cons_self)
    obtain ⟨h0, h3⟩ := mem_wordSpace.1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact mem_wordSpace.2 ⟨h1, h2, h3⟩
end Words

theorem wordSpace_stageWord_le_precedingWord {ι κ : Type} [Fintype ι] [Fintype κ] {n s k : ℕ} {p : ℕ} [Fact p.Prime] {N : ℝ}
    {y : TemplatePoint ι s (bT ι n s k) → TemplateTower ι κ Unit s → Witt p} (x : Idx ι Unit s k) (j : Fin s) {i : ℕ}
    (h : (j : ℕ) < i) :
    wordSpace p (templateDepth ι κ Unit n s) N y (Kw κ n x j) ≤ wordSpace p (templateDepth ι κ Unit n s) N y (prefixMeetWord κ n x i) := by
  induction i, h using Nat.le_induction with
  | base =>
    rw [prefixMeetWord]
    split_ifs with h'
    · rw [wordSpace_inf]
      exact le_sup_right
    · exact absurd j.2 h'
  | succ i _ ih =>
    rw [prefixMeetWord]
    split_ifs
    · rw [wordSpace_inf]
      exact le_sup_of_le_left ih
    · exact ih

end AlgOfLeaves

open AlgOfLeaves

theorem algOfLeaves : AlgOfLeaves := by
  intro hIL h9c h9d h9Y h9pi h9cp ι κ _ _ n s k c1 c2 c4 c5 hLg p _ z ρ pl g τ γ x N hA hρ _ hN _
  have c6 := hLg.le
  have hk : 1 ≤ k := by omega
  have c3 : Fintype.card Unit ≤ k := by simpa using hk
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hθ := th_pos (s := s) hk
  have hθN : 3 ≤ thC k s * N := hLg.theta.trans (mul_le_mul_of_nonneg_left hN hθ.le)
  have hN0 : 0 < N := (mul_pos_iff_of_pos_left hθ).1 (by linarith)
  have hq : qC k = k * k + k := by rw [qC]; ring
  have hkk : (k : ℝ) ≤ k * k := le_mul_of_one_le_left (by linarith) hk'
  obtain ⟨dU, dI⟩ := h9d ι κ n s k p ρ pl c4 hk hρ
  obtain ⟨r, hr⟩ : ∃ r : Pt p κ (O (JetTheory.Kb p) fun _ : ι => n), r = relPt p n ρ := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℕ → Unit → O (JetTheory.Kb p) fun _ : ι => n,
    U = fun j (_ : Unit) => bar p _ _ (X (pl j)) ^ g j := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y' : TemplatePoint ι s (bT ι n s k) → TemplateTower ι κ Unit s → Witt p,
    y' = pointVal (s := s) (k := k) n z ρ pl := ⟨_, rfl⟩
  have hY := h9Y hIL ι κ n s k c1 c2 c4 c5 c6 p z ρ pl N hρ
  have hπ := h9pi hIL ι κ n s k c1 c2 c4 c5 c6 p z ρ pl N
  have hcp := h9cp hIL ι κ n s k c1 c2 c4 c5 c6 p z ρ pl N
  have hcut := h9c ι κ Unit n s k c1 c2 c3 c4 c5 c6 (fun j _ => g j) τ γ x p N hA hN
  rw [← hr] at dI hY ⊢
  rw [← hy'] at hY hπ hcp ⊢
  rw [← hU]
  have hm : ∀ j, (mC k s (j + 1) N : ℝ) ≤ cC k s (j + 1) * N := fun j =>
    Nat.floor_le (mul_pos (cC_pos hk j) hN0).le
  have hprod : ∀ (j : ℕ) (P : Fin (mC k s (j + 1) N) → O (JetTheory.Kb p) fun _ : ι => n),
      (∀ a, P a ∈ newS p n k r τ γ U j) →
      ∏ a, emb (κ := κ) (φ := Unit) (s := s) p n (P a) ∈ weightedDegreeLE p (templateDepth ι κ Unit n s) _ 1 (N / 4) := fun j P hP => by
    rw [← map_prod, emb_iff]
    refine weightedDegreeLE_mono ?_ (pow_le_weightedDegreeLE (newS_le j) _ (prod_mem_pow hP))
    have h1 := mul_le_mul_of_nonneg_right (q_cC (s := s) hk (j + 1)) hN0.le
    have h2 := mul_le_mul (hm j) (show (k : ℝ) ≤ qC k by linarith) (by linarith) (mul_pos (cC_pos hk j) hN0).le
    linarith
  have hI : null₀ p (JetTheory.Kb p) n k r ≤ weightedDegreeLE p _ _ 1 (k * k) := by
    rintro _ ⟨B, hB, rfl⟩
    refine map_mem_of_monomial (ev (JetTheory.Kb p) (fun _ : κ => n) r) fun a ha => weightedDegreeLE_mono ?_ (emb_iff.1 (dI a))
    exact mul_le_mul_of_nonneg_left (mem_dLe.1 hB.2 a ha) (by linarith)
  suffices H : ∀ (j : ℕ) (i : Fin s), (i : ℕ) = j →
      ∀ P : Fin (mC k s (i + 1) N) → O (JetTheory.Kb p) fun _ : ι => n, (∀ a, P a ∈ newS p n k r τ γ U i) →
      ∀ R : O (JetTheory.Kb p) (templateDepth ι κ Unit n s), R ∈ weightedDegreeLE p _ _ (towerIndicator (StageTowers κ i)) (muC k s (i + 1) * N) →
        R ∈ weightedDegreeLE p _ _ 1 (nuC k s (i + 1) * N) →
        (∏ a, emb (κ := κ) (φ := Unit) (s := s) p n (P a)) * R ∈
          wordSpace p (templateDepth ι κ Unit n s) N y' (Kw κ n x i) from
    fun i P hP R h1 h2 => mem_wordSpace.1 (H _ i rfl P hP R h1 h2)
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro i hij P hP R hR1 hR2
  subst hij
  have hs : 0 < s := i.pos
  have ν1 := mul_le_mul_of_nonneg_right (nu_le hk hs (show (i : ℕ) + 1 ≤ s from i.2)) hN0.le
  have ν0 := mul_le_mul_of_nonneg_right (nu_le hk hs i.2.le) hN0.le
  have hqm : qC k * mC k s (i + 1) N + nuC k s (i + 1) * N ≤ nuC k s i * N := by
    have := mul_le_mul_of_nonneg_left (hm i) (qC_pos hk).le
    rw [nu_step i.2]
    linarith
  have hOT : (∏ a, emb (κ := κ) (φ := Unit) (s := s) p n (P a)) * R ∈ PolynomialsDegreeLT p (templateDepth ι κ Unit n s) (JetTheory.Kb p) N :=
    PowerLocus.dLt_of_dLe (dLe_mul (hprod i P hP) hR2) (by linarith)
  refine mem_wordSpace_sups (mem_wordSpace.2 ⟨hOT, hcut i _ P (hm i) (fun a => (hP a).1) R hR1⟩) fun w hw => ?_
  obtain ⟨pl', hpl, rfl⟩ := List.mem_map.1 hw
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hpl
  obtain ⟨eG, G1⟩ := hA.1 i f (List.mem_filter.1 hf).2
  replace eG : (x.2.2.1 i f : ℕ) = g i := eG
  have Gk : g i ≤ k := eG ▸ Nat.lt_succ_iff.1 (x.2.2.1 i f).2
  have G1' : (1 : ℝ) ≤ g i := Nat.one_le_cast.2 G1
  have Gk' : (g i : ℝ) ≤ k := Nat.cast_le.2 Gk
  show _ ∈ wordSpace p (templateDepth ι κ Unit n s) N y' (((prefixMeetWord κ n x i ⊓ Gam κ n i) ⊓ RelationTowerWord κ n) ⊓
    .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (placeExponent k s (i + 1) (x.2.2.1 i f) + thC k s)))
  rw [wordSpace_inf, wordSpace_inf, wordSpace_inf, eG]
  obtain ⟨Z₀, hZ₀⟩ : ∃ Z₀, Z₀ = wordSpace p (templateDepth ι κ Unit n s) N y' (prefixMeetWord κ n x i) ⊔
    wordSpace p (templateDepth ι κ Unit n s) N y' (Gam κ n i) ⊔ wordSpace p (templateDepth ι κ Unit n s) N y' (RelationTowerWord κ n) ⊔
    wordSpace p (templateDepth ι κ Unit n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (placeExponent k s (i + 1) (g i) + thC k s))) := ⟨_, rfl⟩
  have zP : wordSpace p (templateDepth ι κ Unit n s) N y' (prefixMeetWord κ n x i) ≤ Z₀ :=
    hZ₀ ▸ le_sup_of_le_left (le_sup_of_le_left le_sup_left)
  have zΓ : wordSpace p (templateDepth ι κ Unit n s) N y' (Gam κ n i) ≤ Z₀ :=
    hZ₀ ▸ le_sup_of_le_left (le_sup_of_le_left le_sup_right)
  have zY : wordSpace p (templateDepth ι κ Unit n s) N y' (RelationTowerWord κ n) ≤ Z₀ := hZ₀ ▸ le_sup_of_le_left le_sup_right
  have zo : wordSpace p (templateDepth ι κ Unit n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (placeExponent k s (i + 1) (g i) + thC k s))) ≤ Z₀ :=
    hZ₀ ▸ le_sup_right
  rw [← hZ₀]
  obtain ⟨Z, hZ⟩ : ∃ Z : Submodule (JetTheory.Kb p) (O (JetTheory.Kb p) fun _ : ι => n),
      ∀ X, X ∈ Z ↔ emb (κ := κ) (φ := Unit) (s := s) p n X * R ∈ Z₀ :=
    ⟨Z₀.comap (LinearMap.mulRight _ R ∘ₗ (emb (κ := κ) (φ := Unit) (s := s) p n).toLinearMap), fun _ => Iff.rfl⟩
  rw [← map_prod, ← hZ]
  obtain ⟨b, hb⟩ : ∃ b, b = ⌊3 * thC k s * N⌋₊ + 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1 + ∑ a ∈ Finset.range i, mC k s (a + 1) N := ⟨_, rfl⟩
  have b1 : 3 * thC k s * N < b := by rw [hb]; push_cast; exact Nat.lt_floor_add_one _
  have b2 : (b : ℝ) ≤ 3 * thC k s * N + 1 := by
    rw [hb]; push_cast; linarith [Nat.floor_le (show 0 ≤ 3 * thC k s * N by positivity)]
  have c2' : (c : ℝ) ≤ 1 + 2 * cC k s i * N := by
    have h1 := mul_le_mul_of_nonneg_right (cC_sum hk i.2.le) hN0.le
    have h2 := Finset.sum_le_sum fun a (_ : a ∈ Finset.range i) => hm a
    rw [Finset.sum_mul] at h1
    rw [hc]; push_cast; linarith
  have m1 : cC k s (i + 1) * N < mC k s (i + 1) N + 1 := Nat.lt_floor_add_one _
  have s1 := cC_step hk i.2
  have s2 := th_le hk i.2
  have s1N := mul_le_mul_of_nonneg_right s1 hN0.le
  have s2N := mul_le_mul_of_nonneg_right s2 hN0.le
  obtain ⟨E, hE⟩ : ∃ E, mC k s (i + 1) N = E + b + c := by
    have : b + c ≤ mC k s (i + 1) N := by
      have : ((b + c : ℕ) : ℝ) ≤ mC k s (i + 1) N := by push_cast; linarith
      exact_mod_cast this
    exact ⟨mC k s (i + 1) N - (b + c), by omega⟩
  have hE' : (mC k s (i + 1) N : ℝ) = E + b + c := by exact_mod_cast hE
  have E0 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have b0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  rw [hE', hq] at hqm
  have hle : ((Submodule.span _ {U i f} ⊔ null₀ p _ n k r ⊔ null p _ n k r τ γ U i) * weightedDegreeLE p _ _ 1 k) ^
      mC k s (i + 1) N ≤ Z := by
    rw [hE]
    refine expand (y := k * k) ?_ hI ((null_le i).trans (weightedDegreeLE_mono hkk)) ?_ ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem, hU]
      exact weightedDegreeLE_mono (mul_le_mul_of_nonneg_right Gk' (by linarith)) (dLe_pow (emb_iff.1 (dU i i.2)) _)
    · rw [Submodule.span_pow, Set.singleton_pow, Submodule.mul_le]
      intro a ha C hC
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 ha
      rw [smul_mul_assoc]
      refine Z.smul_mem t ((hZ _).2 ?_)
      have hg : placeExponent k s (i + 1) (g i) = g i * (cC k s (i + 1) - 2 * cC k s i - 4 * thC k s) - 4 * thC k s := by
        rw [placeExponent, gC, Nat.add_sub_cancel]
        refine max_eq_right ?_
        have := le_mul_of_one_le_left (show 0 ≤ cC k s (i + 1) - 2 * cC k s i - 4 * thC k s by linarith) G1'
        linarith
      have := mem_wordSpace.2 (hπ i (placeExponent k s (i + 1) (g i)) (g i * E) _ _ (le_max_left _ _) (by
        have h1 : (cC k s (i + 1) - 2 * cC k s i - 4 * thC k s) * N ≤ E := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ g i)
        rw [hg]; push_cast; linarith) (dLe_mul (emb_iff.2 hC) hR2) (by
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right Gk' E0) (by linarith : (0 : ℝ) ≤ k)
        push_cast; linarith))
      rw [wordSpace_inf] at this
      rw [hU, map_mul, ← pow_mul, map_pow, mul_assoc]
      exact sup_le zΓ zo this
    · rw [null₀, ← Submodule.map_pow, Submodule.mul_le]
      rintro _ ⟨B, hB, rfl⟩ C hC
      refine map_mem_of_monomial (ev (JetTheory.Kb p) (fun _ : κ => n) r) (Z := Z.comap (LinearMap.mulRight _ C))
        fun a ha => (hZ _).2 ?_
      have h1 := mem_dGe.1 (pow_le_weightedDegreeGE inf_le_left b hB) a ha
      have h2 := mul_le_mul_of_nonneg_left (mem_dLe.1 (pow_le_weightedDegreeLE inf_le_right b hB) a ha) (by linarith : (0 : ℝ) ≤ k)
      have := mem_wordSpace.2 (hY i a _ _ (by linarith) (dLe_mul (emb_iff.2 hC) hR2) (by push_cast; linarith))
      rw [wordSpace_inf] at this
      rw [LinearMap.mulRight_apply, map_mul, mul_assoc]
      exact sup_le zΓ zY this
    · rw [hc]
      refine null_pow (fun a => mC k s (a + 1) N) i _ fun j hj => ?_
      rw [← hc, Submodule.mul_le]
      intro a ha C hC
      refine pow_le_of_prod (Z := Z.comap (LinearMap.mulRight _ C)) (fun P' hP' => (hZ _).2 ?_) ha
      have hC' : C ∈ weightedDegreeLE p _ _ 1 ((k * k + k) * (E + b + c)) := by
        refine weightedDegreeLE_mono ?_ hC
        have := mul_le_mul_of_nonneg_left hkk c0
        push_cast; linarith
      obtain ⟨S, hS, hΓ⟩ := hcp i C _ _ _ (by omega) hC' (dLe_mul (hprod j P' hP') hR2) (by linarith)
      rw [LinearMap.mulRight_apply, map_mul, map_prod, mul_comm _ (emb p n C), mul_assoc]
      refine (Submodule.sub_mem_iff_left _ (Z₀.sum_mem fun J hJ => ?_)).1 (zΓ (mem_wordSpace.2 hΓ))
      have hjs : j < s := hj.trans i.2
      rw [mul_left_comm]
      refine zP (wordSpace_stageWord_le_precedingWord x ⟨j, hjs⟩ hj (ih j hj ⟨j, hjs⟩ rfl P' hP' _ ?_ ?_))
      · have h1 : R ∈ weightedDegreeLE p _ _ (towerIndicator (StageTowers κ (⟨j, hjs⟩ : Fin s))) (muC k s (i + 1) * N) := mem_dLe.2 fun a ha =>
          (deg_mono (indicator_stageTowers_mono (show (⟨j, hjs⟩ : Fin s) ≤ i from hj.le)) a).trans (mem_dLe.1 hR1 a ha)
        refine weightedDegreeLE_mono ?_ (dLe_mul ((hS J hJ).2.2 ⟨j, hjs⟩ hj) h1)
        have := mul_le_mul_of_nonneg_right (mu_step hk (show j + 1 < i + 1 by omega) i.2) hN0.le
        show _ ≤ muC k s (j + 1) * N
        linarith
      · refine weightedDegreeLE_mono ?_ (dLe_mul (hS J hJ).2.1 hR2)
        have := mul_le_mul_of_nonneg_right (nu_anti hk (show j + 1 ≤ i from hj) i.2.le) hN0.le
        show _ ≤ nuC k s (j + 1) * N
        linarith
  exact hle (prod_mem_pow fun a => (Submodule.mem_iInf _).1 (hP a).2 f)

end AbcNumberFields.BlockC.Gridded.Over
