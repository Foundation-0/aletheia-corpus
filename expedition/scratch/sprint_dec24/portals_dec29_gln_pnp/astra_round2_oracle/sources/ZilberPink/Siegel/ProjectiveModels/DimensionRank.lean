import Mathlib
import ZilberPink.Siegel.CommutativeAlgebraStatements
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.F
open MvPolynomial

variable {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)}

private theorem mem_aff_iff {c₀ : κ} {W : Set A} {P : MvPolynomial κ ℂ} :
    P ∈ aff θ c₀ W ↔ ∀ τ ∈ W, θ τ c₀ ≠ 0 → eval (rat θ c₀ τ) P = 0 := by
  simp only [aff, mem_vanishingIdeal_iff, Set.forall_mem_image, Set.mem_ofPred_eq, aeval_eq_eval,
    and_imp]

private theorem aff_anti {c₀ : κ} {W W' : Set A} (h : W ⊆ W') : aff θ c₀ W' ≤ aff θ c₀ W :=
  vanishingIdeal_anti_mono (Set.image_mono fun _ hτ => ⟨h hτ.1, hτ.2⟩)

private theorem hz_antitone {P P' : Ideal (MvPolynomial κ ℂ)} (h : P ≤ P') : hz X θ P' ⊆ hz X θ P :=
  fun _ hτ => ⟨hτ.1, fun Q hQ k hk => hτ.2 Q (h hQ) k hk⟩

private theorem X_notMem_aff_iff {c₀ c₁ : κ} {W : Set A} :
    MvPolynomial.X c₁ ∉ aff θ c₀ W ↔ ∃ τ ∈ W, θ τ c₀ ≠ 0 ∧ θ τ c₁ ≠ 0 := by
  rw [mem_aff_iff]
  push Not
  refine exists_congr fun τ => and_congr_right fun _ => ?_
  simp only [eval_X, rat]
  exact ⟨fun ⟨h0, h1⟩ => ⟨h0, (div_ne_zero_iff.1 h1).1⟩, fun ⟨h0, h1⟩ => ⟨h0, div_ne_zero h1 h0⟩⟩

private theorem subset_of_subvariety {𝓕 : Set (A → ℂ)} {W : Set A} (h : Subvariety X 𝓕 W) :
    W ⊆ X := by
  obtain ⟨T, -, h⟩ := h.1
  exact h ▸ fun _ hτ => hτ.1

private theorem closed_coord (c : κ) : Closed X (fm θ) {τ ∈ X | θ τ c = 0} := by
  refine ⟨{fun τ => θ τ c}, ?_, ?_⟩
  · rintro f rfl
    exact ⟨1, MvPolynomial.X c, isHomogeneous_X ℂ c, fun _ => Set.mem_univ _, by funext τ; simp⟩
  · ext τ
    simp

private theorem exists_common_chart {W : Set A} (hW : Subvariety X (fm θ) W) {c₀ c₁ : κ}
    (h₀ : ∃ τ ∈ W, θ τ c₀ ≠ 0) (h₁ : ∃ τ ∈ W, θ τ c₁ ≠ 0) :
    ∃ τ ∈ W, θ τ c₀ ≠ 0 ∧ θ τ c₁ ≠ 0 := by
  by_contra hne
  push Not at hne
  rcases hW.2.2 _ _ (closed_coord c₀) (closed_coord c₁) (fun τ hτ => by
      by_cases h : θ τ c₀ = 0
      · exact Or.inl ⟨subset_of_subvariety hW hτ, h⟩
      · exact Or.inr ⟨subset_of_subvariety hW hτ, hne τ hτ h⟩) with h | h
  · obtain ⟨τ, hτ, h0⟩ := h₀
    exact h0 (h hτ).2
  · obtain ⟨τ, hτ, h1⟩ := h₁
    exact h1 (h hτ).2

private theorem exists_chart (hM : Model X θ 𝒯) {W : Set A} (hW : Subvariety X (fm θ) W) :
    ∃ c, ∃ τ ∈ W, θ τ c ≠ 0 := by
  obtain ⟨τ, hτ⟩ := hW.2.1
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (hM.ne τ (subset_of_subvariety hW hτ))
  exact ⟨c, τ, hτ, hc⟩

private theorem homogeneousZeros_vanishingIdeal {Y : Set A} (hY : Closed X (fm θ) Y) :
    hz X θ (vanishingIdeal ℂ (θ '' Y)) = Y := by
  obtain ⟨S, hS, rfl⟩ := hY
  ext τ
  refine ⟨fun ⟨hX, h⟩ => ⟨hX, fun f hf => ?_⟩, fun hτ => ⟨hτ.1, fun Q hQ k _ => ?_⟩⟩
  · obtain ⟨k, P, hP, -, rfl⟩ := hS hf
    refine h P (mem_vanishingIdeal_iff.2 ?_) k hP
    rintro _ ⟨σ, hσ, rfl⟩
    simpa using hσ.2 _ hf
  · simpa using mem_vanishingIdeal_iff.1 hQ (θ τ) ⟨τ, hτ, rfl⟩

private theorem le_primeRank_of_chain [Fintype κ] (hK1 : K1) (hK2 : K2) (hM : Model X θ 𝒯) {W : Set A}
    (hW : Subvariety X (fm θ) W) {n : ℕ} {c : Fin (n + 1) → Set A} (hc : StrictMono c)
    (hci : ∀ i, Subvariety X (fm θ) (c i) ∧ c i ⊆ W) {c₁ : κ} (h0 : ∃ τ ∈ c 0, θ τ c₁ ≠ 0) :
    n ≤ prk (aff θ c₁ W) := by
  have hK := (hK2 A κ X θ 𝒯 hM).2 c₁
  have hmeet : ∀ i, ∃ τ ∈ c i, θ τ c₁ ≠ 0 := fun i => by
    obtain ⟨τ, hτ, h⟩ := h0
    exact ⟨τ, hc.monotone (Fin.zero_le i) hτ, h⟩
  have hprime : ∀ i, (aff θ c₁ (c i)).IsPrime := fun i => (hK.1 _ (hci i).1 (hmeet i)).1
  have hlt : ∀ i j, i < j → aff θ c₁ (c j) < aff θ c₁ (c i) := by
    intro i j hij
    refine lt_of_le_of_ne (aff_anti (hc hij).le) fun heq => (hc hij).ne ?_
    rw [← (hK.1 _ (hci i).1 (hmeet i)).2.1, ← (hK.1 _ (hci j).1 (hmeet j)).2.1, heq]
  have hmono : StrictMono fun i => prk (aff θ c₁ (c i)) := fun i j hij =>
    (hK1 κ _ (hprime j)).2.2.1 _ (hprime i) (hlt i j hij)
  have hle : ∀ i : Fin (n + 1), (i : ℕ) ≤ prk (aff θ c₁ (c i)) := by
    intro i
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have := hmono (Fin.castSucc_lt_succ (i := i))
      simp only [Fin.val_succ, Fin.val_castSucc] at ih this ⊢
      omega
  obtain ⟨τ, hτ, h1⟩ := h0
  have hWp := (hK.1 W hW ⟨τ, (hci 0).2 hτ, h1⟩).1
  have hlast := hle (Fin.last n)
  rw [Fin.val_last] at hlast
  rcases (aff_anti (hci (Fin.last n)).2 : aff θ c₁ W ≤ _).lt_or_eq with h | h
  · exact hlast.trans ((hK1 κ _ hWp).2.2.1 _ (hprime _) h).le
  · rw [h]
    exact hlast

private theorem exists_chain [Fintype κ] (hK1 : K1) (hK2 : K2) (hM : Model X θ 𝒯) {W : Set A}
    (hW : Subvariety X (fm θ) W) {c₀ c₁ : κ} (h₀ : ∃ τ ∈ W, θ τ c₀ ≠ 0)
    (h₁ : ∃ τ ∈ W, θ τ c₁ ≠ 0) :
    ∃ c : Fin (prk (aff θ c₀ W) + 1) → Set A, StrictMono c ∧
      (∀ i, Subvariety X (fm θ) (c i) ∧ c i ⊆ W) ∧ ∃ τ ∈ c 0, θ τ c₁ ≠ 0 := by
  have hK := (hK2 A κ X θ 𝒯 hM).2 c₀
  obtain ⟨hWp, hWhz, T, hT, hχ⟩ := hK.1 W hW h₀
  have hXW : aff θ c₀ X ≤ aff θ c₀ W := aff_anti (subset_of_subvariety hW)
  have key : ∀ P : Ideal (MvPolynomial κ ℂ), P.IsPrime → aff θ c₀ W ≤ P →
      MvPolynomial.X c₁ * ∏ i ∈ T, MvPolynomial.X i ∉ P →
      Subvariety X (fm θ) (hz X θ P) ∧ aff θ c₀ (hz X θ P) = P ∧ hz X θ P ⊆ W ∧
        ∃ τ ∈ hz X θ P, θ τ c₁ ≠ 0 := by
    intro P hP hWP hg
    have hχP : ∏ i ∈ T, MvPolynomial.X i ∉ P := fun hm => hg (Ideal.mul_mem_left _ _ hm)
    have hX1 : MvPolynomial.X c₁ ∉ P := fun hm => hg (Ideal.mul_mem_right _ _ hm)
    obtain ⟨hsub, isAffineOpen_coverInter⟩ := (hK.2 P (hXW.trans hWP)).2 hP ⟨T, hT, hχP⟩
    refine ⟨hsub, isAffineOpen_coverInter, fun τ hτ => ?_, ?_⟩
    · rw [← hWhz]
      exact hz_antitone hWP hτ
    · rw [← isAffineOpen_coverInter] at hX1
      obtain ⟨τ, hτ, -, h1⟩ := X_notMem_aff_iff.1 hX1
      exact ⟨τ, hτ, h1⟩
  have step : ∀ m : ℕ, ∀ P : Ideal (MvPolynomial κ ℂ), P.IsPrime → aff θ c₀ W ≤ P →
      MvPolynomial.X c₁ * ∏ i ∈ T, MvPolynomial.X i ∉ P → prk P = m →
      ∃ c : Fin (m + 1) → Set A, StrictAnti c ∧ (∀ i, Subvariety X (fm θ) (c i) ∧ c i ⊆ W) ∧
        c 0 = hz X θ P ∧ ∃ τ ∈ c (Fin.last m), θ τ c₁ ≠ 0 := by
    intro m
    induction m with
    | zero =>
      intro P hP hWP hg _
      obtain ⟨hsub, -, hsW, hmeet⟩ := key P hP hWP hg
      refine ⟨fun _ => hz X θ P, fun i j hij => absurd hij ?_, fun _ => ⟨hsub, hsW⟩, rfl, hmeet⟩
      rw [Subsingleton.elim (α := Fin 1) i j]
      exact lt_irrefl _
    | succ m ih =>
      intro P hP hWP hg hr
      obtain ⟨P', hP', hlt, hg', hr'⟩ := (hK1 κ P hP).2.2.2 _ hg m hr
      obtain ⟨c, hc, hci, hc0, hlast⟩ := ih P' hP' (hWP.trans hlt.le) hg' hr'
      obtain ⟨hsub, isAffineOpen_coverInter, hsW, -⟩ := key P hP hWP hg
      obtain ⟨-, haff', -, -⟩ := key P' hP' (hWP.trans hlt.le) hg'
      refine ⟨Matrix.vecCons (hz X θ P) c, strictAnti_vecCons.2 ⟨?_, hc⟩, ?_, rfl, ?_⟩
      · rw [hc0]
        refine lt_of_le_of_ne (hz_antitone hlt.le) fun heq => hlt.ne ?_
        rw [← isAffineOpen_coverInter, ← haff', heq]
      · intro i
        refine Fin.cases ⟨hsub, hsW⟩ (fun j => ?_) i
        simpa using hci j
      · rw [← Fin.succ_last, Matrix.cons_val_succ]
        exact hlast
  have hg : MvPolynomial.X c₁ * ∏ i ∈ T, MvPolynomial.X i ∉ aff θ c₀ W := by
    intro hm
    rcases hWp.mem_or_mem hm with h | h
    · exact X_notMem_aff_iff.2 (exists_common_chart hW h₀ h₁) h
    · exact hχ h
  obtain ⟨c, hc, hci, -, hlast⟩ := step _ _ hWp le_rfl hg rfl
  refine ⟨fun i => c i.rev, hc.comp Fin.rev_strictAnti, fun i => hci _, ?_⟩
  simpa using hlast

private theorem dim_eq_primeRank [Fintype κ] (hK1 : K1) (hK2 : K2) (hM : Model X θ 𝒯) {W : Set A}
    (hW : Subvariety X (fm θ) W) {c₀ : κ} (h₀ : ∃ τ ∈ W, θ τ c₀ ≠ 0) :
    dim X (fm θ) W = prk (aff θ c₀ W) := by
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · obtain ⟨c, hc, hci, -⟩ := exists_chain hK1 hK2 hM hW h₀ h₀
    exact ⟨c, hc, hci⟩
  · rintro n ⟨c, hc, hci⟩
    obtain ⟨c₁, τ, hτ, h1⟩ := exists_chart hM (hci 0).1
    obtain ⟨d, hd, hdi, hd0⟩ := exists_chain hK1 hK2 hM hW ⟨τ, (hci 0).2 hτ, h1⟩ h₀
    exact (le_primeRank_of_chain hK1 hK2 hM hW hc hci ⟨τ, hτ, h1⟩).trans
      (le_primeRank_of_chain hK1 hK2 hM hW hd hdi hd0)

private theorem noeth [Fintype κ] (hK1 : K1) (hK2 : K2) (hM : Model X θ 𝒯) : Noeth X (fm θ) where
  empty := by
    refine ⟨{fun _ => 1}, ?_, ?_⟩
    · rintro f rfl
      exact ⟨0, C 1, isHomogeneous_C _ _, fun _ => Set.mem_univ _, by funext; simp⟩
    · ext
      simp
  union := by
    rintro Y Z ⟨S, hS, rfl⟩ ⟨S', hS', rfl⟩
    refine ⟨{f | ∃ a ∈ S, ∃ b ∈ S', f = a * b}, ?_, ?_⟩
    · rintro f ⟨a, ha, b, hb, rfl⟩
      obtain ⟨k, P, hP, -, rfl⟩ := hS ha
      obtain ⟨l, Q, hQ, -, rfl⟩ := hS' hb
      exact ⟨k + l, P * Q, hP.mul hQ, fun _ => Set.mem_univ _, by funext τ; simp⟩
    · ext τ
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨hX, h⟩ | ⟨hX, h⟩)
        · exact ⟨hX, by rintro f ⟨a, ha, b, hb, rfl⟩; simp [h a ha]⟩
        · exact ⟨hX, by rintro f ⟨a, ha, b, hb, rfl⟩; simp [h b hb]⟩
      · rintro ⟨hX, h⟩
        by_cases hY : ∀ a ∈ S, a τ = 0
        · exact Or.inl ⟨hX, hY⟩
        · push Not at hY
          obtain ⟨a, ha, hat⟩ := hY
          refine Or.inr ⟨hX, fun b hb => ?_⟩
          have hab := h _ ⟨a, ha, b, hb, rfl⟩
          simp only [Pi.mul_apply, mul_eq_zero] at hab
          exact hab.resolve_left hat
  wf := by
    intro 𝒞 h𝒞 hcl
    obtain ⟨I, ⟨Y, hY, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.2
      (inferInstance : IsNoetherian (MvPolynomial κ ℂ) (MvPolynomial κ ℂ))
      ((fun Y => vanishingIdeal ℂ (θ '' Y)) '' 𝒞) (h𝒞.image _)
    refine ⟨Y, hY, fun Y' hY' hle => ?_⟩
    have heq := (vanishingIdeal_anti_mono (Set.image_mono hle)).eq_of_not_lt
      (hmax _ ⟨Y', hY', rfl⟩)
    rw [← homogeneousZeros_vanishingIdeal (hcl Y hY), ← homogeneousZeros_vanishingIdeal (hcl Y' hY'), heq]
  bdd := by
    refine ⟨Fintype.card κ, ?_⟩
    rintro n ⟨c, hc, hci⟩
    obtain ⟨c₁, τ, hτ, h1⟩ := exists_chart hM (hci 0).1
    have hlast := (hci (Fin.last n)).1
    have hmeet : ∃ τ ∈ c (Fin.last n), θ τ c₁ ≠ 0 := ⟨τ, hc.monotone (Fin.zero_le _) hτ, h1⟩
    exact (le_primeRank_of_chain hK1 hK2 hM hlast hc
      (fun i => ⟨(hci i).1, hc.monotone (Fin.le_last i)⟩) ⟨τ, hτ, h1⟩).trans
      (hK1 κ _ ((hK2 A κ X θ 𝒯 hM).2 c₁ |>.1 _ hlast hmeet).1).2.1

end SiegelZilberPink.F

theorem SiegelZilberPink.F.dimensionRank_of_K1_of_K2 : SiegelZilberPink.F.K1 → SiegelZilberPink.F.K2 → SiegelZilberPink.F.KrullDimensionRank := by
  intro hK1 hK2 A κ inst X θ 𝒯 hM
  exact ⟨SiegelZilberPink.F.noeth hK1 hK2 hM, fun W c₀ hW h₀ => SiegelZilberPink.F.dim_eq_primeRank hK1 hK2 hM hW h₀⟩
