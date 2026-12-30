module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.ProductFormula
import AbcConjecture.NumberFields.Vojta.RationalFunctions.ProductRetraction
import AbcConjecture.NumberFields.SharpDiscriminant.RationalSystems.Assembly
import AbcConjecture.NumberFields.SharpDiscriminant.RationalSystems.ClearedInverse
import AbcConjecture.NumberFields.SharpDiscriminant.RationalSystems.ClearedInverseDegree
import AbcConjecture.NumberFields.SharpDiscriminant.RationalSystems.RelationDegree
import AbcConjecture.NumberFields.SharpDiscriminant.RationalSystems.WittProductComponents
import AbcConjecture.NumberFields.SharpDiscriminant.RationalSystems.CorrectionInRelations
import AbcConjecture.NumberFields.SharpDiscriminant.RationalSystems.ClearedTaylor
import AbcConjecture.NumberFields.SharpDiscriminant.RationalSystems.Retraction
import AbcConjecture.NumberFields.SharpDiscriminant.RationalSystems.TaylorCoefficients
import AbcConjecture.NumberFields.SharpDiscriminant.RationalSystems.LeibnizDivision
import AbcConjecture.NumberFields.SharpDiscriminant.RationalSystems.Pullback
import AbcConjecture.NumberFields.SharpDiscriminant.RationalSystems.ClearDenominator

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.SharpDiscriminant.Rat AbcNumberFields.V.Rational AbcNumberFields.V.EffectiveHeightInequalities.Gate
open AbcNumberFields.V.Rational.FamilyRetraction

open AbcNumberFields.SharpDiscriminant.RationalSystems in
private theorem rational_system_jet_facts : RationalSystemLocalFacts :=
  rationalSystemTools_of_parts (retraction_of_leaves invClearEqn invClearDegree relationDegree wittProductIso
    correctionRelOf cleanTaylorOf retractionPull retractionOne retractionDegreeOf retractionThickOf)
    thickTaylor barLeibniz pullFacts clear

private theorem killable_explicit (tools : RationalSystemLocalFacts) {n : ℕ} (N : ℕ) (hn : 0 < n) (k κ a b : ℕ)
    (hb : b = a * (N + κ + 2 * k + 1) + 1) (p : ℕ) [Fact p.Prime] (K α β σ : Type) [Field K]
    [CharP K p] [Finite α] [Finite β] (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K))
    (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ t₀ : ℝ) (hden : den.totalDegree ≤ N)
    (hnum : ∀ l, (num l).totalDegree ≤ N) (hbar : denBar p K n (β := β) den ≠ 0)
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) (hfam : Family p K n den num e u τ γ κ k) :
    Killable p K n den num e u τ (a * γ + t₀ * (((n * N + N + 1) * 1 : ℕ) : ℝ)) a a κ
      (n * (b - 1) + n + a) (b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have hb1 : 1 ≤ b := by omega
  have hab : ∀ x : ℕ, x ≤ N + κ + 2 * k + 1 → a * x ≤ b := fun x hx =>
    hb ▸ (Nat.mul_le_mul_left a hx).trans (Nat.le_succ _)
  classical
  obtain ⟨m, P, R, A, h, hPR, hh0, hhom, hY⟩ := hfam
  obtain ⟨hRet, -, -, hSourceGaloisDataForLargePrimes, -⟩ := tools p K n
  obtain ⟨T, hTpull, hT1, hTdeg, hTvan⟩ := hRet α β den num N 1 hn one_pos hden hnum hbar
  set k' : ℕ := b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1 with hk'
  set D := denBar p K n (β := β) den with hDdef
  set H : Jet K n (α ⊕ β) := bar p _ K (rename (fun s => Sum.inl (e s)) h) with hHdef
  set xb : Jet K n (α ⊕ β) := xBar p K n (β := β) u with hxb
  have ht₀ : 0 ≤ t₀ := (hτ (.inl u)).1.trans (hτ (.inl u)).2
  have hone : ∀ l : α ⊕ β, 0 ≤ (1 : α ⊕ β → ℝ) l ∧ (1 : α ⊕ β → ℝ) l ≤ 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  have hD : D ∈ weightedDegreeLE p (fun _ : α ⊕ β => n) K 1 N := denBar_mem_dLe hn hden
  have hH : H ∈ weightedDegreeLE p (fun _ : α ⊕ β => n) K 1 κ := by
    have h1 := bar_mem_dEq (p := p) (K := K) (dep := fun _ : α ⊕ β => n) (fun _ => hn) (hhom.rename_isHomogeneous
      (f := fun s => (Sum.inl (e s) : α ⊕ β)))
    exact mem_dLe.2 fun c hc => le_of_eq (mem_dEq.1 h1 c hc)
  have hxbm : xb ∈ weightedDegreeLE p (fun _ : α ⊕ β => n) K 1 1 := towerBar_mem hn (Sum.inl u : α ⊕ β)
  have hpullA : ∀ x : Jet K n α, x ∈ weightedDegreeLE p _ K 1 (a * k) →
      pull p K n Sum.inl x ∈ weightedDegreeLE p (fun _ : α ⊕ β => n) K 1 (a * k) :=
    fun x hx => (hSourceGaloisDataForLargePrimes Sum.inl Sum.inl_injective).1 1 _ x hx
  have hTk : ∀ x : Jet K n (α ⊕ β), x ∈ weightedDegreeLE p _ K 1 (a * k) → T x ∈ weightedDegreeLE p _ K 1 k' := fun x hx =>
    mem_dLe_of_le (hTdeg 1 1 _ x zero_le_one hone hx) (by
      have h1 : a * k + (n * N + N + 1) * 1 ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h1
      push_cast at h2 ⊢
      linarith)
  let 𝒳 : Submodule K (Jet K n (α ⊕ β)) := Submodule.span K (Set.range fun f : Fin a → Fin m => T (∏ j, P (f j)))
  have hgen : ∀ f : Fin a → Fin m, T (∏ j, P (f j)) ∈ 𝒳 := fun f => Submodule.subset_span ⟨f, rfl⟩
  have hthick : ∀ c : ℕ, thick p K n ((1 : ℕ) : ℝ) c (rel p K n den num) = null₀ p K n c (rel p K n den num) :=
    fun c => by simp only [thick, null₀, Nat.cast_one]
  refine ⟨𝒳, ?_, ?_, ?_, h, hh0, hhom, ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact hTk _ (prod_fin_mem_dLe _ fun j => (hPR (f j)).2.1)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact hTdeg τ t₀ _ _ ht₀ hτ (prod_fin_mem_dLe _ fun j => (hPR (f j)).1)
  · have gen : ∀ f : Fin a → Fin m, ∃ B ∈ weightedDegreeLE p (fun _ : α ⊕ β => n) K 1 k',
        D ^ (n * (b - 1) + n + a) * (T (∏ j, P (f j)) - xb ^ a * B) ∈
          null₀ p K n k' (rel p K n den num) * weightedDegreeLE p _ K 1 k' := by
      intro f
      refine ⟨T (∏ j, R (f j)), hTk _ (prod_fin_mem_dLe _ fun j => (hPR (f j)).2.2.1), ?_⟩
      have hvan := vanishes_prod_sub (den := den) (num := num) (fun j => P (f j)) (fun j => R (f j)) xb
        fun j => (hPR (f j)).2.2.2.2
      have hdeg : ∏ j, P (f j) - xb ^ a * ∏ j, R (f j) ∈ weightedDegreeLE p (fun _ : α ⊕ β => n) K 1 b := by
        refine sub_mem (mem_dLe_of_le (prod_fin_mem_dLe _ fun j => (hPR (f j)).2.1) ?_)
          (mem_dLe_of_le (dLe_mul (dLe_pow hxbm a) (prod_fin_mem_dLe _ fun j => (hPR (f j)).2.2.1)) ?_)
        · exact_mod_cast hab k (by omega)
        · have := hab (1 + k) (by omega)
          have h' : ((a * (1 + k) : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast this
          push_cast at h' ⊢
          linarith [h']
      have hT := hTvan b _ hb1 hdeg hvan
      rw [hthick] at hT
      have hTA : T (∏ j, P (f j) - xb ^ a * ∏ j, R (f j)) = T (∏ j, P (f j)) - xb ^ a * T (∏ j, R (f j)) := by
        rw [map_sub, hxb, xBar_eq_pull, ← map_pow, hTpull]
      rw [hTA] at hT
      have hmul := mul_mem_mul_dLe hT (dLe_pow hD (n + a))
      have heq : D ^ (n * (b - 1)) * (T (∏ j, P (f j)) - xb ^ a * T (∏ j, R (f j))) * D ^ (n + a) =
          D ^ (n * (b - 1) + n + a) * (T (∏ j, P (f j)) - xb ^ a * T (∏ j, R (f j))) := by ring
      rw [heq] at hmul
      refine null₀_mul_dLe_mono _ (by rw [hk']; omega) ?_ hmul
      have h1 : b + n * N * b + (a + n) * N ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h1
      push_cast at h2 ⊢
      linarith
    intro Q hQ
    induction hQ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, rfl⟩ := hx
      exact gen f
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨B₁, hB₁, h₁⟩ := hx
      obtain ⟨B₂, hB₂, h₂⟩ := hy
      refine ⟨B₁ + B₂, add_mem hB₁ hB₂, ?_⟩
      have e : D ^ (n * (b - 1) + n + a) * (x + y - xb ^ a * (B₁ + B₂)) =
          D ^ (n * (b - 1) + n + a) * (x - xb ^ a * B₁) + D ^ (n * (b - 1) + n + a) * (y - xb ^ a * B₂) := by ring
      rw [e]
      exact add_mem h₁ h₂
    | smul c x _ hx =>
      obtain ⟨B, hB, h₁⟩ := hx
      refine ⟨c • B, Submodule.smul_mem _ c hB, ?_⟩
      have e : D ^ (n * (b - 1) + n + a) * (c • x - xb ^ a * (c • B)) =
          c • (D ^ (n * (b - 1) + n + a) * (x - xb ^ a * B)) := by
        simp only [Algebra.smul_def]
        ring
      rw [e]
      exact Submodule.smul_mem _ c h₁
  · set Y : Jet K n (α ⊕ β) := ∑ i, pull p K n Sum.inl (A i) * P i with hYdef
    have hYa : Y ^ a = ∑ f : Fin a → Fin m, pull p K n Sum.inl (∏ j, A (f j)) * ∏ j, P (f j) := by
      rw [hYdef, ← Fin.prod_const, Finset.prod_univ_sum (fun _ => Finset.univ)
        (fun _ i => pull p K n Sum.inl (A i) * P i), Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib, map_prod]
    have hvan : Vanishes p K n den num ((D * H) ^ a - Y ^ a) := vanishes_pow_sub a hY
    have hYm : Y ∈ weightedDegreeLE p (fun _ : α ⊕ β => n) K 1 (k + k) :=
      Submodule.sum_mem _ fun i _ => dLe_mul ((hSourceGaloisDataForLargePrimes Sum.inl Sum.inl_injective).1 1 _ _ (hPR i).2.2.2.1) (hPR i).2.1
    have hdeg : (D * H) ^ a - Y ^ a ∈ weightedDegreeLE p (fun _ : α ⊕ β => n) K 1 b := by
      refine sub_mem (mem_dLe_of_le (dLe_pow (dLe_mul hD hH) a) ?_) (mem_dLe_of_le (dLe_pow hYm a) ?_)
      · exact_mod_cast hab (N + κ) (by omega)
      · exact_mod_cast hab (k + k) (by omega)
    have hT := hTvan b _ hb1 hdeg hvan
    rw [hthick] at hT
    have hDH : (D * H) ^ a = pull p K n Sum.inl
        (((wittEval p K (uni p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1) * bar p _ K (rename e h)) ^ a) := by
      rw [map_pow, map_mul, (hSourceGaloisDataForLargePrimes Sum.inl Sum.inl_injective).2.2.2.1, rename_rename, ← denBar_eq_pull]
      rfl
    have hTDH : T ((D * H) ^ a) = (D * H) ^ a * D ^ (n * 1) := by
      conv_lhs => rw [← mul_one ((D * H) ^ a), hDH, hTpull, hT1, ← hDH]
    have hTY : T (Y ^ a) = ∑ f : Fin a → Fin m, pull p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j)) := by
      rw [hYa, map_sum]
      exact Finset.sum_congr rfl fun f _ => hTpull _ _
    have heq : D ^ (n * (b - 1) + n + a) * H ^ a =
        D ^ (n * (b - 1)) * T ((D * H) ^ a - Y ^ a) +
          ∑ f : Fin a → Fin m, T (∏ j, P (f j)) * (D ^ (n * (b - 1)) * pull p K n Sum.inl (∏ j, A (f j))) := by
      rw [map_sub, hTDH, hTY, mul_sub, Finset.mul_sum]
      have : ∑ f : Fin a → Fin m, D ^ (n * (b - 1)) * (pull p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j))) =
          ∑ f : Fin a → Fin m, T (∏ j, P (f j)) * (D ^ (n * (b - 1)) * pull p K n Sum.inl (∏ j, A (f j))) :=
        Finset.sum_congr rfl fun f _ => by ring
      rw [this]
      ring
    rw [heq]
    refine add_mem ?_ (Submodule.sum_mem _ fun f _ => ?_)
    · refine (mul_le_mul' le_sup_right le_rfl :
        null₀ p K n k' (rel p K n den num) * weightedDegreeLE p _ K 1 k' ≤ (𝒳 ⊔ null₀ p K n k' (rel p K n den num)) * _) ?_
      refine null₀_mul_dLe_mono _ (by rw [hk']; omega) ?_ hT
      have h1 : b + n * N * b ≤ k' := by rw [hk']; omega
      exact_mod_cast h1
    · refine Submodule.mul_mem_mul (le_sup_left (a := 𝒳) (hgen f)) ?_
      refine mem_dLe_of_le (dLe_mul (dLe_pow hD _) (hpullA _ (prod_fin_mem_dLe _ fun j => (hPR (f j)).2.2.2.1))) ?_
      have h1 : n * (b - 1) * N ≤ n * N * b := by
        rw [show n * (b - 1) * N = n * N * (b - 1) by ring]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h3 : n * (b - 1) * N + a * k ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h3
      push_cast at h2 ⊢
      linarith

private theorem pow_nine_le_of_step {A : ℕ} {G G' : ℕ → ℕ} (hG : Step A G G') (x : ℕ) :
    (A + x + 2) ^ 9 ≤ G' x := by
  have hfair : ∀ y, (A + y + 2) ^ (A + 10) ^ 2 ≤ G y := hG.1.2
  have hpos : (A + 10) ^ 2 ≠ 0 := by positivity
  have hid : id ≤ G := fun y =>
    (Nat.le_add_left y A).trans ((Nat.le_succ _).trans ((Nat.le_succ _).trans
      ((Nat.le_self_pow hpos _).trans (hfair y))))
  have h8 : x ≤ G^[8] x := Function.id_le_iterate_of_id_le hid 8 x
  have h9 : G x ≤ G^[9] x := by
    rw [Function.iterate_succ_apply']
    exact hG.1.1 h8
  have hexp : 9 ≤ (A + 10) ^ 2 :=
    (by norm_num : 9 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (Nat.le_add_left 10 A) 2)
  calc (A + x + 2) ^ 9 ≤ (A + x + 2) ^ (A + 10) ^ 2 := Nat.pow_le_pow_right (by omega) hexp
    _ ≤ G x := hfair x
    _ ≤ G^[9] x := h9
    _ ≤ G' x := hG.2 x

private theorem quartic_le_pow_nine {S : ℕ} (hS : 2 ≤ S) :
    4 * S ^ 4 + 5 * S ^ 3 + 10 * S ^ 2 + 4 * S + 2 ≤ S ^ 9 := by
  have h1 : 1 ≤ S := by omega
  have h2 : S ≤ S ^ 2 := by nlinarith
  have h3 : S ^ 2 ≤ S ^ 3 := by nlinarith
  have h4 : S ^ 3 ≤ S ^ 4 := by nlinarith
  have h5 : 32 ≤ S ^ 5 := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ S ^ 5 := Nat.pow_le_pow_left hS 5
  have h9 : S ^ 9 = S ^ 4 * S ^ 5 := by ring
  have h4' : 1 ≤ S ^ 4 := by nlinarith
  rw [h9]
  nlinarith

theorem PolynomialLeaves.killable_holds : Leaf FamilyRetractionWith := by
  intro A G G' hG n N hn
  refine ⟨(n * N + N + 1) * 1, ?_, fun k κ a => ?_⟩
  · refine le_trans ?_ (pow_nine_le_of_step hG (n + N))
    have hS : 2 ≤ A + (n + N) + 2 := by omega
    have hq := quartic_le_pow_nine hS
    have hn' : n ≤ A + (n + N) + 2 := by omega
    have hN' : N ≤ A + (n + N) + 2 := by omega
    have hm : n * N ≤ (A + (n + N) + 2) ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul hn' hN'
    nlinarith
  refine ⟨n * (a * (N + κ + 2 * k + 1) + 1 - 1) + n + a,
    (a * (N + κ + 2 * k + 1) + 1) + n * N * (a * (N + κ + 2 * k + 1) + 1) + (a + n) * N + a * k +
      (n * N + N + 1) * 1, ?_, fun p _ K α β σ _ _ _ _ den num e u τ γ t₀ hden hnum hbar hτ hfam =>
      killable_explicit rational_system_jet_facts N hn k κ a _ rfl p K α β σ den num e u τ γ t₀ hden hnum
        hbar hτ hfam⟩
  refine le_trans ?_ (pow_nine_le_of_step hG (n + N + k + κ + a))
  set S := A + (n + N + k + κ + a) + 2 with hSdef
  have hS : 2 ≤ S := by omega
  have hnS : n ≤ S := by omega
  have hNS : N ≤ S := by omega
  have hkS : k ≤ S := by omega
  have hκS : κ ≤ S := by omega
  have haS : a ≤ S := by omega
  rw [Nat.add_sub_cancel]
  calc n * (a * (N + κ + 2 * k + 1)) + n + a +
        ((a * (N + κ + 2 * k + 1) + 1) + n * N * (a * (N + κ + 2 * k + 1) + 1) + (a + n) * N +
          a * k + (n * N + N + 1) * 1)
      ≤ S * (S * (S + S + 2 * S + 1)) + S + S +
        ((S * (S + S + 2 * S + 1) + 1) + S * S * (S * (S + S + 2 * S + 1) + 1) + (S + S) * S +
          S * S + (S * S + S + 1) * 1) := by gcongr
    _ = 4 * S ^ 4 + 5 * S ^ 3 + 10 * S ^ 2 + 4 * S + 2 := by ring
    _ ≤ S ^ 9 := quartic_le_pow_nine hS

end AbcNumberFields.V.Four
