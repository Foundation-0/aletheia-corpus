/- Reading edition
Expresses entropy and conditional entropy of uniform distributions through logarithms of
fiber sizes, bounds small fibers, and uses these counts to show that no admissible
decomposition of the initial state can exist.
-/

module
public import P.Consequences.S.SumProductProofArchitecture

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2
open Finset Real NumberField IsDedekindDomain
open scoped Pointwise Classical

private lemma entropy_uniform_eq_sum_log {Ω α : Type} (s : Finset Ω) (V : Ω → α) :
    (FiniteDistribution.uniform2 s).partitionEntropy V = ∑ ω ∈ s, (Real.log #s - Real.log #{ω' ∈ s | V ω' = V ω}) / #s := by
  unfold FiniteDistribution.partitionEntropy
  rw [Finset.sum_comp (fun x => (Real.log #s - Real.log #{ω' ∈ s | V ω' = x}) / #s) V]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hx
  have hpos : 0 < #{ω' ∈ s | V ω' = V ω} := Finset.card_pos.mpr ⟨ω, by simp [hω]⟩
  have hs : 0 < #s := Finset.card_pos.mpr ⟨ω, hω⟩
  have hProbEq : (FiniteDistribution.uniform2 s).hProb2 (fun ω' => V ω' = V ω) = #{ω' ∈ s | V ω' = V ω} / #s := by
    simp [FiniteDistribution.hProb2, FiniteDistribution.uniform2, div_eq_mul_inv]
  rw [hProbEq, nsmul_eq_mul, Real.negMulLog, Real.log_div (by positivity) (by positivity)]
  field_simp
  ring

private def fiberSize {Ω β : Type} (s : Finset Ω) (Y : Ω → β) (ω : Ω) : ℕ := #{ω' ∈ s | Y ω' = Y ω}

private lemma cond_entropy_uniform_eq {Ω α β : Type} (s : Finset Ω) (X : Ω → α) (Y : Ω → β) :
    (FiniteDistribution.uniform2 s).condEntropy X Y = (∑ ω ∈ s, (Real.log (fiberSize s Y ω) -
      Real.log (fiberSize s (fun ω => (X ω, Y ω)) ω))) / #s := by
  rw [FiniteDistribution.condEntropy, entropy_uniform_eq_sum_log, entropy_uniform_eq_sum_log, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [fiberSize]
  rw [div_sub_div_same, sub_sub_sub_cancel_left]
  convert rfl using 4
  congr 2
  ext
  simp only [Finset.mem_filter]

private lemma uniform_is_probability {Ω : Type} {s : Finset Ω} (hs : s.Nonempty) : (FiniteDistribution.uniform2 s).IsProbability := by
  have h : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  refine ⟨fun _ => by simp only [FiniteDistribution.uniform2]; positivity, ?_⟩
  simp only [FiniteDistribution.uniform2, Finset.sum_const, nsmul_eq_mul]
  field_simp

private lemma card_small_fibers_le {Ω β : Type} (s : Finset Ω) (t : Finset β) (f : Ω → β)
    (hf : ∀ ω ∈ s, f ω ∈ t) {M : ℝ} (hM : 0 ≤ M) :
    (#{ω ∈ s | (fiberSize s f ω : ℝ) ≤ M} : ℝ) ≤ #t * M := by
  set S := {ω ∈ s | (fiberSize s f ω : ℝ) ≤ M} with hS4
  have hS : ∀ ω ∈ S, f ω ∈ t := fun ω hω => hf ω (Finset.mem_filter.mp hω).1
  rw [Finset.card_eq_sum_card_fiberwise hS, show (#t : ℝ) * M = ∑ _y ∈ t, M by simp]
  push_cast
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases h : ∃ ω ∈ S, f ω = y
  · obtain ⟨ω, hω, rfl⟩ := h
    have hsub : {ω' ∈ S | f ω' = f ω} ⊆ {ω' ∈ s | f ω' = f ω} :=
      Finset.filter_subset_filter _ (Finset.filter_subset _ _)
    exact le_trans (by exact_mod_cast Finset.card_le_card hsub) (Finset.mem_filter.mp hω).2
  · push Not at h
    rw [Finset.filter_false_of_mem h]
    simpa using hM

private lemma transfer_cost_eq_log_sum {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K)))
    (B C : Finset K) (σ : SumProductState K) (hC : (0 : K) ∉ C) :
    σ.transferCost P B C = (∑ ω ∈ σ.A' ×ˢ B ×ˢ C,
      (Real.log (fiberSize (σ.A' ×ˢ B ×ˢ C) (fun ω => (ω.1 + ω.2.1, localBallFamily P σ.n ω.1)) ω) +
        Real.log (fiberSize (σ.A' ×ˢ B ×ˢ C)
          (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) ω) -
        Real.log #C - Real.log #B)) / #(σ.A' ×ˢ B ×ˢ C) := by
  rw [SumProductState.transferCost, SumProductState.extendedGroupLaw, cond_entropy_uniform_eq, cond_entropy_uniform_eq, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ω hω => ?_
  obtain ⟨a₀, b₀, c₀⟩ := ω
  obtain ⟨ha, hb, hc⟩ : a₀ ∈ σ.A' ∧ b₀ ∈ B ∧ c₀ ∈ C := by simpa using hω
  have hc₀ : c₀ ≠ 0 := fun h => hC (h ▸ hc)
  have h1 : fiberSize (σ.A' ×ˢ B ×ˢ C) (fun ω => (ω.1, ω.1 + ω.2.1, localBallFamily P σ.n ω.1)) (a₀, b₀, c₀) = #C := by
    unfold fiberSize
    refine (congrArg Finset.card (?_ : _ = {a₀} ×ˢ {b₀} ×ˢ C)).trans (by simp)
    ext ⟨a, b, c⟩
    simp only [mem_filter, mem_product, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨-, -, hc'⟩, h₁, h₂, -⟩
      subst h₁
      exact ⟨rfl, add_left_cancel h₂, hc'⟩
    · rintro ⟨rfl, rfl, hc'⟩
      exact ⟨⟨ha, hb, hc'⟩, rfl, rfl, rfl⟩
  have h2 : fiberSize (σ.A' ×ˢ B ×ˢ C)
      (fun ω => (ω.2.2, ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) (a₀, b₀, c₀) = #B := by
    unfold fiberSize
    refine (congrArg Finset.card (?_ : _ = {a₀} ×ˢ B ×ˢ {c₀})).trans (by simp)
    ext ⟨a, b, c⟩
    simp only [mem_filter, mem_product, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨-, hb', -⟩, h₁, h₂, -, -⟩
      subst h₁
      exact ⟨mul_right_cancel₀ hc₀ h₂, hb', rfl⟩
    · rintro ⟨rfl, hb', rfl⟩
      exact ⟨⟨ha, hb', hc⟩, rfl, rfl, rfl, rfl⟩
  rw [h1, h2]
  ring

private lemma product_fiber_size_eq {K : Type} [Field K] [NumberField K] (B C : Finset K) (σ : SumProductState K)
    (ω : K × K × K) :
    fiberSize (σ.A' ×ˢ B ×ˢ C) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) ω =
      #B * σ.hRep4 C ω.1 ω.2.2 := by
  have hq : ∀ (s : Setoid K) (x y : K), Quotient.mk s x = Quotient.mk s y ↔ s.r y x :=
    fun s x y => ⟨fun h => Setoid.symm (Quotient.exact h), fun h => Quotient.sound (Setoid.symm h)⟩
  unfold fiberSize SumProductState.hRep4
  rw [← Finset.card_product]
  refine Finset.card_nbij' (fun p => (p.2.1, p.1, p.2.2)) (fun p => (p.2.1, p.1, p.2.2)) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl)
  · rintro ⟨a, b, c⟩ h
    simp only [mem_coe, mem_filter, mem_product, Prod.mk.injEq, hq] at h ⊢
    exact ⟨h.1.2.1, ⟨⟨h.1.1, h.1.2.2⟩, h.2.1, h.2.2.1, h.2.2.2⟩⟩
  · rintro ⟨b, a, c⟩ h
    simp only [mem_coe, mem_filter, mem_product, Prod.mk.injEq, hq] at h ⊢
    exact ⟨⟨h.2.1.1, h.1, h.2.1.2⟩, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

private lemma one_le_fiber_size {Ω β : Type} {s : Finset Ω} (Y : Ω → β) {ω : Ω} (h : ω ∈ s) :
    1 ≤ fiberSize s Y ω :=
  Finset.card_pos.mpr ⟨ω, Finset.mem_filter.mpr ⟨h, rfl⟩⟩

private lemma fiber_size_mono {Ω β γ : Type} {s t : Finset Ω} (hst : s ⊆ t) (Y : Ω → β) (Z : Ω → γ) (ω : Ω)
    (h : ∀ ω' ∈ s, Y ω' = Y ω → Z ω' = Z ω) : fiberSize s Y ω ≤ fiberSize t Z ω :=
  Finset.card_le_card fun ω' hMem205 => by
    rw [Finset.mem_filter] at hMem205 ⊢
    exact ⟨hst hMem205.1, h ω' hMem205.1 hMem205.2⟩

private lemma fiber_size_congr {Ω β γ : Type} {s : Finset Ω} (Y : Ω → β) (Z : Ω → γ) (ω : Ω)
    (h : ∀ ω' ∈ s, Y ω' = Y ω ↔ Z ω' = Z ω) : fiberSize s Y ω = fiberSize s Z ω :=
  congrArg Finset.card (Finset.filter_congr h)

theorem count2 : TransferCostCountingContradiction := by
  unfold TransferCostCountingContradiction
  intro hE η κ R₀ K _ _ P A B C N n₀ baseSetoid L hη hEtaLe hκ hCeilBound hR₀ hA hB hC hNonneg hCNonneg hAN hBN hCN hR hm hmAux hsum hProdCard
    hres hL hdisj hcover hTotalBound2
  have hProdNonempty : (A ×ˢ B ×ˢ C).Nonempty := hA.product (hB.product hC)
  have hProdCardPos : (0 : ℝ) < #(A ×ˢ B ×ˢ C) := by exact_mod_cast hProdNonempty.card_pos
  have hCardTriple : (#(A ×ˢ B ×ˢ C) : ℝ) = #A * #B * #C := by simp [mul_assoc]
  have hACardPos : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  have hBCardPos : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have hCCardPos : (0 : ℝ) < #C := by exact_mod_cast hC.card_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hA.card_pos.trans_le hAN
  have hNPos : (0 : ℝ) < N := by linarith
  set m := Real.log N with hmDef
  have hκη : 0 < κ * η := mul_pos hκ hη
  have hSixtyLe : 60 ≤ κ * η * m := by rw [div_le_iff₀ hκη] at hm; linarith
  have hm0 : 0 < m := by have := div_pos (by norm_num : (0 : ℝ) < 60) hκη; linarith
  have hEtaMPos : 0 < η * m := mul_pos hη hm0
  set T := Real.exp (η * m) / 10 with hTDef
  have hT : 0 < T := by positivity
  have hLogT : Real.log T = η * m - Real.log 10 := by
    rw [hTDef, Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp]
  have hRZeroPos : (0 : ℝ) < R₀ := by exact_mod_cast hR₀
  have hLogTenR : Real.log (10 * R₀) = Real.log 10 + Real.log R₀ := Real.log_mul (by norm_num) hRZeroPos.ne'
  have hLogR0Nonneg : 0 ≤ Real.log R₀ := Real.log_nonneg (by exact_mod_cast hR₀)
  set δ := η * m - Real.log (10 * R₀) with hEtaDef4
  have hδ : 9 / 10 * (η * m) ≤ δ := by rw [hEtaDef4]; linarith
  have hDeltaPos : 0 < δ := by linarith
  have hDeltaLe : δ ≤ Real.log T := by rw [hLogT, hEtaDef4, hLogTenR]; linarith
  have hRpowEq : (N : ℝ) ^ (-η) = Real.exp (-(η * m)) := by
    rw [Real.rpow_def_of_pos hNPos]; congr 1; ring
  have hmem : ∀ ω ∈ A ×ˢ B ×ˢ C, ω.1 ∈ A ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := fun ω h => by simpa using h
  have htop : ∀ x y : K, Quotient.mk (⊤ : Setoid K) x = Quotient.mk ⊤ y := fun _ _ => Quotient.sound trivial
  obtain ⟨sumFiber, hSumFiberDef⟩ : ∃ f : K × K × K → ℕ,
      ∀ ω, f ω = fiberSize (A ×ˢ B ×ˢ C) (fun ω => ω.1 + ω.2.1) ω := ⟨_, fun _ => rfl⟩
  obtain ⟨prodFiber, hProdFiberDef⟩ : ∃ f : K × K × K → ℕ,
      ∀ ω, f ω = fiberSize (A ×ˢ B ×ˢ C) (fun ω => ω.1 * ω.2.2) ω := ⟨_, fun _ => rfl⟩
  obtain ⟨quotProdFiber, hQuotProdFiberDef⟩ : ∃ f : K × K × K → ℕ,
      ∀ ω, f ω = fiberSize (A ×ˢ B ×ˢ C) (fun ω => (Quotient.mk baseSetoid ω.2.2, ω.1 * ω.2.2)) ω := ⟨_, fun _ => rfl⟩
  obtain ⟨localSumFiber, hLocalSumFiberDef⟩ : ∃ f : SumProductState K → K × K × K → ℕ, ∀ τ ω,
      f τ ω = fiberSize (τ.A' ×ˢ B ×ˢ C) (fun ω => (ω.1 + ω.2.1, localBallFamily P τ.n ω.1)) ω := ⟨_, fun _ _ => rfl⟩
  obtain ⟨localProdFiber, hLocalProdFiberDef⟩ : ∃ f : SumProductState K → K × K × K → ℕ, ∀ τ ω,
      f τ ω = fiberSize (τ.A' ×ˢ B ×ˢ C)
        (fun ω => (ω.1 * ω.2.2, Quotient.mk τ.lam ω.1, Quotient.mk τ.mu ω.2.2)) ω := ⟨_, fun _ _ => rfl⟩
  have hSumSplit : ∀ g : K × K × K → ℝ, ∑ ω ∈ A ×ˢ B ×ˢ C, g ω = ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, g ω := by
    intro g
    have hU : A ×ˢ B ×ˢ C = L.biUnion fun τ => τ.A' ×ˢ B ×ˢ C := by
      ext ⟨a, b, c⟩
      simp only [mem_product, mem_biUnion]
      rw [← hcover, mem_biUnion]
      constructor
      · rintro ⟨⟨τ, hτ, ha⟩, hb, hc⟩
        exact ⟨τ, hτ, ha, hb, hc⟩
      · rintro ⟨τ, hτ, ha, hb, hc⟩
        exact ⟨⟨τ, hτ, ha⟩, hb, hc⟩
    rw [hU, Finset.sum_biUnion]
    intro τ hτ τ' hτ' hNe
    exact Finset.disjoint_product.mpr (Or.inl (hdisj hτ hτ' hNe))
  have hsub : ∀ τ ∈ L, τ.A' ×ˢ B ×ˢ C ⊆ A ×ˢ B ×ˢ C :=
    fun τ hτ => Finset.product_subset_product_left (hL τ hτ).1.1
  have hFiberBounds : ∀ τ ∈ L, ∀ ω ∈ τ.A' ×ˢ B ×ˢ C, 1 ≤ localSumFiber τ ω ∧ localSumFiber τ ω ≤ sumFiber ω := by
    intro τ hτ ω hω
    rw [hLocalSumFiberDef, hSumFiberDef]
    exact ⟨one_le_fiber_size _ hω, fiber_size_mono (hsub τ hτ) _ _ ω fun ω' _ h => congrArg Prod.fst h⟩
  have hLocalProdFiberBounds : ∀ τ ∈ L, ∀ ω ∈ τ.A' ×ˢ B ×ˢ C, 1 ≤ localProdFiber τ ω ∧ localProdFiber τ ω ≤ prodFiber ω := by
    intro τ hτ ω hω
    rw [hLocalProdFiberDef, hProdFiberDef]
    exact ⟨one_le_fiber_size _ hω, fiber_size_mono (hsub τ hτ) _ _ ω fun ω' _ h => congrArg Prod.fst h⟩
  have hLocalLe : ∀ τ ∈ L, τ.IsSeparated2 P → ∀ ω ∈ τ.A' ×ˢ B ×ˢ C, localSumFiber τ ω ≤ #C := by
    intro τ hτ hd ω hω
    obtain ⟨a₀, b₀, c₀⟩ := ω
    obtain ⟨ha, hb, hc⟩ : a₀ ∈ τ.A' ∧ b₀ ∈ B ∧ c₀ ∈ C := by simpa using hω
    rw [hLocalSumFiberDef]
    unfold fiberSize
    refine (Finset.card_le_card (?_ : _ ⊆ {a₀} ×ˢ {b₀} ×ˢ C)).trans (by simp)
    rintro ⟨a, b, c⟩ h
    simp only [mem_filter, mem_product, mem_singleton, Prod.mk.injEq] at h ⊢
    have hAEq : a = a₀ := hd a h.1.1 a₀ ha h.2.2
    subst hAEq
    exact ⟨rfl, add_left_cancel h.2.1, h.1.2.2⟩
  have hrx : ∀ τ ∈ L, ∀ ω, localProdFiber τ ω = #B * τ.hRep4 C ω.1 ω.2.2 := fun τ _ ω => by
    rw [hLocalProdFiberDef, product_fiber_size_eq]
  have hstart : (SumProductState.initialState3 A n₀ baseSetoid).transferCost P B C = (∑ ω ∈ A ×ˢ B ×ˢ C, (Real.log (sumFiber ω) +
      Real.log (quotProdFiber ω) - Real.log #C - Real.log #B)) / #(A ×ˢ B ×ˢ C) := by
    rw [transfer_cost_eq_log_sum P B C _ hCNonneg]
    simp only [SumProductState.initialState3]
    congr 1
    refine Finset.sum_congr rfl fun ω hω => ?_
    rw [hSumFiberDef, hQuotProdFiberDef, fiber_size_congr (fun ω => (ω.1 + ω.2.1, localBallFamily P n₀ ω.1)) (fun ω => ω.1 + ω.2.1) ω,
      fiber_size_congr (fun ω => (ω.1 * ω.2.2, Quotient.mk (⊤ : Setoid K) ω.1, Quotient.mk baseSetoid ω.2.2))
        (fun ω => (Quotient.mk baseSetoid ω.2.2, ω.1 * ω.2.2)) ω]
    · intro ω' _
      simp only [Prod.mk.injEq, htop ω'.1 ω.1, true_and]
      exact and_comm
    · intro ω' hMem205
      simp only [Prod.mk.injEq, hres ω'.1 (hmem ω' hMem205).1 ω.1 (hmem ω hω).1, and_true]
  have hWeightedSum : ∑ τ ∈ L, (#τ.A' / #A : ℝ) * τ.transferCost P B C = (∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C,
      (Real.log (localSumFiber τ ω) + Real.log (localProdFiber τ ω) - Real.log #C - Real.log #B)) / #(A ×ˢ B ×ˢ C) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    rw [transfer_cost_eq_log_sum P B C τ hCNonneg]
    simp only [← hLocalSumFiberDef, ← hLocalProdFiberDef]
    have hA' : (0 : ℝ) < #τ.A' := by exact_mod_cast (hL τ hτ).1.2.1.card_pos
    simp only [card_product, Nat.cast_mul]
    field_simp
  rw [cond_entropy_uniform_eq] at hmAux
  simp only [← hProdFiberDef, ← hQuotProdFiberDef] at hmAux
  have hSixM : (SumProductState.initialState3 A n₀ baseSetoid).distancePotential P B C ≤ 6 * m := by
    have hP := uniform_is_probability hProdNonempty
    have hb : ∀ {α β : Type} (X : K × K × K → α) (Y : K × K × K → β) (t : Finset α) (M : ℝ),
        (∀ ω ∈ A ×ˢ B ×ˢ C, X ω ∈ t) → (#t : ℝ) ≤ M →
        (FiniteDistribution.uniform2 (A ×ˢ B ×ˢ C)).condEntropy X Y ≤ Real.log M := by
      intro α β X Y t M hX hM
      obtain ⟨-, h1, h2, -⟩ := hE (FiniteDistribution.uniform2 (A ×ˢ B ×ˢ C)) X Y Y hP
      have hsub : (A ×ˢ B ×ˢ C).image X ⊆ t := by
        intro x hx
        obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hx
        exact hX ω hω
      have hpos : (0 : ℝ) < #((A ×ˢ B ×ˢ C).image X) := by exact_mod_cast (hProdNonempty.image X).card_pos
      refine h1.trans (h2.trans (Real.log_le_log hpos ?_))
      exact (by exact_mod_cast Finset.card_le_card hsub : (#((A ×ˢ B ×ˢ C).image X) : ℝ) ≤ #t).trans hM
    have hACard : (#A : ℝ) ≤ N := by exact_mod_cast hAN
    have hBCard : (#B : ℝ) ≤ N := by exact_mod_cast hBN
    have hCCard : (#C : ℝ) ≤ N := by exact_mod_cast hCN
    have hAC : (#(A * C) : ℝ) ≤ N * N := by
      calc (#(A * C) : ℝ) ≤ #A * #C := by exact_mod_cast Finset.card_mul_le
        _ ≤ N * N := by gcongr
    have hLogNSq : Real.log (N * N) = 2 * m := by rw [Real.log_mul hNPos.ne' hNPos.ne']; ring
    unfold SumProductState.distancePotential SumProductState.extendedGroupLaw
    simp only [SumProductState.initialState3]
    have t1 := hb (fun ω => ω.1) (fun ω => localBallFamily P n₀ ω.1) A N (fun ω h => (hmem ω h).1) hACard
    have t2 := hb (fun ω => ω.2.1) (fun ω => localBallFamily P n₀ ω.2.1) B N (fun ω h => (hmem ω h).2.1) hBCard
    have hBoundA := hb (fun ω => ω.1) (fun ω => Quotient.mk (⊤ : Setoid K) ω.1) A N (fun ω h => (hmem ω h).1) hACard
    have hBoundC := hb (fun ω => ω.2.2) (fun ω => Quotient.mk baseSetoid ω.2.2) C N (fun ω h => (hmem ω h).2.2) hCCard
    have hBoundAC := hb (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk (Setoid.comap Prod.snd baseSetoid) (ω.1, ω.2.2)) (A * C)
      (N * N) (fun ω h => Finset.mul_mem_mul (hmem ω h).1 (hmem ω h).2.2) hAC
    rw [hLogNSq] at hBoundAC
    linarith
  have hSmallCount : (#{ω ∈ A ×ˢ B ×ˢ C | (sumFiber ω : ℝ) ≤ #C * T} : ℝ) ≤ #(A ×ˢ B ×ˢ C) / 10 := by
    simp only [hSumFiberDef]
    refine (card_small_fibers_le _ (A + B) _
      (fun ω hω => Finset.add_mem_add (hmem ω hω).1 (hmem ω hω).2.1) (by positivity)).trans ?_
    rw [hCardTriple]
    calc (#(A + B) : ℝ) * (#C * T) ≤ (#A * #B * (N : ℝ) ^ (-η)) * (#C * T) :=
          mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = #A * #B * #C * (Real.exp (-(η * m)) * Real.exp (η * m)) / 10 := by rw [hRpowEq, hTDef]; ring
      _ = #A * #B * #C / 10 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hSmallProdBound : (#{ω ∈ A ×ˢ B ×ˢ C | (prodFiber ω : ℝ) ≤ #B * T} : ℝ) ≤ #(A ×ˢ B ×ˢ C) / 10 := by
    simp only [hProdFiberDef]
    refine (card_small_fibers_le _ (A * C) _
      (fun ω hω => Finset.mul_mem_mul (hmem ω hω).1 (hmem ω hω).2.2) (by positivity)).trans ?_
    rw [hCardTriple]
    calc (#(A * C) : ℝ) * (#B * T) ≤ (#A * #C * (N : ℝ) ^ (-η)) * (#B * T) :=
          mul_le_mul_of_nonneg_right hProdCard (by positivity)
      _ = #A * #B * #C * (Real.exp (-(η * m)) * Real.exp (η * m)) / 10 := by rw [hRpowEq, hTDef]; ring
      _ = #A * #B * #C / 10 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hLogMono2 : ∀ {x y : ℕ}, 1 ≤ x → x ≤ y → Real.log x ≤ Real.log y := fun hx hxy =>
    Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast hxy)
  have he : ∀ τ ∈ L, ∀ ω ∈ τ.A' ×ˢ B ×ˢ C, 0 ≤ Real.log (sumFiber ω) - Real.log (localSumFiber τ ω) ∧
      0 ≤ Real.log (prodFiber ω) - Real.log (localProdFiber τ ω) := fun τ hτ ω hω =>
    ⟨sub_nonneg.mpr (hLogMono2 (hFiberBounds τ hτ ω hω).1 (hFiberBounds τ hτ ω hω).2),
      sub_nonneg.mpr (hLogMono2 (hLocalProdFiberBounds τ hτ ω hω).1 (hLocalProdFiberBounds τ hτ ω hω).2)⟩
  have hCardLe : ∀ τ ∈ L, (#(τ.A' ×ˢ B ×ˢ C) : ℝ) ≤ ∑ ω ∈ τ.A' ×ˢ B ×ˢ C,
      ((if (sumFiber ω : ℝ) ≤ #C * T then (1 : ℝ) else 0) + 2 * (if (prodFiber ω : ℝ) ≤ #B * T then (1 : ℝ) else 0) +
        2 / δ * ((Real.log (sumFiber ω) - Real.log (localSumFiber τ ω)) +
          (Real.log (prodFiber ω) - Real.log (localProdFiber τ ω)))) := by
    intro τ hτ
    have hg1 : ∀ ω, 0 ≤ (if (sumFiber ω : ℝ) ≤ #C * T then (1 : ℝ) else 0) := fun ω => by split_ifs <;> norm_num
    have hg2 : ∀ ω, 0 ≤ (if (prodFiber ω : ℝ) ≤ #B * T then (1 : ℝ) else 0) := fun ω => by split_ifs <;> norm_num
    rcases (hL τ hτ).2.2 with hd | hx
    · rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_le_sum fun ω hω => ?_
      obtain ⟨he1, hBound138⟩ := he τ hτ ω hω
      have hpos : 0 ≤ 2 / δ * ((Real.log (sumFiber ω) - Real.log (localSumFiber τ ω)) +
          (Real.log (prodFiber ω) - Real.log (localProdFiber τ ω))) := by positivity
      by_cases h1 : (sumFiber ω : ℝ) ≤ #C * T
      · simp only [h1, ↓reduceIte]
        linarith [hg2 ω]
      · push Not at h1
        have hLogLt4 : Real.log (#C * T) < Real.log (sumFiber ω) := Real.log_lt_log (by positivity) h1
        rw [Real.log_mul hCCardPos.ne' hT.ne'] at hLogLt4
        have hLocalLogLe : Real.log (localSumFiber τ ω) ≤ Real.log #C := hLogMono2 (hFiberBounds τ hτ ω hω).1 (hLocalLe τ hτ hd ω hω)
        have hDeltaMul : δ ≤ (Real.log (sumFiber ω) - Real.log (localSumFiber τ ω)) +
            (Real.log (prodFiber ω) - Real.log (localProdFiber τ ω)) := by linarith
        have h2 : 2 ≤ 2 / δ * ((Real.log (sumFiber ω) - Real.log (localSumFiber τ ω)) +
            (Real.log (prodFiber ω) - Real.log (localProdFiber τ ω))) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hDeltaPos]
          linarith
        linarith [hg1 ω, hg2 ω]
    · have hx' : (#(τ.A' ×ˢ B ×ˢ C) : ℝ) ≤
          2 * #{ω ∈ τ.A' ×ˢ B ×ˢ C | τ.hRep4 C ω.1 ω.2.2 < R₀} := by
        rw [card_product, card_product, ← mul_assoc]
        exact_mod_cast hx
      refine hx'.trans ?_
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
      have hnn : ∀ ω ∈ τ.A' ×ˢ B ×ˢ C, 0 ≤ 2 * ((if (prodFiber ω : ℝ) ≤ #B * T then (1 : ℝ) else 0) +
          1 / δ * ((Real.log (sumFiber ω) - Real.log (localSumFiber τ ω)) +
            (Real.log (prodFiber ω) - Real.log (localProdFiber τ ω)))) := fun ω hω => by
        obtain ⟨he1, hBound138⟩ := he τ hτ ω hω
        have := hg2 ω
        positivity
      calc ∑ ω ∈ τ.A' ×ˢ B ×ˢ C with τ.hRep4 C ω.1 ω.2.2 < R₀, 2 * ((1 : ℕ) : ℝ)
          ≤ ∑ ω ∈ τ.A' ×ˢ B ×ˢ C with τ.hRep4 C ω.1 ω.2.2 < R₀,
              2 * ((if (prodFiber ω : ℝ) ≤ #B * T then (1 : ℝ) else 0) +
                1 / δ * ((Real.log (sumFiber ω) - Real.log (localSumFiber τ ω)) +
                  (Real.log (prodFiber ω) - Real.log (localProdFiber τ ω)))) := by
            refine Finset.sum_le_sum fun ω hMem205 => ?_
            obtain ⟨hω, hlt⟩ := Finset.mem_filter.mp hMem205
            obtain ⟨he1, hBound138⟩ := he τ hτ ω hω
            have hpos : 0 ≤ 1 / δ * ((Real.log (sumFiber ω) - Real.log (localSumFiber τ ω)) +
                (Real.log (prodFiber ω) - Real.log (localProdFiber τ ω))) := by positivity
            by_cases h2 : (prodFiber ω : ℝ) ≤ #B * T
            · simp only [h2, ↓reduceIte]
              push_cast
              linarith
            · push Not at h2
              have hLogLt4 : Real.log (#B * T) < Real.log (prodFiber ω) := Real.log_lt_log (by positivity) h2
              rw [Real.log_mul hBCardPos.ne' hT.ne'] at hLogLt4
              have hlt' : (localProdFiber τ ω : ℝ) < #B * R₀ := by
                rw [hrx τ hτ ω]
                push_cast
                exact mul_lt_mul_of_pos_left (by exact_mod_cast hlt) hBCardPos
              have hLocalLogLe : Real.log (localProdFiber τ ω) < Real.log (#B * R₀) :=
                Real.log_lt_log (by exact_mod_cast (hLocalProdFiberBounds τ hτ ω hω).1) hlt'
              rw [Real.log_mul hBCardPos.ne' hRZeroPos.ne'] at hLocalLogLe
              have hDeltaMul : δ ≤ (Real.log (sumFiber ω) - Real.log (localSumFiber τ ω)) +
                  (Real.log (prodFiber ω) - Real.log (localProdFiber τ ω)) := by
                rw [hEtaDef4, hLogTenR]
                linarith
              have h3 : 1 ≤ 1 / δ * ((Real.log (sumFiber ω) - Real.log (localSumFiber τ ω)) +
                  (Real.log (prodFiber ω) - Real.log (localProdFiber τ ω))) := by
                rw [div_mul_eq_mul_div, le_div_iff₀ hDeltaPos]
                linarith
              push_cast
              linarith [hg2 ω]
        _ ≤ ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, 2 * ((if (prodFiber ω : ℝ) ≤ #B * T then (1 : ℝ) else 0) +
                1 / δ * ((Real.log (sumFiber ω) - Real.log (localSumFiber τ ω)) +
                  (Real.log (prodFiber ω) - Real.log (localProdFiber τ ω)))) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ω hω _ => hnn ω hω
        _ ≤ _ := by
            refine Finset.sum_le_sum fun ω _ => ?_
            rw [mul_add, ← mul_assoc, mul_one_div]
            linarith [hg1 ω]
  have hCardSplit : (#(A ×ˢ B ×ˢ C) : ℝ) ≤ #(A ×ˢ B ×ˢ C) / 10 + 2 * (#(A ×ˢ B ×ˢ C) / 10) +
      2 / δ * ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, ((Real.log (sumFiber ω) - Real.log (localSumFiber τ ω)) +
        (Real.log (prodFiber ω) - Real.log (localProdFiber τ ω))) := by
    have h1 : ∑ ω ∈ A ×ˢ B ×ˢ C, (if (sumFiber ω : ℝ) ≤ #C * T then (1 : ℝ) else 0) ≤ #(A ×ˢ B ×ˢ C) / 10 := by
      rw [Finset.sum_boole]
      exact hSmallCount
    have h2 : ∑ ω ∈ A ×ˢ B ×ˢ C, (if (prodFiber ω : ℝ) ≤ #B * T then (1 : ℝ) else 0) ≤ #(A ×ˢ B ×ˢ C) / 10 := by
      rw [Finset.sum_boole]
      exact hSmallProdBound
    rw [hSumSplit] at h1 h2
    calc (#(A ×ˢ B ×ˢ C) : ℝ) = ∑ τ ∈ L, (#(τ.A' ×ˢ B ×ˢ C) : ℝ) := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum, hSumSplit]
          simp
      _ ≤ _ := Finset.sum_le_sum hCardLe
      _ = ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, (if (sumFiber ω : ℝ) ≤ #C * T then (1 : ℝ) else 0) +
          2 * ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, (if (prodFiber ω : ℝ) ≤ #B * T then (1 : ℝ) else 0) +
          2 / δ * ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, ((Real.log (sumFiber ω) - Real.log (localSumFiber τ ω)) +
            (Real.log (prodFiber ω) - Real.log (localProdFiber τ ω))) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      _ ≤ _ := by gcongr
  have hLogSum : ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, ((Real.log (sumFiber ω) - Real.log (localSumFiber τ ω)) +
        (Real.log (prodFiber ω) - Real.log (localProdFiber τ ω))) =
      ∑ ω ∈ A ×ˢ B ×ˢ C, (Real.log (sumFiber ω) + Real.log (quotProdFiber ω) - Real.log #C - Real.log #B) -
      ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C,
        (Real.log (localSumFiber τ ω) + Real.log (localProdFiber τ ω) - Real.log #C - Real.log #B) +
      ∑ ω ∈ A ×ˢ B ×ˢ C, (Real.log (prodFiber ω) - Real.log (quotProdFiber ω)) := by
    rw [hSumSplit (fun ω => Real.log (sumFiber ω) + Real.log (quotProdFiber ω) - Real.log #C - Real.log #B),
      hSumSplit (fun ω => Real.log (prodFiber ω) - Real.log (quotProdFiber ω)), ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    ring
  rw [hstart, hWeightedSum] at hTotalBound2
  set S := ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, ((Real.log (sumFiber ω) - Real.log (localSumFiber τ ω)) +
    (Real.log (prodFiber ω) - Real.log (localProdFiber τ ω))) with hS4
  have hScaledEntropy : η / 70 * (SumProductState.initialState3 A n₀ baseSetoid).distancePotential P B C ≤ η / 70 * (6 * m) :=
    mul_le_mul_of_nonneg_left hSixM (by positivity)
  have hAvgBound3 : S / #(A ×ˢ B ×ˢ C) ≤ η * m / 10 + 4 * Real.log 2 / κ := by
    rw [hLogSum, add_div, sub_div]
    linarith
  have hS : S ≤ #(A ×ˢ B ×ˢ C) * (η * m / 10 + 4 * Real.log 2 / κ) := by
    rw [div_le_iff₀ hProdCardPos] at hAvgBound3
    linarith
  have h1 : 7 / 10 * #(A ×ˢ B ×ˢ C) ≤ 2 / δ * (#(A ×ˢ B ×ˢ C) * (η * m / 10 + 4 * Real.log 2 / κ)) :=
    (by linarith : 7 / 10 * (#(A ×ˢ B ×ˢ C) : ℝ) ≤ 2 / δ * S).trans
      (mul_le_mul_of_nonneg_left hS (by positivity))
  have h3 : 7 / 10 * δ ≤ 2 * (η * m / 10 + 4 * Real.log 2 / κ) := by
    have hSevenTenths : (#(A ×ˢ B ×ˢ C) : ℝ) * (7 / 10) ≤
        #(A ×ˢ B ×ˢ C) * (2 * (η * m / 10 + 4 * Real.log 2 / κ) / δ) := by
      calc _ = 7 / 10 * (#(A ×ˢ B ×ˢ C) : ℝ) := by ring
        _ ≤ _ := h1
        _ = _ := by ring
    have := le_of_mul_le_mul_left hSevenTenths hProdCardPos
    rwa [le_div_iff₀ hDeltaPos] at this
  have h5 := mul_le_mul_of_nonneg_right h3 hκ.le
  have hKappaIdent : 2 * (η * m / 10 + 4 * Real.log 2 / κ) * κ = η * m * κ / 5 + 8 * Real.log 2 := by
    field_simp
    ring
  have h7 : 9 / 10 * (η * m) * κ ≤ δ * κ := mul_le_mul_of_nonneg_right hδ hκ.le
  have hComm : κ * η * m = η * m * κ := by ring
  have hLogTwoLt : Real.log 2 < 0.7 := by have := Real.log_two_lt_d9; linarith
  linarith

end ArithmeticResults.SumProduct2
