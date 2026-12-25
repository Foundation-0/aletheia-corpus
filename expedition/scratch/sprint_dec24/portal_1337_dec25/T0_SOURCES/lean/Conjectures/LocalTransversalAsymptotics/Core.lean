import Conjectures.LocalTransversalAsymptotics.Incidence

/-!
# Cores and the negligible cost lemma

This is Section 2 of the written proof.  The maximality argument over subsequences is replaced
by two rounds of a finite augmentation procedure.
-/

set_option linter.unusedSectionVars false

namespace LocalTransversalAsymptotics

open Finset

variable {V : Type*} [DecidableEq V]

/-- Edges avoiding `X` miss at most `e * k` points of `W`. -/
def Adm (A : Set (Finset V)) (k : ℕ) (X W : Finset V) (e : ℝ) : Prop :=
  ∀ E ∈ A, Disjoint E X → ((W \ E).card : ℝ) ≤ e * k

/-- No small enlargement of `X` forces many further points. -/
def Maxi (A : Set (Finset V)) (k T : ℕ) (X W : Finset V) (ρ σ : ℝ) : Prop :=
  ∀ P B : Finset V, (P.card : ℝ) ≤ σ * T → Disjoint B W → ρ * k ≤ (B.card : ℝ) →
    ∃ E ∈ A, Disjoint E (X ∪ P) ∧ σ * k ≤ ((B \ E).card : ℝ)

theorem augment {A : Set (Finset V)} {k T : ℕ} {θ ρ σ : ℝ} (hσ : 0 ≤ σ)
    (hA : RankLE A k) (hN : NoCover A (θ * T)) :
    ∀ (n : ℕ) (X W : Finset V) (e : ℝ), Adm A k X W e → (X.card : ℝ) + n * (σ * T) ≤ θ * T →
      0 ≤ e → e + n * σ ≤ 1 → 2 * (k : ℝ) < W.card + n * (ρ * k) →
      ∃ X' W' : Finset V, X ⊆ X' ∧ W ⊆ W' ∧ (X'.card : ℝ) ≤ X.card + n * (σ * T) ∧
        Adm A k X' W' (e + n * σ) ∧ Maxi A k T X' W' ρ σ := by
  intro n
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  induction n with
  | zero =>
    intro X W e hAdm hX he he1 h2
    simp only [CharP.cast_eq_zero, zero_mul, add_zero] at hX he1 h2
    obtain ⟨E, hE, hd⟩ := hN X hX
    have h1 := hAdm E hE hd
    have h3 : (W.card : ℝ) ≤ (W \ E).card + E.card := by
      have h4 := card_le_card_sdiff_add_card (s := W) (t := E)
      exact_mod_cast h4
    have h5 : (E.card : ℝ) ≤ k := by exact_mod_cast hA E hE
    have h6 := mul_le_mul_of_nonneg_right he1 hk0
    linarith
  | succ n ih =>
    intro X W e hAdm hX he he1 h2
    have hnσ : 0 ≤ (n : ℝ) * σ := mul_nonneg (Nat.cast_nonneg n) hσ
    have hnσT : 0 ≤ (n : ℝ) * (σ * T) :=
      mul_nonneg (Nat.cast_nonneg n) (mul_nonneg hσ (Nat.cast_nonneg T))
    push_cast at hX he1 h2 ⊢
    by_cases hmax : Maxi A k T X W ρ σ
    · refine ⟨X, W, Subset.rfl, Subset.rfl, ?_, ?_, hmax⟩
      · have : 0 ≤ ((n : ℝ) + 1) * (σ * T) := by
          have := mul_nonneg hσ (Nat.cast_nonneg (α := ℝ) T)
          positivity
        linarith
      · intro E hE hd
        refine (hAdm E hE hd).trans (mul_le_mul_of_nonneg_right ?_ hk0)
        have : 0 ≤ ((n : ℝ) + 1) * σ := by positivity
        linarith
    · unfold Maxi at hmax
      push Not at hmax
      obtain ⟨P, B, hP, hBW, hB, hmiss⟩ := hmax
      have hXP : ((X ∪ P).card : ℝ) ≤ X.card + σ * T := by
        have h1 : ((X ∪ P).card : ℝ) ≤ X.card + P.card := by exact_mod_cast card_union_le X P
        linarith
      have hWB : ((W ∪ B).card : ℝ) = W.card + B.card := by
        exact_mod_cast card_union_of_disjoint hBW.symm
      have hAdm' : Adm A k (X ∪ P) (W ∪ B) (e + σ) := by
        intro E hE hd
        have h1 := hmiss E hE hd
        rw [disjoint_union_right] at hd
        have h3 := hAdm E hE hd.1
        have h4 : (((W ∪ B) \ E).card : ℝ) ≤ (W \ E).card + (B \ E).card := by
          rw [union_sdiff_distrib]
          exact_mod_cast card_union_le _ _
        linarith
      obtain ⟨X', W', hXX, hWW, hX', hAdm'', hM⟩ := ih (X ∪ P) (W ∪ B) (e + σ) hAdm'
        (by linarith) (by linarith) (by linarith) (by rw [hWB]; linarith)
      refine ⟨X', W', subset_union_left.trans hXX, subset_union_left.trans hWW, by linarith,
        ?_, hM⟩
      intro E hE hd
      refine (hAdm'' E hE hd).trans_eq ?_
      ring

theorem Maxi.grow {A : Set (Finset V)} {k T : ℕ} {X W X' W' : Finset V} {ρ σ : ℝ}
    (h : Maxi A k T X W ρ σ) (hσ : 0 ≤ σ) (hX : X ⊆ X') (hW : W ⊆ W')
    (hsize : (X'.card : ℝ) ≤ X.card + σ / 2 * T) : Maxi A k T X' W' ρ (σ / 2) := by
  intro P B hP hBW hB
  have hsd : ((X' \ X).card : ℝ) = X'.card - X.card := by
    rw [card_sdiff_of_subset hX, Nat.cast_sub (card_le_card hX)]
  have hP' : ((P ∪ X' \ X).card : ℝ) ≤ σ * T := by
    have h1 : ((P ∪ X' \ X).card : ℝ) ≤ P.card + (X' \ X).card := by
      exact_mod_cast card_union_le _ _
    linarith
  obtain ⟨E, hE, hd, hm⟩ := h _ B hP' (hBW.mono_right hW) hB
  refine ⟨E, hE, hd.mono_right fun x hx => ?_,
    le_trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg k)) hm⟩
  rcases mem_union.1 hx with hx | hx
  · by_cases h : x ∈ X
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_union_right _ (mem_sdiff.2 ⟨hx, h⟩))
  · exact mem_union_right _ (mem_union_left _ hx)

/-- Lift a cost in the family avoiding `P`. -/
theorem Cost.lift {A : Set (Finset V)} {P : Finset V} {c : ℝ} {F H : Finset V → Prop}
    (h : Cost (avoid A P) c F) (hH : ∀ t, H t → ∃ Q ⊆ P, F (t \ Q)) : Cost A c H := by
  obtain ⟨G, h1, h2, h3⟩ := h
  refine ⟨G, fun E hE => (h1 E hE).1, h2, fun t ht => ?_⟩
  obtain ⟨Q, hQ, hF⟩ := hH t ht
  obtain ⟨E, hE, hd⟩ := h3 _ hF
  refine ⟨E, hE, disjoint_left.2 fun x hxE hxt => ?_⟩
  by_cases hx : x ∈ Q
  · exact disjoint_left.1 (h1 E hE).2 hxE (hQ hx)
  · exact disjoint_left.1 hd hxE (mem_sdiff.2 ⟨hxt, hx⟩)

/-- The negligible cost lemma, for the sets meeting a prescribed `Z`. -/
def CoreAt (m : ℕ) : Prop :=
  ∀ M θ ε : ℝ, 1 ≤ M → 0 < θ → θ ≤ 1 → 0 < ε → ε ≤ 1 → Ev fun T k =>
    ∀ (V : Type) [DecidableEq V] (A : Set (Finset V)), RankLE A k → NoCover A (θ * T) →
      ∃ X W : Finset V, (X.card : ℝ) ≤ ε * T ∧ (W.card : ℝ) ≤ 2 * k ∧ Adm A k X W ε ∧
        ∀ Z : Finset V, Disjoint Z W → (Z.card : ℝ) ≤ M * k →
          Cost A (ε * ((k : ℝ) / T) ^ m) fun t => t.card ≤ m ∧ ¬ Disjoint t Z

theorem coreAt_zero : CoreAt 0 := by
  intro M θ ε _ _ _ hε _
  refine Ev.of 0 0 fun T k _ _ V _ A _ _ => ⟨∅, ∅, ?_, ?_, ?_, fun Z _ _ => ?_⟩
  · simpa using mul_nonneg hε.le (Nat.cast_nonneg T)
  · simp
  · intro E _ _
    simpa using mul_nonneg hε.le (Nat.cast_nonneg k)
  · refine ⟨∅, by simp, by simpa using hε.le, fun t ht => ?_⟩
    rw [card_eq_zero.1 (Nat.le_zero.1 ht.1)] at ht
    exact absurd (disjoint_empty_left Z) ht.2

set_option maxHeartbeats 1000000 in
theorem coreAt_succ (r : ℕ) (IH : CoreAt r) : CoreAt (r + 1) := by
  intro M θ ε hM hθ hθ1 hε hε1
  obtain ⟨C1, hC1, E1⟩ := elementary r (θ / 2) (by linarith)
  obtain ⟨C2, hC2, E2⟩ := elementary (r - 1) (θ / 2) (by linarith)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = ε * θ / (64 * (C1 + 1)) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  obtain ⟨n1, hn1⟩ : ∃ n : ℕ, n = ⌊2 / ρ⌋₊ + 1 := ⟨_, rfl⟩
  have hn1pos : (0 : ℝ) < n1 := by rw [hn1]; positivity
  have hn1ρ : 2 < (n1 : ℝ) * ρ := by
    have := Nat.lt_floor_add_one (2 / ρ)
    rw [div_lt_iff₀ hρ0] at this
    rw [hn1]; push_cast; exact this
  obtain ⟨σ1, hσ1⟩ : ∃ σ : ℝ, σ = min ε θ / (4 * n1) := ⟨_, rfl⟩
  have hmin : 0 < min ε θ := lt_min hε hθ
  have hσ10 : 0 < σ1 := by rw [hσ1]; positivity
  have hn1σ : (n1 : ℝ) * σ1 = min ε θ / 4 := by rw [hσ1]; field_simp
  obtain ⟨nL, hnL⟩ : ∃ n : ℕ, n = ⌊M / (σ1 / 2)⌋₊ + 1 := ⟨_, rfl⟩
  have hnLσ : M ≤ (nL : ℝ) * (σ1 / 2) := by
    have := Nat.lt_floor_add_one (M / (σ1 / 2))
    rw [div_lt_iff₀ (by positivity)] at this
    rw [hnL]; push_cast; exact this.le
  have hM1 : (1 : ℝ) ≤ nL := by
    rw [hnL]; push_cast
    have : (0 : ℝ) ≤ (⌊M / (σ1 / 2)⌋₊ : ℝ) := Nat.cast_nonneg _
    linarith
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = ε / (4 * (C2 + 1)) := ⟨_, rfl⟩
  have hβ0 : 0 < β := by rw [hβ]; positivity
  obtain ⟨ρ', hρ'0, hinc⟩ := cover_incidences θ M nL β hθ hθ1 hM hM1 hβ0
  obtain ⟨n2, hn2⟩ : ∃ n : ℕ, n = ⌊2 / ρ'⌋₊ + 1 := ⟨_, rfl⟩
  have hn2pos : (0 : ℝ) < n2 := by rw [hn2]; positivity
  have hn2ρ : 2 < (n2 : ℝ) * ρ' := by
    have := Nat.lt_floor_add_one (2 / ρ')
    rw [div_lt_iff₀ hρ'0] at this
    rw [hn2]; push_cast; exact this
  obtain ⟨σ2, hσ2⟩ : ∃ σ : ℝ, σ = min σ1 (min ε θ) / (4 * n2) := ⟨_, rfl⟩
  have hσ20 : 0 < σ2 := by
    rw [hσ2]; exact div_pos (lt_min hσ10 hmin) (by positivity)
  have hn2σ : (n2 : ℝ) * σ2 = min σ1 (min ε θ) / 4 := by rw [hσ2]; field_simp
  obtain ⟨L0, hL0⟩ := hinc σ2 hσ20
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = max L0 (max ⌈4 / θ⌉₊ 1) := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by rw [hL]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hLθ : 4 / θ ≤ L := le_trans (Nat.le_ceil _)
    (by rw [hL]; exact_mod_cast le_trans (le_max_left _ 1) (le_max_right L0 _))
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL1
  obtain ⟨εs, hεs⟩ : ∃ e : ℝ, e = min (ε / (12 * nL * L)) (1 / (2 * L)) := ⟨_, rfl⟩
  have hnLpos : (0 : ℝ) < nL := by linarith
  have hεs0 : 0 < εs := by rw [hεs]; exact lt_min (by positivity) (by positivity)
  have hεsε : εs * (12 * nL * L) ≤ ε := by
    have h : εs ≤ ε / (12 * nL * L) := by rw [hεs]; exact min_le_left _ _
    rwa [le_div_iff₀ (by positivity)] at h
  have hεsL : εs * (2 * L) ≤ 1 := by
    have h : εs ≤ 1 / (2 * L) := by rw [hεs]; exact min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at h
  have hεs1 : εs ≤ 1 := by
    have h1 : (1 : ℝ) ≤ L := by exact_mod_cast hL1
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 * L by linarith) hεs0.le
    linarith
  have E3 := IH M (θ / 2) εs hM (by linarith) (by linarith) hεs0 hεs1
  have E4 := hL0 L (by rw [hL]; exact le_max_left _ _)
  refine (E1.and (E2.and (E3.and (E4.and (Ev.large (max (8 / θ) L)
    (max (max 1 (8 * C1 / ε)) (8 * nL / ε))))))).mono ?_
  rintro T k ⟨h1, h2, h3, h4, hT, hq, hT1⟩ V _ A hA hN
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = (k : ℝ) / T := ⟨_, rfl⟩
  rw [← hqdef] at hq ⊢
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT1
  have hkq : (k : ℝ) = q * T := by rw [hqdef, div_mul_cancel₀ _ hTpos.ne']
  have hq1 : 1 ≤ q := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hq
  have hqC : 8 * C1 / ε ≤ q := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hq
  have hqn : 8 * nL / ε ≤ q := le_trans (le_max_right _ _) hq
  have hq0 : 0 < q := by linarith
  have hθT : 8 ≤ θ * T := by
    have := mul_le_mul_of_nonneg_left (le_trans (le_max_left _ _) hT) hθ.le
    rwa [mul_div_cancel₀ _ hθ.ne'] at this
  have hTL : (L : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hkpos : (0 : ℝ) < k := by rw [hkq]; positivity
  have hminε : min ε θ ≤ ε := min_le_left _ _
  have hminθ : min ε θ ≤ θ := min_le_right _ _
  have hmin1 : min σ1 (min ε θ) ≤ σ1 := min_le_left _ _
  have hmin2 : min σ1 (min ε θ) ≤ min ε θ := min_le_right _ _
  -- the two rounds of augmentation
  have hAdm0 : Adm A k ∅ ∅ 0 := fun E _ _ => by simp
  have hn1σT : (n1 : ℝ) * (σ1 * T) = min ε θ / 4 * T := by rw [← mul_assoc, hn1σ]
  have hn2σT : (n2 : ℝ) * (σ2 * T) = min σ1 (min ε θ) / 4 * T := by rw [← mul_assoc, hn2σ]
  have hX1le : min ε θ / 4 * (T : ℝ) ≤ θ / 4 * T :=
    mul_le_mul_of_nonneg_right (by linarith) hTpos.le
  have hX2le : min σ1 (min ε θ) / 4 * (T : ℝ) ≤ θ / 4 * T :=
    mul_le_mul_of_nonneg_right (by linarith) hTpos.le
  have hθTpos : 0 ≤ θ * (T : ℝ) := by positivity
  obtain ⟨X1, W1, -, -, hX1, hAdm1, hMax1⟩ := augment (θ := θ) (ρ := ρ) hσ10.le hA hN
    n1 ∅ ∅ 0 hAdm0 (by rw [card_empty, hn1σT]; push_cast; linarith) le_rfl
    (by rw [hn1σ]; linarith) (by
      have := mul_lt_mul_of_pos_right hn1ρ hkpos
      rw [card_empty]; push_cast; linarith)
  rw [card_empty, hn1σT] at hX1
  rw [hn1σ] at hAdm1
  push_cast at hX1
  obtain ⟨X, W, hXX, hWW, hX, hAdm, hMax2⟩ := augment (θ := θ) (ρ := ρ') hσ20.le hA hN
    n2 X1 W1 (0 + min ε θ / 4) hAdm1 (by rw [hn2σT]; linarith) (by linarith)
    (by rw [hn2σ]; linarith) (by
      have h5 := mul_lt_mul_of_pos_right hn2ρ hkpos
      have : (0 : ℝ) ≤ W1.card := Nat.cast_nonneg _
      linarith)
  rw [hn2σT] at hX
  rw [hn2σ] at hAdm
  have hMax : Maxi A k T X W ρ (σ1 / 2) := by
    refine hMax1.grow hσ10.le hXX hWW (hX.trans ?_)
    have : min σ1 (min ε θ) / 4 * (T : ℝ) ≤ σ1 / 2 * T :=
      mul_le_mul_of_nonneg_right (by linarith) hTpos.le
    linarith
  have hXε : (X.card : ℝ) ≤ ε * T := by
    have h5 : min ε θ / 4 * (T : ℝ) ≤ ε / 4 * T :=
      mul_le_mul_of_nonneg_right (by linarith) hTpos.le
    have h6 : min σ1 (min ε θ) / 4 * (T : ℝ) ≤ ε / 4 * T :=
      mul_le_mul_of_nonneg_right (by linarith) hTpos.le
    have : 0 ≤ ε * (T : ℝ) := by positivity
    linarith
  have hXθ : (X.card : ℝ) ≤ θ * T := by linarith
  have hAdmε : Adm A k X W ε := fun E hE hd =>
    (hAdm E hE hd).trans (mul_le_mul_of_nonneg_right (by linarith) hkpos.le)
  have hW2 : (W.card : ℝ) ≤ 2 * k := by
    obtain ⟨E, hE, hd⟩ := hN X hXθ
    have h5 := hAdmε E hE hd
    have h6 : (W.card : ℝ) ≤ (W \ E).card + E.card := by
      have h7 := card_le_card_sdiff_add_card (s := W) (t := E)
      exact_mod_cast h7
    have h8 : (E.card : ℝ) ≤ k := by exact_mod_cast hA E hE
    have h9 := mul_le_mul_of_nonneg_right hε1 hkpos.le
    linarith
  refine ⟨X, W, hXε, hW2, hAdmε, fun Z hZW hZ => ?_⟩
  -- a bounded number of edges leaving few points of `Z`
  have hlist : ∀ j : ℕ, ∃ Ls : Finset (Finset V), (∀ E ∈ Ls, E ∈ A) ∧ Ls.card ≤ j ∧
      (((Z.filter fun x => ∀ E ∈ Ls, x ∈ E).card : ℝ) ≤ ρ * k ∨
        ((Z.filter fun x => ∀ E ∈ Ls, x ∈ E).card : ℝ) ≤ Z.card - j * (σ1 / 2 * k)) := by
    intro j
    induction j with
    | zero =>
      refine ⟨∅, by simp, by simp, Or.inr ?_⟩
      simp
    | succ j ih =>
      obtain ⟨Ls, hLs, hcard, hB⟩ := ih
      by_cases hbig : ρ * k ≤ ((Z.filter fun x => ∀ E ∈ Ls, x ∈ E).card : ℝ)
      swap
      · exact ⟨Ls, hLs, hcard.trans (Nat.le_succ _), Or.inl (not_le.1 hbig).le⟩
      have hP0 : (((∅ : Finset V).card : ℕ) : ℝ) ≤ σ1 / 2 * T := by
        rw [card_empty]; push_cast; positivity
      obtain ⟨E, hE, -, hm⟩ := hMax ∅ _ hP0 (hZW.mono_left (filter_subset _ _)) hbig
      set B := Z.filter fun x => ∀ E ∈ Ls, x ∈ E with hBdef
      have e : (Z.filter fun x => ∀ E' ∈ insert E Ls, x ∈ E') = B.filter fun x => x ∈ E := by
        rw [hBdef, filter_filter]
        exact filter_congr fun x _ => by rw [forall_mem_insert, and_comm]
      have hsplit : ((B.filter fun x => x ∈ E).card : ℝ) + (B \ E).card = B.card := by
        rw [filter_mem_eq_inter]
        exact_mod_cast card_inter_add_card_sdiff B E
      have hσk : 0 ≤ σ1 / 2 * (k : ℝ) := by positivity
      refine ⟨insert E Ls, fun E' hE' => ?_,
        (card_insert_le _ _).trans (Nat.succ_le_succ hcard), ?_⟩
      · rcases mem_insert.1 hE' with rfl | hE'
        exacts [hE, hLs E' hE']
      · rw [e]
        rcases hB with hB | hB
        · left
          linarith
        · right
          push_cast
          linarith
  obtain ⟨Ls, hLs, hLscard, hB⟩ := hlist nL
  set B := Z.filter fun x => ∀ E ∈ Ls, x ∈ E with hBdef
  have hBρ : (B.card : ℝ) ≤ ρ * k := by
    rcases hB with hB | hB
    · exact hB
    · have h5 := mul_le_mul_of_nonneg_right hnLσ hkpos.le
      have h6 : 0 ≤ ρ * (k : ℝ) := by positivity
      linarith
  set S := Ls.biUnion id with hSdef
  have hSk : (S.card : ℝ) ≤ nL * k := by
    have h5 : S.card ≤ ∑ E ∈ Ls, E.card := card_biUnion_le
    have h6 : ∑ E ∈ Ls, E.card ≤ Ls.card * k := by
      rw [← smul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun E hE => hA E (hLs E hE)
    exact_mod_cast h5.trans (h6.trans (Nat.mul_le_mul_right k hLscard))
  -- groups of `S`
  have hTL1 : 1 ≤ (T : ℝ) / L := by rwa [le_div_iff₀ hLpos, one_mul]
  obtain ⟨n, f, hn, hfS, hfc, hfcov⟩ := exists_blocks S ((T : ℝ) / L) hTL1
  have hn3 : (n : ℝ) ≤ 3 * nL * L * q := by
    have h5 : 2 * (S.card : ℝ) / ((T : ℝ) / L) ≤ 2 * nL * L * q := by
      rw [div_le_iff₀ (by positivity)]
      have e : 2 * nL * L * q * ((T : ℝ) / L) = 2 * (nL * k) := by
        rw [hkq]; field_simp
      rw [e]; linarith
    have h6 : 1 ≤ (nL : ℝ) * L * q :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hM1 (by exact_mod_cast hL1)) hq1
    linarith
  have hfθ : ∀ i, ((f i).card : ℝ) ≤ θ / 4 * T := by
    intro i
    refine (hfc i).trans ?_
    rw [div_le_iff₀ hLpos]
    have h5 := (div_le_iff₀ hθ).1 hLθ
    have := mul_le_mul_of_nonneg_right h5 (show 0 ≤ (T : ℝ) / 4 by positivity)
    linarith
  have hfN : ∀ i, NoCover (avoid A (f i)) (θ / 2 * T) := by
    intro i
    refine avoid_noCover hN _ ?_
    have := hfθ i
    have : 0 ≤ θ * (T : ℝ) := hθTpos
    linarith
  choose Xs Ws hXs _ hAdms hcost using fun i => h3 V (avoid A (f i)) (avoid_rank hA _) (hfN i)
  have hfew : ∀ J : Finset ℕ, J ⊆ range n → (J.card : ℝ) ≤ σ2 * L / 2 →
      ((Z.filter fun y => ∃ i ∈ J, y ∈ Ws i).card : ℝ) ≤ ρ' * k := by
    intro J _ hJ
    by_contra hcon
    rw [not_le] at hcon
    set B' := Z.filter fun y => ∃ i ∈ J, y ∈ Ws i with hB'
    set P := J.biUnion fun i => f i ∪ Xs i with hPdef
    have hP : (P.card : ℝ) ≤ σ2 * T := by
      have h5 : (P.card : ℝ) ≤ ∑ i ∈ J, ((f i ∪ Xs i).card : ℝ) := by
        exact_mod_cast card_biUnion_le
      have h6 : ∀ i ∈ J, ((f i ∪ Xs i).card : ℝ) ≤ (T : ℝ) / L + εs * T := by
        intro i _
        have h7 : ((f i ∪ Xs i).card : ℝ) ≤ (f i).card + (Xs i).card := by
          exact_mod_cast card_union_le _ _
        have := hfc i
        have := hXs i
        linarith
      have h8 := h5.trans (sum_le_sum h6)
      rw [sum_const, nsmul_eq_mul] at h8
      refine h8.trans (le_trans (mul_le_mul_of_nonneg_right hJ (by positivity)) ?_)
      have e : σ2 * L / 2 * ((T : ℝ) / L + εs * T) = σ2 * T * ((1 + εs * L) / 2) := by
        field_simp
      rw [e]
      refine mul_le_of_le_one_right (by positivity) ?_
      linarith
    obtain ⟨E, hE, hd, hm⟩ := hMax2 P B' hP (hZW.mono_left (filter_subset _ _)) hcon.le
    rw [disjoint_union_right] at hd
    have h5 : ∀ i ∈ J, ((Ws i \ E).card : ℝ) ≤ εs * k := by
      intro i hi
      have h6 : Disjoint E (f i ∪ Xs i) :=
        hd.2.mono_right (subset_biUnion_of_mem (fun i => f i ∪ Xs i) hi)
      rw [disjoint_union_right] at h6
      exact hAdms i E ⟨hE, h6.1⟩ h6.2
    have h7 : B' \ E ⊆ J.biUnion fun i => Ws i \ E := by
      intro x hx
      rw [mem_sdiff, hB', mem_filter] at hx
      obtain ⟨⟨-, i, hi, h⟩, hxE⟩ := hx
      exact mem_biUnion.2 ⟨i, hi, mem_sdiff.2 ⟨h, hxE⟩⟩
    have h8 : ((B' \ E).card : ℝ) ≤ ∑ i ∈ J, ((Ws i \ E).card : ℝ) := by
      exact_mod_cast (card_le_card h7).trans card_biUnion_le
    have h9 := h8.trans (sum_le_sum h5)
    rw [sum_const, nsmul_eq_mul] at h9
    have h10 : (J.card : ℝ) * (εs * k) ≤ σ2 * L / 2 * (εs * k) :=
      mul_le_mul_of_nonneg_right hJ (by positivity)
    have e : σ2 * L / 2 * (εs * k) = σ2 * k * (εs * (2 * L)) / 4 := by ring
    have h11 : σ2 * k * (εs * (2 * L)) ≤ σ2 * k :=
      mul_le_of_le_one_right (by positivity) hεsL
    have h12 : 0 < σ2 * (k : ℝ) := by positivity
    linarith
  obtain ⟨Φ, hΦ, hΦs, hΦc⟩ := h4 V n S Z f Ws (by rw [← hqdef]; exact hn3) hSk hZ hfS hfc hfew
  rw [← hqdef] at hΦ
  -- the four kinds of requests
  have hqr : 0 ≤ q ^ r := pow_nonneg hq0.le r
  have hqr1 : q ^ (r + 1) = q ^ r * q := pow_succ q r
  have hqr1' : q ≤ q ^ (r + 1) := le_self_pow₀ hq1 (Nat.succ_ne_zero r)
  have K1 : Cost A (ε / 8 * q ^ (r + 1)) fun t => ∃ E ∈ Ls, Disjoint E t := by
    refine ⟨Ls, hLs, ?_, fun t ht => ht⟩
    have h5 : (Ls.card : ℝ) ≤ nL := by exact_mod_cast hLscard
    have h6 := (div_le_iff₀ hε).1 hqn
    have h7 := mul_le_mul_of_nonneg_left hqr1' (show 0 ≤ ε / 8 by positivity)
    linarith
  have K2 : Cost A (ε / 4 * q ^ (r + 1)) fun t => t.card ≤ r + 1 ∧ ¬ Disjoint t B := by
    obtain ⟨m, g, hm, -, hgc, hgcov⟩ := exists_blocks B (θ * T / 4) (by linarith)
    have hm' : (m : ℝ) ≤ 8 * ρ * q / θ + 1 := by
      have h5 : 2 * (B.card : ℝ) / (θ * T / 4) ≤ 8 * ρ * q / θ := by
        rw [div_le_iff₀ (by positivity)]
        have e : 8 * ρ * q / θ * (θ * T / 4) = 2 * (ρ * k) := by
          rw [hkq]; field_simp; ring
        rw [e]; linarith
      linarith
    have h5 : Cost A (m * (C1 * q ^ r)) fun t => t.card ≤ r + 1 ∧ ¬ Disjoint t B := by
      refine Cost.biUnion_const (range m) (C1 * q ^ r) m (by positivity) (by simp)
        (fun i t => t.card ≤ r + 1 ∧ ∃ x ∈ g i, x ∈ t) _ (fun i _ => ?_) fun t ht => ?_
      · have hgN : NoCover (avoid A (g i)) (θ / 2 * T) := by
          refine avoid_noCover hN _ ?_
          have := hgc i
          linarith
        have h6 := h1 V (avoid A (g i)) (avoid_rank hA _) hgN
        rw [← hqdef] at h6
        refine h6.lift fun t ⟨ht, x, hx, hxt⟩ => ⟨{x}, by simpa using hx, ?_⟩
        rw [sdiff_singleton_eq_erase, card_erase_of_mem hxt]
        omega
      · obtain ⟨x, hxt, hxB⟩ := not_disjoint_iff.1 ht.2
        obtain ⟨i, hi, hx⟩ := hgcov x hxB
        exact ⟨i, hi, ht.1, x, hx, hxt⟩
    refine h5.mono ?_
    have h6 := mul_le_mul_of_nonneg_right hm' (show 0 ≤ C1 * q ^ r by positivity)
    refine h6.trans ?_
    have h7 : 8 * ρ * C1 / θ ≤ ε / 8 := by
      have e : 8 * ρ * C1 / θ = ε / 8 * (C1 / (C1 + 1)) := by
        rw [hρ]; field_simp; ring
      rw [e]
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [div_le_one (by positivity)]; linarith
    have h8 : C1 ≤ ε / 8 * q := by
      have := (div_le_iff₀ hε).1 hqC
      linarith
    have e : (8 * ρ * q / θ + 1) * (C1 * q ^ r)
        = 8 * ρ * C1 / θ * q ^ (r + 1) + C1 * q ^ r := by rw [hqr1]; ring
    have h9 := mul_le_mul_of_nonneg_right h7 (pow_nonneg hq0.le (r + 1))
    have h10 := mul_le_mul_of_nonneg_right h8 hqr
    have e2 : ε / 8 * q * q ^ r = ε / 8 * q ^ (r + 1) := by rw [hqr1]; ring
    linarith
  have K3 : Cost A (ε / 4 * q ^ (r + 1)) fun t =>
      ∃ i < n, ∃ x ∈ f i, x ∈ t ∧ t.card ≤ r + 1 ∧ ¬ Disjoint (t.erase x) (Z \ Ws i) := by
    have h5 : Cost A (n * (εs * q ^ r)) fun t =>
        ∃ i < n, ∃ x ∈ f i, x ∈ t ∧ t.card ≤ r + 1 ∧ ¬ Disjoint (t.erase x) (Z \ Ws i) := by
      refine Cost.biUnion_const (range n) (εs * q ^ r) n (by positivity) (by simp)
        (fun i t => ∃ x ∈ f i, x ∈ t ∧ t.card ≤ r + 1 ∧ ¬ Disjoint (t.erase x) (Z \ Ws i))
        _ (fun i _ => ?_) fun t ⟨i, hi, h⟩ => ⟨i, mem_range.2 hi, h⟩
      have h6 := hcost i (Z \ Ws i) sdiff_disjoint
        (le_trans (by exact_mod_cast card_le_card sdiff_subset) hZ)
      rw [← hqdef] at h6
      refine h6.lift fun t ⟨x, hx, hxt, ht, hd⟩ => ⟨{x}, by simpa using hx, ?_⟩
      rw [sdiff_singleton_eq_erase]
      exact ⟨by rw [card_erase_of_mem hxt]; omega, hd⟩
    refine h5.mono ?_
    have h6 := mul_le_mul_of_nonneg_right hn3 (show 0 ≤ εs * q ^ r by positivity)
    refine h6.trans ?_
    have e : 3 * nL * L * q * (εs * q ^ r) = εs * (12 * nL * L) / 4 * q ^ (r + 1) := by
      rw [hqr1]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hq0.le _)
  have K4 : Cost A (ε / 4 * q ^ (r + 1)) fun t => r ≠ 0 ∧ t.card ≤ r + 1 ∧
      ∃ P ∈ Φ, ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ x ∈ t ∧ y ∈ t := by
    rcases Nat.eq_zero_or_pos r with hr | hr
    · refine ⟨∅, by simp, ?_, fun t ht => absurd hr ht.1⟩
      rw [card_empty]; push_cast
      exact mul_nonneg (by positivity) (pow_nonneg hq0.le _)
    have h5 : Cost A (β * q ^ 2 * (C2 * q ^ (r - 1))) fun t => r ≠ 0 ∧ t.card ≤ r + 1 ∧
        ∃ P ∈ Φ, ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ x ∈ t ∧ y ∈ t := by
      refine Cost.biUnion_const Φ (C2 * q ^ (r - 1)) _ (mul_nonneg hC2 (pow_nonneg hq0.le _)) hΦ
        (fun P t => t.card ≤ r + 1 ∧ ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ x ∈ t ∧ y ∈ t)
        _ (fun P hP => ?_) fun t ⟨_, ht, P, hP, h⟩ => ⟨P, hP, ht, h⟩
      have hPN : NoCover (avoid A P) (θ / 2 * T) := by
        refine avoid_noCover hN _ ?_
        have := hΦs P hP
        linarith
      have h6 := h2 V (avoid A P) (avoid_rank hA _) hPN
      rw [← hqdef] at h6
      refine h6.lift fun t ⟨ht, x, hx, y, hy, hxy, hxt, hyt⟩ => ⟨{x, y}, ?_, ?_⟩
      · intro z hz
        rcases mem_insert.1 hz with rfl | hz
        · exact hx
        · rw [mem_singleton] at hz; exact hz ▸ hy
      · have hsub : ({x, y} : Finset V) ⊆ t := by
          intro z hz
          rcases mem_insert.1 hz with rfl | hz
          · exact hxt
          · rw [mem_singleton] at hz; exact hz ▸ hyt
        rw [card_sdiff_of_subset hsub, card_pair hxy]
        omega
    refine h5.mono ?_
    have e : β * q ^ 2 * (C2 * q ^ (r - 1)) = β * C2 * q ^ (r + 1) := by
      have : q ^ (r + 1) = q ^ 2 * q ^ (r - 1) := by
        rw [← pow_add]; congr 1; omega
      rw [this]; ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq0.le _)
    have : β * C2 = ε / 4 * (C2 / (C2 + 1)) := by rw [hβ]; field_simp
    rw [this]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [div_le_one (by positivity)]; linarith
  refine ((((K1.add K2 (H := fun t => (∃ E ∈ Ls, Disjoint E t) ∨
      (t.card ≤ r + 1 ∧ ¬ Disjoint t B)) fun t ht => ht).add K3 (H := fun t =>
      ((∃ E ∈ Ls, Disjoint E t) ∨ (t.card ≤ r + 1 ∧ ¬ Disjoint t B)) ∨
      ∃ i < n, ∃ x ∈ f i, x ∈ t ∧ t.card ≤ r + 1 ∧ ¬ Disjoint (t.erase x) (Z \ Ws i))
      fun t ht => ht).add K4 ?_).mono ?_)
  · rintro t ⟨ht, htZ⟩
    obtain ⟨y, hyt, hyZ⟩ := not_disjoint_iff.1 htZ
    by_cases hyB : y ∈ B
    · exact Or.inl (Or.inl (Or.inr ⟨ht, not_disjoint_iff.2 ⟨y, hyt, hyB⟩⟩))
    have hex : ∃ E ∈ Ls, y ∉ E := by
      by_contra h
      push Not at h
      exact hyB (mem_filter.2 ⟨hyZ, h⟩)
    obtain ⟨E, hE, hyE⟩ := hex
    by_cases hEt : Disjoint E t
    · exact Or.inl (Or.inl (Or.inl ⟨E, hE, hEt⟩))
    obtain ⟨x, hxE, hxt⟩ := not_disjoint_iff.1 hEt
    have hxy : x ≠ y := fun h => hyE (h ▸ hxE)
    obtain ⟨i, hi, hxf⟩ := hfcov x (mem_biUnion.2 ⟨E, hE, hxE⟩)
    rw [mem_range] at hi
    by_cases hyW : y ∈ Ws i
    · refine Or.inr ⟨?_, ht, ?_⟩
      · have : 1 < t.card := one_lt_card.2 ⟨x, hxt, y, hyt, hxy⟩
        omega
      · obtain ⟨P, hP, hxP, hyP⟩ := hΦc i hi y hyZ hyW x hxf
        exact ⟨P, hP, x, hxP, y, hyP, hxy, hxt, hyt⟩
    · exact Or.inl (Or.inr ⟨i, hi, x, hxf, hxt, ht, not_disjoint_iff.2
        ⟨y, mem_erase.2 ⟨hxy.symm, hyt⟩, mem_sdiff.2 ⟨hyZ, hyW⟩⟩⟩)
  · have : 0 ≤ ε * q ^ (r + 1) := mul_nonneg hε.le (pow_nonneg hq0.le _)
    linarith

theorem coreAt : ∀ m, CoreAt m
  | 0 => coreAt_zero
  | r + 1 => coreAt_succ r (coreAt r)

/-- The lemma of Section 2: it also kills the sets avoiding `W`. -/
theorem core_lemma (m : ℕ) (hm : 1 ≤ m) (M θ ε : ℝ) (hM : 1 ≤ M) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hε : 0 < ε) (hε1 : ε ≤ 1) : Ev fun T k =>
    ∀ (V : Type) [DecidableEq V] (A : Set (Finset V)), RankLE A k → NoCover A (θ * T) →
      ∃ X W : Finset V, (X.card : ℝ) ≤ ε * T ∧ (W.card : ℝ) ≤ 2 * k ∧ Adm A k X W ε ∧
        ∀ Z : Finset V, Disjoint Z W → (Z.card : ℝ) ≤ M * k →
          Cost A (ε * ((k : ℝ) / T) ^ m)
            fun t => t.card ≤ m ∧ (Disjoint t W ∨ ¬ Disjoint t Z) := by
  have h := coreAt m (M + 1) θ (ε / 2) (by linarith) hθ hθ1 (by linarith) (by linarith)
  refine (h.and (Ev.large 0 (max 1 (2 / ε)))).mono ?_
  rintro T k ⟨h, -, hq, hT1⟩ V _ A hA hN
  obtain ⟨X, W, hX, hW, hAdm, hcost⟩ := h V A hA hN
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT1
  have hq1 : 1 ≤ (k : ℝ) / T := le_trans (le_max_left _ _) hq
  have hXθ : (((∅ : Finset V).card : ℕ) : ℝ) ≤ θ * T := by
    rw [card_empty]; push_cast; positivity
  have h2 : ε / 2 * (T : ℝ) ≤ ε * T := mul_le_mul_of_nonneg_right (by linarith) hTpos.le
  have h3 : ε / 2 * (k : ℝ) ≤ ε * k :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg k)
  refine ⟨X, W, hX.trans h2, hW, fun E hE hd => (hAdm E hE hd).trans h3, fun Z hZW hZ => ?_⟩
  obtain ⟨E, hE, -⟩ := hN ∅ hXθ
  have hZ' : ((Z ∪ E \ W).card : ℝ) ≤ (M + 1) * k := by
    have h4 : ((Z ∪ E \ W).card : ℝ) ≤ Z.card + (E \ W).card := by
      exact_mod_cast card_union_le _ _
    have h5 : ((E \ W).card : ℝ) ≤ k := by
      exact_mod_cast (card_le_card sdiff_subset).trans (hA E hE)
    linarith
  have h6 := hcost (Z ∪ E \ W) (disjoint_union_left.2 ⟨hZW, sdiff_disjoint⟩) hZ'
  have h7 : Cost A 1 fun t => Disjoint E t := Cost.single hE fun _ h => h
  refine (h7.add h6 fun t ht => ?_).mono ?_
  · by_cases hEt : Disjoint E t
    · exact Or.inl hEt
    refine Or.inr ⟨ht.1, ?_⟩
    rcases ht.2 with h | h
    · obtain ⟨x, hxE, hxt⟩ := not_disjoint_iff.1 hEt
      exact not_disjoint_iff.2
        ⟨x, hxt, mem_union_right _ (mem_sdiff.2 ⟨hxE, disjoint_left.1 h hxt⟩)⟩
    · exact fun hd => h (hd.mono_right subset_union_left)
  · have h8 : (k : ℝ) / T ≤ ((k : ℝ) / T) ^ m := le_self_pow₀ hq1 (by omega)
    have h9 : 2 / ε ≤ ((k : ℝ) / T) ^ m := le_trans (le_trans (le_max_right _ _) hq) h8
    rw [div_le_iff₀ hε] at h9
    linarith

end LocalTransversalAsymptotics
