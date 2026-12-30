module

public import AbcConjecture.Foundations.DiagonalArgument.Windows.PieceSystems
public import AbcConjecture.Foundations.DiagonalArgument.Splitting.CloudRouting

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

open Splitting

@[reducible] def Val.tabs (lo k : ℕ) {a : ℕ} (φ : (Fin a → F) → SignType × ℤ) : Val :=
  ⟨a, Fin k, fun j => lo + j, fun _ => φ⟩
@[reducible] def Val.sum (V V' : Val) : Val := ⟨V.a + V'.a, V.Tb ⊕ V'.Tb, Sum.elim V.var V'.var,
  Sum.elim (fun t v => V.φ t fun k => v (k.castAdd _)) fun t v => V'.φ t fun k => v (k.natAdd _)⟩
section
variable {V V' V'' : Val} {D D' lo lo' hi hi' k j a : ℕ} {φ : (Fin a → F) → SignType × ℤ}
lemma Val.has_tabs (h1 : lo ≤ j) (h2 : j < lo + k) : (Val.tabs lo k φ).Has j φ :=
  ⟨⟨j - lo, by omega⟩, .refl _, Nat.add_sub_cancel' h1, fun _ => rfl⟩
lemma Val.tabs_ok_of_abs_le (h : ∀ v, |(φ v).2| ≤ D) (h1 : lo' ≤ lo) (h2 : lo + k ≤ hi) : (Val.tabs lo k φ).IsBoundedValues D lo' hi :=
  fun t => ⟨h1.trans (Nat.le_add_right ..), (Nat.add_lt_add_left t.2 lo).trans_le h2, h⟩
lemma Val.le_sum_left : V.ValuesSubset (V.sum V') := fun t => ⟨.inl t, Fin.castAddEmb _, rfl, fun _ => rfl⟩
lemma Val.le_sum_right : V'.ValuesSubset (V.sum V') := fun t => ⟨.inr t, Fin.natAddEmb _, rfl, fun _ => rfl⟩
lemma Val.Has.mono {κ : Type} {ψ : (κ → F) → SignType × ℤ} (h : V.Has j ψ) (h' : V.ValuesSubset V') : V'.Has j ψ := by
  obtain ⟨t, e, ht, hφ⟩ := h
  obtain ⟨t', e', ht', hφ'⟩ := h' t
  exact ⟨t', e.trans e', ht'.trans ht, fun v => (hφ' v).trans (hφ _)⟩
lemma Val.IsBoundedValues.sum (h : V.IsBoundedValues D lo hi) (h' : V'.IsBoundedValues D lo hi) : (V.sum V').IsBoundedValues D lo hi := by
  rintro (t | t)
  · exact ⟨(h t).1, (h t).2.1, fun v => (h t).2.2 _⟩
  · exact ⟨(h' t).1, (h' t).2.1, fun v => (h' t).2.2 _⟩
lemma Val.IsBoundedValues.mono (h : V.IsBoundedValues D lo hi) (h0 : D ≤ D') (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : V.IsBoundedValues D' lo' hi' :=
  fun t => ⟨h1.trans (h t).1, (h t).2.1.trans_le h2, fun v => ((h t).2.2 v).trans (Int.ofNat_le.2 h0)⟩
lemma card_fac : card (@Fac V) = 6561 + card V.Tb * (4 * 4 ^ V.a) := by
  have signs : card SignType = 3 := rfl
  simp [signs]
end

def gadgetUseSizes (K C C' l : ℕ) : UseSizes := ⟨C * 2 ^ l / K, K * C * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * lg (2 ^ l)⟩

def Level (a e K n₀ : ℕ) : Prop := ∀ (Vi : Val) (D₁ i₀ l I C C' n M γ kb : ℕ), Vi.IsBoundedValues D₁ 0 i₀ → 1 ≤ I →
  Vi.a + 3 ≤ 2 ^ I → 1 ≤ C → K * C ≤ C' → n₀ * (C + C') ^ 3 ≤ n → n ∣ 2 ^ l → K * n ≤ 2 ^ l →
  K * (C + C') * n ≤ D₁ → 1 ≤ γ → γ ≤ 2 ^ I → a * I + 1 ≤ M → card (@Fac Vi) + a * I < 2 ^ kb →
  ∃ (V : Val) (E : (WindowListIndex (a * I + 1) M γ kb l (Vi.a + a + 1) ⊕ Slo (a * I + 1) M × Bits l → F) → WeightRing),
    V.IsBoundedValues D₁ 0 (i₀ + e * I) ∧ V.a = Vi.a + K * n ∧ card V.Tb ≤ card Vi.Tb + 2 * (e * I) ∧ E 0 = 1 ∧
    (∀ x, nrm D₁ (E x) ≤ 2 ^ ((a * I + 2) * 2 ^ M * γ * ((Vi.a + a + 1) * 2 ^ l + 2 * (K * 2 ^ l * lg (2 ^ l)))) ∧
      VariablesInRange 0 (i₀ + e * I) (E x)) ∧
    (∀ q, 2 ^ (a * I + 1) * γ ≤ 2 ^ l → card (@Fac Vi) + a * I + kb ≤ q → Vi.a + a + 1000 ≤ q → l ≤ q →
      @IsPlainNet V _ ((a * I + 2) * 2 ^ M * γ * (K * 2 ^ l * lg (2 ^ l) * q ^ 50)) E) ∧
    ∀ (T' T y n₁ σ₁ : ℕ) (ε : Bits T' × Bits l ≃+ Bits T) (Pl : Type) [Fintype Pl] (P : SplittingParameters) (cap : Bool → ℕ),
      1 ≤ y → card Pl ≤ y → n₁ = (Vi.a + 3) ^ 2 * y * 2 ^ T' → (Vi.a + 3) ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T' →
      2 ^ (a * I) * σ₁ ≤ n₁ → D₁ ≤ P.Fr.D → P.i₀ = i₀ → P.Fr.Flat i₀ (i₀ + e * I) P.h →
      P.c + P.Q * (2 ^ (a * I) * n₁) * (4 * (K * 2 ^ l * lg (2 ^ l)) + 3) + P.Fr.s ≤ P.h →
      (gadgetUseSizes K C C' l).Fits P.h (P.Q * (2 ^ (a * I) * n₁)) P.σ →
      2 * (a * (I + 2) * n₁ + γ * (card Pl * 2 ^ T')) ≤ cap false * (2 ^ M * γ) →
      16 * a * 2 ^ (a * I) * n₁ ≤ cap true * 2 ^ M →
      ∀ f : (Bits T → Pl → F) → WeightRing, @HasCoverNet Vi _ _ y f →
        Splits P (e * I) σ₁ (2 ^ (a * I) * n₁) (a * n₁) (2 ^ I)
          (10 ^ 5 + 4 * 2 ^ (a * I + 1) * γ + kb + (Vi.a + a + 1) * (l + (a * I + 1))) (2 ^ M) cap E
          fun x : Pl × Bits T' → BitWord l => f fun g q => x (q, (ε.symm g).1) (ε.symm g).2

private lemma one_le_logBound (w : ℕ) : 1 ≤ lg w := Nat.one_le_pow _ _ (Nat.succ_pos _)

private def Tables {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H)
    (β ld K n₀ : ℕ) : Prop :=
  ∀ D l C C' n : ℕ, 1 ≤ C → K * C ≤ C' → n₀ * (C + C') ^ 3 ≤ n → n ∣ 2 ^ l → K * n ≤ 2 ^ l → K * (C + C') * n ≤ D →
    ∃ (a₁ a₂ : ℕ) (φ₁ : (Fin a₁ → F) → SignType × ℤ) (φ₂ : (Fin a₂ → F) → SignType × ℤ), a₁ + a₂ ≤ K * n ∧
      (∀ v, |(φ₁ v).2| ≤ D) ∧ (∀ v, |(φ₂ v).2| ≤ D) ∧ ∀ (V : Val) (j : ℕ), V.Has j φ₁ → V.Has j φ₂ →
        @WordCrossingByNets V D j (gadgetUseSizes K C C' l) l (K * 2 ^ l * lg (2 ^ l)) ∧
          @WordRouterByNets V D j (gadgetUseSizes K C C' l) l (K * 2 ^ l * lg (2 ^ l)) _ _ _ _ _ fl β ld

private lemma offset_le {K C C' b n D : ℕ} (hC : 1 ≤ C) (hK : 1 + b ≤ K) (hD : K * (C + C') * n ≤ D) :
    (C + C' + b) * n ≤ D := by
  refine (Nat.mul_le_mul_right n ?_).trans hD
  calc C + C' + b ≤ (1 + b) * (C + C') := by nlinarith [Nat.zero_le (b * C')]
    _ ≤ K * (C + C') := Nat.mul_le_mul_right _ hK

private lemma mul_offset_le {c K C b : ℕ} (hC : 1 ≤ C) (hK : c * (1 + b) ≤ K) : c * (C + b) ≤ K * C :=
  calc c * (C + b) ≤ c * ((1 + b) * C) := Nat.mul_le_mul_left _ (by nlinarith)
    _ ≤ K * C := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hK

private lemma cross_gadgetUseSizes {Kq β K C C' n l D j : ℕ} {φ} (h : IsUniversalCrossingTable 4 Kq C C' β n φ) (hC : 1 ≤ C)
    (h1 : 160 * (1 + β) ≤ K) (h2 : 1000 * (Kq + 1) ≤ K) (hl : n ∣ 2 ^ l) (hn : K * n ≤ 2 ^ l)
    (hD : K * (C + C') * n ≤ D) (V : Val) (hV : V.Has j φ) :
    @WordCrossingByNets V D j (gadgetUseSizes K C C' l) l (K * 2 ^ l * lg (2 ^ l)) := by
  have quad := h.2 V D j (2 ^ l) 4 hV (offset_le hC (by omega) hD) hl
    ((Nat.mul_le_mul_right n (by omega)).trans hn) le_rfl
  have short : 2 ^ l ≤ 2 ^ l * lg (2 ^ l) := Nat.le_mul_of_pos_right _ (one_le_logBound _)
  refine (cross_of quad).mono ?_ (Nat.div_le_div_left (by omega) (by omega)) ?_
    (Nat.div_le_div_left (by omega) (by omega)) ?_
  · calc 1000 * (Kq * 2 ^ l * lg (2 ^ l) + 2 ^ l) ≤ 1000 * (Kq * 2 ^ l * lg (2 ^ l) + 2 ^ l * lg (2 ^ l)) := by omega
      _ = 1000 * (Kq + 1) * 2 ^ l * lg (2 ^ l) := by ring
      _ ≤ K * 2 ^ l * lg (2 ^ l) := by gcongr
  · exact Nat.mul_le_mul_right _ ((mul_comm ..).trans_le (mul_offset_le hC (by omega)))
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

private lemma router_of_sizes_ltri {k d β ld Kr b K C C' n l D j : ℕ} {g : Fin d → Bits k} {φ}
    (h : HasCommonRouterTable g β ld Kr C C' b n φ) (hC : 1 ≤ C) (h0 : 0 < Kr) (h1 : Kr ≤ K) (h2 : 1 + b ≤ K) (hl : n ∣ 2 ^ l)
    (hn : K * n ≤ 2 ^ l) (hD : K * (C + C') * n ≤ D) (V : Val) (hV : V.Has j φ) :
    @WordRouterByNets V D j (gadgetUseSizes K C C' l) l (K * 2 ^ l * lg (2 ^ l)) _ _ _ _ _ (fun i => Equiv.addRight (g i)) β ld := by
  have size : Kr * 2 ^ l * lg (2 ^ l) ≤ K * 2 ^ l * lg (2 ^ l) := by gcongr
  refine (h.2 V D j l hV (offset_le hC h2 hD) hl ((Nat.mul_le_mul_right n h1).trans hn)).mono size
    (Nat.div_le_div_left h1 h0) (Nat.mul_le_mul_right _ ?_) (Nat.div_le_div_left h1 h0) size
  simpa using mul_offset_le (c := 1) hC (by omega : 1 * (1 + b) ≤ K)

private lemma exists_tables (h₁ : RatedCrossingExpansion) {k d β ld nr b Kr : ℕ} {g : Fin d → Bits k} (h0 : 0 < Kr)
    (hr : ∀ C C' n : ℕ, 1 ≤ C → Kr * (C + b) ≤ C' → nr * (C + C') ^ 3 ≤ n → ∃ φ, HasCommonRouterTable g β ld Kr C C' b n φ) :
    ∃ K n₀, 1 ≤ K ∧ Tables (fun i => Equiv.addRight (g i)) β ld K n₀ := by
  obtain ⟨nq, βq, Kq, -, hq⟩ := quad_of h₁ 4
  have hb : 1 + b ≤ Kr * (1 + b) := Nat.le_mul_of_pos_left _ h0
  obtain ⟨K, k1, k2, k3, k4⟩ : ∃ K, 160 * (1 + βq) ≤ K ∧ 1000 * (Kq + 1) ≤ K ∧ Kr * (1 + b) ≤ K ∧ 16 + Kr ≤ K :=
    ⟨160 * (1 + βq) + 1000 * (Kq + 1) + Kr * (1 + b) + (16 + Kr), by omega, by omega, by omega, by omega⟩
  refine ⟨K, nq + nr, by omega, fun D l C C' n hC hC' hn hl hK hD => ?_⟩
  rw [add_mul] at hn
  obtain ⟨φ₁, q⟩ := hq C C' n hC ((mul_offset_le hC k1).trans hC') (by omega)
  obtain ⟨φ₂, r⟩ := hr C C' n hC ((mul_offset_le hC k3).trans hC') (by omega)
  have n1 : 1 ≤ n := Nat.pos_of_dvd_of_pos hl (by positivity)
  refine ⟨_, _, φ₁, φ₂, ?_, fun v => (q.1 v).trans (Int.ofNat_le.2 (offset_le hC (by omega) hD)),
    fun v => (r.1 v).trans (Int.ofNat_le.2 (offset_le hC (by omega) hD)), fun V j v₁ v₂ =>
    ⟨cross_gadgetUseSizes q hC k1 k2 hl hK hD V v₁, router_of_sizes_ltri r hC h0 (by omega) (by omega) hl hK hD V v₂⟩⟩
  calc 8 * n + 8 + Kr * n ≤ (16 + Kr) * n := by rw [add_mul]; omega
    _ ≤ K * n := Nat.mul_le_mul_right _ k4

private lemma exists_larger_menu {Vi : Val} {D i₀ a₁ a₂ A : ℕ} (m : ℕ) (hV : Vi.IsBoundedValues D 0 i₀)
    {φ₁ : (Fin a₁ → F) → SignType × ℤ} {φ₂ : (Fin a₂ → F) → SignType × ℤ} (hA : a₁ + a₂ ≤ A)
    (h₁ : ∀ v, |(φ₁ v).2| ≤ D) (h₂ : ∀ v, |(φ₂ v).2| ≤ D) :
    ∃ V : Val, V.IsBoundedValues D 0 (i₀ + m) ∧ V.a = Vi.a + A ∧ card V.Tb ≤ card Vi.Tb + 2 * m ∧ Vi.ValuesSubset V ∧
      ∀ j, i₀ ≤ j → j < i₀ + m → V.Has j φ₁ ∧ V.Has j φ₂ := by
  let pad : Val := ⟨A - (a₁ + a₂), Empty, nofun, nofun⟩
  let new : Val := ((Val.tabs i₀ m φ₁).sum (Val.tabs i₀ m φ₂)).sum pad
  refine ⟨Vi.sum new, ?_, ?_, ?_, Val.le_sum_left, fun j l r => ⟨?_, ?_⟩⟩
  · exact (hV.mono le_rfl le_rfl (Nat.le_add_right ..)).sum
      (((Val.tabs_ok_of_abs_le h₁ zero_le le_rfl).sum (Val.tabs_ok_of_abs_le h₂ zero_le le_rfl)).sum fun t => t.elim)
  · show Vi.a + (a₁ + a₂ + (A - (a₁ + a₂))) = Vi.a + A
    omega
  · show card (Vi.Tb ⊕ (Fin m ⊕ Fin m) ⊕ Empty) ≤ _
    simp [two_mul]
  · exact (((Val.has_tabs l r).mono Val.le_sum_left).mono Val.le_sum_left).mono Val.le_sum_right
  · exact (((Val.has_tabs l r).mono Val.le_sum_right).mono Val.le_sum_left).mono Val.le_sum_right

private lemma exists_codes {A : Type} [Fintype A] {kb : ℕ} (h : card A < 2 ^ kb) :
    ∃ cd : A → Fin kb → F, cd.Injective ∧ ∀ k, cd k ≠ 0 := by
  obtain ⟨c, hc⟩ := exists_code_embedding_none_eq_zero (A := A) (K := Fin kb) (by simpa using h)
  exact ⟨fun k => c (some k), c.injective.comp (Option.some_injective _),
    fun k e => Option.some_ne_none k (c.injective (e.trans hc.symm))⟩

private lemma level_of_core {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] {fl : G → Equiv.Perm H}
    {β ld a e K n₀ : ℕ} (hK : 1 ≤ K) (hT : Tables fl β ld K n₀) (hc : Core a e fl β ld) : Level a e K n₀ := by
  intro Vi D i₀ l I C C' n M γ kb hV hI hα hC hC' hn hl hKn hD hγ hγ' hM hkb
  obtain ⟨a₁, a₂, φ₁, φ₂, hA, b₁, b₂, gadgets⟩ := hT D l C C' n hC hC' hn hl hKn hD
  obtain ⟨V, ok, arity, tables, le, has⟩ := exists_larger_menu (e * I) hV hA b₁ b₂
  have n1 : 1 ≤ n := Nat.pos_of_dvd_of_pos hl (by positivity)
  have D0 : 0 < D := (Nat.mul_pos (Nat.mul_pos hK (by omega)) n1).trans_le hD
  have hs : 2 ^ l ≤ K * 2 ^ l * lg (2 ^ l) :=
    (Nat.le_mul_of_pos_left _ hK).trans (Nat.le_mul_of_pos_right _ (one_le_logBound _))
  obtain ⟨𝓜, kinds, args, nets, pieces⟩ := hc Vi V D i₀ l _ I (gadgetUseSizes K C C' l) D0 le hV hs hI hα
    fun j l r => gadgets V j (has j l r).1 (has j l r).2
  obtain ⟨cd, inj, nz⟩ := exists_codes (kinds.trans_lt hkb)
  have em : ∀ k, 𝓜.Ar k ↪ Fin (Vi.a + a + 1) := fun k =>
    (Function.Embedding.nonempty_of_card_le (by simpa using (args k).trans (Nat.le_succ _))).some
  refine ⟨V, WindowEvaluator em cd (a * I + 1) M γ, ok, arity, tables, windowEvaluator_zero em cd nz, Ew_norm_le_and_epochs em cd inj (fun k x => ?_) hM,
    fun q h1 h2 h3 h4 => plainNet_window_evaluator em cd nets hM hγ h1 (by omega) h3 h4 ?_ hs, ?_⟩
  · exact ⟨IsPlainNet.nrm_le (nets k) ok fun p => x p.1 p.2, IsPlainNet.ep (nets k) ok fun p => x p.1 p.2⟩
  · exact (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.le_mul_of_pos_right _ hγ).trans h1)
  intro T' T y n₁ σ₁ ε Pl _ P cap y1 hPl hn₁ hT' hσ hDP hi flat room fits cap0 cap1 f hf
  refine windows em inj nz (pieces T' T y n₁ σ₁ ε Pl P y1 hPl hn₁ hT' hσ hDP hi flat (le_trans ?_ room) fits f hf)
    rfl hγ hγ' hM cap (by simpa using cap0) cap1
  have : 2 ^ l + 2 * (K * 2 ^ l * lg (2 ^ l)) + (gadgetUseSizes K C C' l).m + 3 ≤ 4 * (K * 2 ^ l * lg (2 ^ l)) + 3 := by
    simp only [gadgetUseSizes]; omega
  gcongr

theorem level (h₁ : RatedCrossingExpansion) (h₂ : RatedCayleyRouting) : ∃ a e K n₀, 1 ≤ a ∧ 1 ≤ e ∧ 1 ≤ K ∧ Level a e K n₀ := by
  obtain ⟨K₀, router_on_words⟩ := exists_hasCommonRouterTable h₂
  obtain ⟨ν, k₀, cores⟩ := core (rounds vertexBlockRouting_holds) K₀
  obtain ⟨k, hk, d, g, β, ld, d0, hd, β0, hld, nr, b, Kr, Kr0, hr⟩ := router_on_words ν k₀
  obtain ⟨a, e, a1, e1, hc⟩ := cores k hk (Fin d) (fun i => Equiv.addRight (g i)) β ld (by simpa using d0)
    (by simpa using hd) β0 (by simpa using hld)
  obtain ⟨K, n₀, K1, hT⟩ := exists_tables h₁ Kr0 hr
  exact ⟨a, e, K, n₀, a1, e1, K1, level_of_core K1 hT hc⟩

end
end AbcFoundations.Diagonal
