module

public import AbcConjecture.Foundations.Tiling.Thickening.LabelCommunicationCost

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.Thickening
open Flat (V1)
variable {Ω V A C Γ : Type} [Fintype Ω] [Group Γ] [MulAction Γ Ω]

theorem exists_register [Nonempty Ω] {σ σ' : Setoid Ω} (hσ : Invar Γ σ) (hσ' : Invar Γ σ') (ht : Trans Γ σ')
    (h : σ ≤ σ') : ∃ ρ : Setoid Ω, σ ≤ ρ ∧ σ' ⊓ ρ ≤ σ ∧ bits ρ + bits σ' ≤ bits σ := by
  obtain ⟨x₀⟩ := ‹Nonempty Ω›
  let π : Quotient σ → Quotient σ' := Quotient.map id h
  have hπ : ∀ g a, π (hσ.perm g a) = hσ'.perm g (π a) := fun g a => Quotient.inductionOn a fun _ => rfl
  have hmove : ∀ b : Quotient σ', ∃ g, hσ'.perm g b = Quotient.mk σ' x₀ := fun b =>
    Quotient.inductionOn b fun x => (ht x x₀).imp fun _ hg => Quotient.sound hg
  choose g hg using hmove
  let Fib := {a : Quotient σ // π a = Quotient.mk σ' x₀}
  let r : Quotient σ → Fib := fun a => ⟨hσ.perm (g (π a)) a, by rw [hπ, hg]⟩
  let back : Quotient σ' × Fib → Quotient σ := fun p => hσ.perm (g p.1)⁻¹ p.2
  have hback : ∀ p, π (back p) = p.1 := fun p => by
    rw [hπ, p.2.2, ← hg p.1, map_inv, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
  have hinj : Function.Injective back := fun p p' hp => by
    have h1 : p.1 = p'.1 := by rw [← hback p, hp, hback]
    refine Prod.ext h1 (Subtype.ext ((hσ.perm (g p.1)⁻¹).injective ?_))
    simpa only [back, h1] using hp
  refine ⟨Setoid.ker fun x => r (Quotient.mk σ x), fun x x' hx => ?_, fun x x' hx => ?_, ?_⟩
  · exact congrArg r (Quotient.sound hx)
  · have h1 : π (Quotient.mk σ x) = π (Quotient.mk σ x') := Quotient.sound hx.1
    have h2 := congrArg Subtype.val (Setoid.ker_def.1 hx.2)
    simp only [r, h1, Equiv.apply_eq_iff_eq] at h2
    exact Quotient.exact h2
  · have h1 := Nat.card_le_card_of_injective _ hinj
    have h2 := Nat.card_le_card_of_injective _ (Setoid.kerLift_injective fun x => r (Quotient.mk σ x))
    have pos : ∀ s : Setoid Ω, 0 < Nat.card (Quotient s) := fun s =>
      have : Nonempty (Quotient s) := ⟨Quotient.mk s x₀⟩
      Nat.card_pos
    rw [Nat.card_prod] at h1
    rw [bits, bits, bits, ← Real.log_mul (by exact_mod_cast (pos _).ne') (by exact_mod_cast (pos _).ne')]
    refine Real.log_le_log (by exact_mod_cast Nat.mul_pos (pos _) (pos _)) ?_
    exact_mod_cast (Nat.mul_le_mul_right _ h2).trans (by rwa [mul_comm])

omit [Fintype Ω] in
theorem bits_top [Nonempty Ω] : bits (⊤ : Setoid Ω) = 0 := by
  have : Subsingleton (Quotient (⊤ : Setoid Ω)) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun _ _ => Quotient.sound trivial⟩
  have : Nonempty (Quotient (⊤ : Setoid Ω)) := ⟨Quotient.mk _ (Classical.arbitrary Ω)⟩
  rw [bits, Nat.card_unique, Nat.cast_one, Real.log_one]

open Pointwise in
theorem vol_product (y : V → E2) (k : A → E2) {D : Finset V} {M : Finset A} (hD : D.Nonempty) (hM : M.Nonempty) :
    vol (fun p : V × A => y p.1 + k p.2) (D ×ˢ M) = vol y D + vol k M := by
  rw [vol, vol, vol, ← firstIntrinsicVolume_add (D.finite_toSet.image y).isBounded (M.finite_toSet.image k).isBounded
    (hD.to_set.image y) (hM.to_set.image k), coe_product, ← Set.image2_add, Set.image2_image_left,
    Set.image2_image_right, ← Set.image_prod]

variable [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]

def stage (s : V → Setoid Ω) (B : Finset V) (σ : Setoid Ω) : V × (A ⊕ C) → Setoid Ω
  | (v, .inl _) => s v
  | (v, .inr _) => if v ∈ B then s v ⊔ σ else ⊤

variable (G : Flat) (w : Ω → ℚ) (y : V → E2) (k : A ⊕ C → E2) {s : V → Setoid Ω} {B : Finset V}

omit [DecidableEq A] [DecidableEq C] in
theorem V1_inl_le : V1 (k ∘ .inl) ≤ V1 k :=
  V1_le_of_mem_hull _ _ fun a => subset_convexHull ℝ _ ⟨.inl a, rfl⟩

private theorem stage_step [Nonempty Ω] [Nonempty A] {u : V} (hu : u ∈ B) {σ' : Setoid Ω} (hs : Invar Γ (s u))
    (hσ' : Invar Γ σ') (ht : Trans Γ σ') (h : s u ≤ σ') (hnext : ∀ v ∈ B, s v ≤ s u ∨ σ' ≤ s v) :
    setoidFamilyValue G w (fun p => y p.1 + k p.2) (stage s B (s u)) + (V1 k - V1 (k ∘ .inl)) * bits σ' ≤
      setoidFamilyValue G w (fun p => y p.1 + k p.2) (stage s B σ') + (V1 k - V1 (k ∘ .inl)) * bits (s u) := by
  classical
  obtain ⟨ρ, hρ, hρ', hbits⟩ := exists_register hs hσ' ht h
  let D := B.filter fun v => s v ≤ s u
  have hD : D.Nonempty := ⟨u, mem_filter.2 ⟨hu, le_rfl⟩⟩
  let old : Finset (A ⊕ C) := univ.map Function.Embedding.inl
  have hold : old.Nonempty := univ_nonempty.map
  have tell := setoidValue_learn_le_add_mul_bits G w (fun p => y p.1 + k p.2) (κ := stage s B σ') (σ := ρ) (hD.product hold)
    (fun p hp => ?_) (D ×ˢ univ)
  · have hvol : vol k old = V1 (k ∘ .inl) := by
      rw [V1_eq_halfPerimeter, vol, Set.range_comp]
      simp [old]
    have hvol' : vol k univ = V1 k := by rw [V1_eq_halfPerimeter, vol, coe_univ, Set.image_univ]
    rw [union_eq_left.2 (product_subset_product_right (subset_univ _)), vol_product y k hD hold,
      vol_product y k hD (hold.mono (subset_univ _)), hvol, hvol'] at tell
    have : Nonempty (V × (A ⊕ C)) := ⟨(u, .inl (Classical.arbitrary A))⟩
    have known := setoidValue_antitone G w (fun p => y p.1 + k p.2) (κ := learn (stage s B σ') (D ×ˢ univ) ρ)
      (κ' := stage s B (s u)) ?_
    · nlinarith [mul_le_mul_of_nonneg_left hbits (sub_nonneg.2 (V1_inl_le k))]
    rintro ⟨v, a | c⟩
    · exact learn_le ..
    by_cases hv : v ∈ B
    · by_cases hvu : s v ≤ s u
      · rw [learn_of_mem _ _ (by simp [D, hv, hvu])]
        simp only [stage, hv, ite_true, sup_eq_right.2 hvu, sup_eq_right.2 (hvu.trans h)]
        exact hρ'
      · refine (learn_le ..).trans ?_
        simp only [stage, hv, ite_true, sup_eq_left.2 ((hnext v hv).resolve_left hvu)]
        exact le_sup_left
    · simp [stage, hv]
  · obtain ⟨hp1, hp2⟩ := mem_product.1 hp
    obtain ⟨a, -, ha⟩ := mem_map.1 hp2
    rw [show p = (p.1, .inl a) from Prod.ext rfl ha.symm]
    exact (mem_filter.1 hp1).2.trans hρ

theorem stage_le [Nonempty Ω] [Nonempty A] (hs : ∀ v, Invar Γ (s v)) (ht : ∀ v ∈ B, Trans Γ (s v)) (ξ : V → ℝ)
    (hξ : ∀ v ∈ B, ∀ v' ∈ B, ξ v ≤ ξ v' → s v ≤ s v') {u : V} (hu : u ∈ B) :
    setoidFamilyValue G w (fun p => y p.1 + k p.2) (stage s B (s u)) ≤
      setoidFamilyValue G w (fun p => y p.1 + k p.2) (stage s B ⊤) + (V1 k - V1 (k ∘ .inl)) * bits (s u) := by
  classical
  induction hn : #(B.filter fun v => ¬s v ≤ s u) using Nat.strong_induction_on generalizing u with | _ n ih => ?_
  rcases (B.filter fun v => ¬s v ≤ s u).eq_empty_or_nonempty with h0 | hne
  · have step := stage_step G w y k hu (hs u) invar_top ((ht u hu).mono le_top) le_top
      fun v hv => .inl (by simpa using filter_eq_empty_iff.1 h0 hv)
    rwa [bits_top, mul_zero, add_zero] at step
  · obtain ⟨u', hu', hmin⟩ := exists_min_image _ ξ hne
    obtain ⟨hB, hu'u⟩ := mem_filter.1 hu'
    have huu' : s u ≤ s u' := (le_total (ξ u) (ξ u')).elim (hξ u hu u' hB) fun h => absurd (hξ u' hB u hu h) hu'u
    have step := stage_step G w y k hu (hs u) (hs u') (ht u' hB) huu' fun v hv =>
      (em (s v ≤ s u)).imp_right fun h => hξ u' hB v hv (hmin v (mem_filter.2 ⟨hv, h⟩))
    have hlt : #(B.filter fun v => ¬s v ≤ s u') < n := by
      rw [← hn]
      refine card_lt_card ⟨monotone_filter_right _ fun v _ h h' => h (h'.trans huu'), fun h => ?_⟩
      exact (mem_filter.1 (h hu')).2 le_rfl
    linarith [ih _ hlt hB rfl]

end AbcFoundations.Tiling.Thickening
