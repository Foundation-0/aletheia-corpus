import AbcConjecture.NumberFields.RootDiscriminantBound.PresentationStatements.RandomMultiplier

noncomputable section
namespace AbcNumberFields.DegreeFree
open NumberField Module

variable {F : Type} [Field F] [NumberField F]

private theorem house_neg_eq (x : F) : house (-x) = house x := by
  simp only [house, map_neg, norm_neg]

private theorem house_sub_le_add (x z : F) : house (x - z) ≤ house x + house z := by
  rw [sub_eq_add_neg, ← house_neg_eq z]
  exact house_add_le x (-z)

private theorem inDual_zero : InDual (id : 𝓞 F → 𝓞 F) (0 : F) :=
  fun _ => ⟨0, by simp⟩

private theorem inDual_add {x z : F} (hx : InDual (id : 𝓞 F → 𝓞 F) x)
    (hz : InDual (id : 𝓞 F → 𝓞 F) z) : InDual (id : 𝓞 F → 𝓞 F) (x + z) := by
  intro i
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hz i
  exact ⟨m + n, by rw [add_mul, map_add, hm, hn]; push_cast; ring⟩

private theorem inDual_sub {x z : F} (hx : InDual (id : 𝓞 F → 𝓞 F) x)
    (hz : InDual (id : 𝓞 F → 𝓞 F) z) : InDual (id : 𝓞 F → 𝓞 F) (x - z) := by
  intro i
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hz i
  exact ⟨m - n, by rw [sub_mul, map_sub, hm, hn]; push_cast; ring⟩

private theorem inDual_mul_integer {x : F} (hx : InDual (id : 𝓞 F → 𝓞 F) x) (c : 𝓞 F) :
    InDual (id : 𝓞 F → 𝓞 F) ((c : F) * x) := by
  intro i
  obtain ⟨m, hm⟩ := hx (c * i)
  refine ⟨m, ?_⟩
  rw [← hm]
  simp only [id]
  push_cast
  congr 1
  ring

private def denominatorIdeal (y : F) : Ideal (𝓞 F) where
  carrier := {t | InDual (id : 𝓞 F → 𝓞 F) ((t : F) * y)}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    push_cast
    rw [add_mul]
    exact inDual_add ha hb
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    push_cast
    rw [zero_mul]
    exact inDual_zero
  smul_mem' := by
    intro c t ht
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at ht ⊢
    push_cast
    rw [mul_assoc]
    exact inDual_mul_integer ht c

theorem multiplierLineOf : MultiplierLineOf := by
  intro hlow F _ _ g R ε hR hε hRε
  by_cases hex : ∃ s₀ : 𝓞 F, s₀ ≠ 0 ∧ house (s₀ : F) ≤ R ∧
      ∃ η₀, InDual (id : 𝓞 F → 𝓞 F) η₀ ∧ house ((s₀ : F) * g - η₀) ≤ ε
  · obtain ⟨s₀, hs₀, hs₀R, η₀, hη₀, hη₀ε⟩ := hex
    have hs₀F : (s₀ : F) ≠ 0 := by exact_mod_cast hs₀
    refine ⟨η₀ / s₀, denominatorIdeal (η₀ / (s₀ : F)), ?_, fun s => Iff.rfl, ?_⟩
    · intro hbot
      have hmem : s₀ ∈ denominatorIdeal (η₀ / (s₀ : F)) := by
        change InDual (id : 𝓞 F → 𝓞 F) ((s₀ : F) * (η₀ / s₀))
        rwa [mul_div_cancel₀ _ hs₀F]
      rw [hbot, Ideal.mem_bot] at hmem
      exact hs₀ hmem
    · rintro s hsR ⟨η, hη, hηε⟩
      have hkey : (s : F) * η₀ = (s₀ : F) * η := by
        by_contra hne
        have hd : InDual (id : 𝓞 F → 𝓞 F) ((s : F) * η₀ - (s₀ : F) * η) :=
          inDual_sub (inDual_mul_integer hη₀ s) (inDual_mul_integer hη s₀)
        have hrw : (s : F) * η₀ - (s₀ : F) * η =
            (s₀ : F) * ((s : F) * g - η) - (s : F) * ((s₀ : F) * g - η₀) := by ring
        have hsmall : house ((s : F) * η₀ - (s₀ : F) * η) ≤ 2 * R * ε := by
          rw [hrw]
          calc _ ≤ house ((s₀ : F) * ((s : F) * g - η)) +
                house ((s : F) * ((s₀ : F) * g - η₀)) := house_sub_le_add _ _
            _ ≤ house (s₀ : F) * house ((s : F) * g - η) +
                house (s : F) * house ((s₀ : F) * g - η₀) :=
                add_le_add (house_mul_le _ _) (house_mul_le _ _)
            _ ≤ R * ε + R * ε :=
                add_le_add (mul_le_mul hs₀R hηε (house_nonneg _) hR)
                  (mul_le_mul hsR hη₀ε (house_nonneg _) hR)
            _ = 2 * R * ε := by ring
        have norms_le_uniformBound := hlow F _ hd (sub_ne_zero.mpr hne)
        nlinarith [mul_nonneg hR hε]
      have hsy : (s : F) * (η₀ / s₀) = η := by
        rw [mul_div_assoc', hkey, mul_div_cancel_left₀ _ hs₀F]
      refine ⟨?_, ?_⟩
      · change InDual (id : 𝓞 F → 𝓞 F) ((s : F) * (η₀ / s₀))
        rw [hsy]
        exact hη
      · rw [mul_sub, hsy]
        exact hηε
  · refine ⟨0, ⊤, top_ne_bot, fun s => ?_, ?_⟩
    · simp only [Submodule.mem_top, mul_zero, true_iff]
      exact inDual_zero
    · rintro s hsR ⟨η, hη, hηε⟩
      have hs : s = 0 := by
        by_contra hs
        exact hex ⟨s, hs, hsR, η, hη, hηε⟩
      subst hs
      refine ⟨Submodule.mem_top, ?_⟩
      simp [house, hε]

end AbcNumberFields.DegreeFree
