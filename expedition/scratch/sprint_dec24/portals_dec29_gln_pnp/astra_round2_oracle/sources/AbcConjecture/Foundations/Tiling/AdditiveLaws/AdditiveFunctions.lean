module

public import AbcConjecture.Foundations.Tiling.AdditiveLaws.GrothendieckGroup

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.AdditiveLaws

open Algebra

variable {M L : Type*} [AddCommMonoid M] [Fintype L] {w : L → ℝ} {B : AddSubmonoid (M × ℝ)}

theorem eq_of_star (hw : ∀ ℓ, 0 < w ℓ) {t : L → ℝ} {r : ℝ} (hle : ∀ ℓ, t ℓ ≤ r)
    (hge : (∑ ℓ, w ℓ) * r ≤ ∑ ℓ, w ℓ * t ℓ) (ℓ : L) : t ℓ = r := by
  by_contra hne
  have := sum_lt_sum (s := univ) (fun ℓ _ => mul_le_mul_of_nonneg_left (hle ℓ) (hw ℓ).le)
    ⟨ℓ, mem_univ _, mul_lt_mul_of_pos_left (lt_of_le_of_ne (hle ℓ) hne) (hw ℓ)⟩
  rw [← sum_mul] at this
  linarith

theorem exists_additive_of_low (hw : ∀ ℓ, 0 < w ℓ) (q : L → M → ℝ) (hsub : ∀ ℓ a b, q ℓ (a + b) ≤ q ℓ a + q ℓ b)
    (hdouble : ∀ ℓ a, 2 * q ℓ a ≤ q ℓ (a + a)) (hlow : ∀ ℓ b, ∃ r, ∀ u, q ℓ u + r ≤ q ℓ (b + u))
    (hB : ∀ x ∈ B, x.2 ≤ ∑ ℓ, w ℓ * q ℓ x.1) :
    ∃ Δ : L → M →+ ℝ, (∀ ℓ a b c, Rel (q ℓ) a b c → Δ ℓ a ≤ Δ ℓ b + c) ∧ ∀ x ∈ B, x.2 ≤ ∑ ℓ, w ℓ * Δ ℓ x.1 := by
  classical
  choose p hp hrel hge using fun ℓ => exists_on_group (hsub ℓ) (hdouble ℓ) (hlow ℓ)
  have hp0 : ∀ ℓ, p ℓ 0 = 0 := fun ℓ =>
    le_antisymm (by simpa using hrel ℓ 0 0 0 (Rel.refl _ _)) (hp ℓ).zero_nonneg
  obtain ⟨f, hf, hc⟩ := exists_addHom (A := L → GrothendieckAddGroup M) (p := fun ξ => ∑ ℓ, w ℓ * p ℓ (ξ ℓ))
    (fun ξ η => by
      rw [← sum_add_distrib]
      exact sum_le_sum fun ℓ _ => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hp ℓ _ _) (hw ℓ).le)
    (by simp [hp0]) (fun (x : B) _ => GrothendieckAddGroup.of x.1.1) (fun x => x.1.2) (fun s => by
      have h₁ : (s.map fun x : B => x.1.2).sum = s.sum.1.2 :=
        (map_multiset_sum ((AddMonoidHom.snd M ℝ).comp B.subtype) s).symm
      have h₂ : ∀ ℓ, (s.map fun (x : B) (_ : L) => GrothendieckAddGroup.of x.1.1).sum ℓ =
          GrothendieckAddGroup.of s.sum.1.1 := fun ℓ => by
        clear h₁
        induction s using Multiset.induction_on with
        | empty => simp
        | cons x s ih =>
          rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, Pi.add_apply, ih, AddSubmonoid.coe_add,
            Prod.fst_add, map_add]
      rw [h₁]
      refine (hB _ s.sum.2).trans (sum_le_sum fun ℓ _ => ?_)
      rw [h₂]
      exact mul_le_mul_of_nonneg_left (hge ℓ _) (hw ℓ).le)
  have hsingle : ∀ ℓ ξ, f (Pi.single ℓ ξ) ≤ w ℓ * p ℓ ξ := fun ℓ ξ => by
    refine (hf _).trans (le_of_eq ?_)
    rw [sum_eq_single ℓ (fun ℓ' _ h => by rw [Pi.single_eq_of_ne h, hp0, mul_zero]) (by simp), Pi.single_eq_same]
  refine ⟨fun ℓ => AddMonoidHom.mk' (fun a => f (Pi.single ℓ (GrothendieckAddGroup.of a)) / w ℓ) fun a b => ?_,
    fun ℓ a b c h => ?_, fun x hx => ?_⟩
  · rw [map_add, Pi.single_add, map_add, add_div]
  · have h₁ := (hsingle ℓ _).trans (mul_le_mul_of_nonneg_left (hrel ℓ a b c h) (hw ℓ).le)
    rw [Pi.single_sub, map_sub] at h₁
    simp only [AddMonoidHom.mk'_apply]
    rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀' (hw ℓ)]
    exact h₁
  · refine (hc ⟨x, hx⟩).trans (le_of_eq ?_)
    simp only [AddMonoidHom.mk'_apply, fun ℓ y => mul_div_cancel₀ y (hw ℓ).ne']
    rw [← map_sum]
    exact congrArg f (univ_sum_single _).symm

def exactPairs (w : L → ℝ) (B : AddSubmonoid (M × ℝ)) (q : L → M → ℝ)
    (hsub : ∀ ℓ a b, q ℓ (a + b) ≤ q ℓ a + q ℓ b) (h0 : ∀ ℓ, q ℓ 0 = 0) : AddSubmonoid (M × ℝ) where
  carrier := {x | (x.1, (∑ ℓ, w ℓ) * x.2) ∈ B ∧ ∀ ℓ, q ℓ x.1 ≤ x.2}
  zero_mem' := ⟨by rw [Prod.snd_zero, mul_zero]; exact B.zero_mem, fun ℓ => (h0 ℓ).le⟩
  add_mem' := fun {x y} hx hy => ⟨by rw [Prod.snd_add, mul_add]; exact B.add_mem hx.1 hy.1,
    fun ℓ => (hsub ℓ _ _).trans (add_le_add (hx.2 ℓ) (hy.2 ℓ))⟩

theorem star_stab (hw : ∀ ℓ, 0 < w ℓ) {q : L → M → ℝ} (hsub : ∀ ℓ a b, q ℓ (a + b) ≤ q ℓ a + q ℓ b)
    {X : AddSubmonoid (M × ℝ)} (hX : ∀ x ∈ X, (x.1, (∑ ℓ, w ℓ) * x.2) ∈ B ∧ ∀ ℓ, q ℓ x.1 ≤ x.2)
    (hB : ∀ x ∈ B, x.2 ≤ ∑ ℓ, w ℓ * q ℓ x.1) : ∀ x ∈ B, x.2 ≤ ∑ ℓ, w ℓ * stab X (q ℓ) x.1 := by
  classical
  intro x hx
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hW : 0 ≤ ∑ ℓ, w ℓ := sum_nonneg fun ℓ _ => (hw ℓ).le
  set η := ε / (∑ ℓ, w ℓ + 1) with hη
  have hηpos : 0 < η := by positivity
  have hηε : (∑ ℓ, w ℓ) * η ≤ ε := by
    have : (∑ ℓ, w ℓ + 1) * η = ε := mul_div_cancel₀ _ (by positivity)
    linarith
  choose d hd using fun ℓ => exists_lt_of_ciInf_lt (lt_add_of_pos_right (stab X (q ℓ) x.1) hηpos)
  have key : ∀ ℓ, q ℓ (x.1 + (∑ ℓ, d ℓ).1.1) ≤ stab X (q ℓ) x.1 + η + (∑ ℓ, d ℓ).1.2 := fun ℓ => by
    rw [← add_sum_erase _ _ (mem_univ ℓ), AddSubmonoid.coe_add, Prod.fst_add, Prod.snd_add, ← add_assoc]
    linarith [hsub ℓ (x.1 + (d ℓ).1.1) (∑ i ∈ univ.erase ℓ, d i).1.1, hd ℓ,
      (hX _ (∑ i ∈ univ.erase ℓ, d i).2).2 ℓ]
  have h := (hB _ (B.add_mem hx (hX _ (∑ ℓ, d ℓ).2).1)).trans
    (sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (key ℓ) (hw ℓ).le)
  simp only [mul_add, sum_add_distrib, ← sum_mul, Prod.snd_add] at h
  linarith

theorem exists_additive_monoid (hw : ∀ ℓ, 0 < w ℓ) (q : L → M → ℝ) (hsub : ∀ ℓ a b, q ℓ (a + b) ≤ q ℓ a + q ℓ b)
    (hdouble : ∀ ℓ a, q ℓ (a + a) = 2 * q ℓ a)
    (hlow : ∀ a, ∃ d r, (d, (∑ ℓ, w ℓ) * r) ∈ B ∧ (∀ ℓ, q ℓ d ≤ r) ∧ ∀ ℓ, Rel (q ℓ) d a 0)
    (hB : ∀ x ∈ B, x.2 ≤ ∑ ℓ, w ℓ * q ℓ x.1) :
    ∃ Δ : L → M →+ ℝ, (∀ ℓ a b c, Rel (q ℓ) a b c → Δ ℓ a ≤ Δ ℓ b + c) ∧ ∀ x ∈ B, x.2 ≤ ∑ ℓ, w ℓ * Δ ℓ x.1 := by
  have h0 : ∀ ℓ, q ℓ 0 = 0 := fun ℓ => by
    have := hdouble ℓ 0
    rw [add_zero] at this
    linarith
  let X := exactPairs w B q hsub h0
  have hX : ∀ x ∈ X, ∀ ℓ, q ℓ x.1 = x.2 := fun x hx => eq_of_star hw hx.2 (hB _ hx.1)
  have hb : ∀ ℓ a, BddBelow (Set.range fun x : X => q ℓ (a + x.1.1) - x.1.2) := fun ℓ a => by
    obtain ⟨d, r, h₁, h₂, h₃⟩ := hlow a
    refine ⟨r, ?_⟩
    rintro _ ⟨x, rfl⟩
    have h₄ : q ℓ (d + x.1.1) = r + x.1.2 := hX _ (X.add_mem (show (d, r) ∈ X from ⟨h₁, h₂⟩) x.2) ℓ
    linarith [h₃ ℓ x.1.1]
  obtain ⟨Δ, hrel, hstar⟩ := exists_additive_of_low (B := B) hw (fun ℓ => stab X (q ℓ))
    (fun ℓ => stab_sub (hb ℓ) (hsub ℓ))
    (fun ℓ => stab_double (hb ℓ) (hsub ℓ) (fun a => (hdouble ℓ a).ge) fun x hx => hx.2 ℓ)
    (fun ℓ b => by
      obtain ⟨d, r, h₁, h₂, h₃⟩ := hlow b
      refine ⟨r, fun u => ?_⟩
      linarith [le_stab_add (hb ℓ) (show (d, r) ∈ X from ⟨h₁, h₂⟩) u, (h₃ ℓ).stab (hb ℓ) u])
    (star_stab hw hsub (fun x hx => hx) hB)
  exact ⟨Δ, fun ℓ a b c h => hrel ℓ a b c (h.stab (hb ℓ)), hstar⟩

end AbcFoundations.Tiling.AdditiveLaws
