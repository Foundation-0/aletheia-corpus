/- Reading edition
Uses the fixed point count for a finite p-group acting on modular vectors to obtain at
least p fixed torsion points under a prime power action hypothesis.
-/

import P.AdditionalResults.T.TorsionParametrizationReductions

set_option autoImplicit false
noncomputable section
open NumberFieldHeights4 CategoryTheory MonObj Matrix Multiplicative MulAction

namespace TorsionPoints2.P.FixedTorsionBound

section
variable {GroupType β : Type} [Group GroupType] [Fintype β] [DecidableEq β]

def ev (n : ℕ+) : TorsionPoints2.ProfiniteIntegers →+* ZMod n := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp TorsionPoints2.ProfiniteIntegers.subtype

theorem reduce_matrix_eq_map_eval {κ : Type} (n : ℕ+) (u : Matrix κ β TorsionPoints2.ProfiniteIntegers) : TorsionPoints2.reduceMod4 n u = u.map (ev n) := rfl

def modularAction (L : TorsionPoints2.LatticeRepresentationData GroupType β) (n : ℕ+) : MulAction GroupType (β → ZMod n) where
  smul s p := TorsionPoints2.reduceMod4 n (L.ρ s) *ᵥ p
  one_smul p := by
    change TorsionPoints2.reduceMod4 n (L.ρ 1) *ᵥ p = p
    rw [map_one, reduce_matrix_eq_map_eval, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
  mul_smul s t p := by
    change TorsionPoints2.reduceMod4 n (L.ρ (s * t)) *ᵥ p = TorsionPoints2.reduceMod4 n (L.ρ s) *ᵥ (TorsionPoints2.reduceMod4 n (L.ρ t) *ᵥ p)
    rw [map_mul, reduce_matrix_eq_map_eval, reduce_matrix_eq_map_eval, reduce_matrix_eq_map_eval, Matrix.map_mul, mulVec_mulVec]

def pm (L : TorsionPoints2.LatticeRepresentationData GroupType β) (n : ℕ+) : GroupType →* Equiv.Perm (β → ZMod n) :=
  letI := modularAction L n
  { toFun := MulAction.toPerm
    map_one' := Equiv.ext (one_smul GroupType)
    map_mul' := fun s t => Equiv.ext (mul_smul s t) }

theorem modular_perm_apply (L : TorsionPoints2.LatticeRepresentationData GroupType β) (n : ℕ+) (s : GroupType) (p : β → ZMod n) :
    pm L n s p = TorsionPoints2.reduceMod4 n (L.ρ s) *ᵥ p := rfl
end

theorem prime_le_encard_fixed_points {β : Type} [Fintype β] [DecidableEq β] (n : ℕ+) [Fact (n : ℕ).Prime]
    (hβ : Fintype.card β ≠ 0) (S : Subgroup (Equiv.Perm (β → ZMod n))) (hS : IsPGroup (n : ℕ) S)
    (h0 : ∀ x ∈ S, x 0 = 0) : ((n : ℕ) : ℕ∞) ≤ (fixedPoints S (β → ZMod n)).encard := by
  have hDvdCard : (n : ℕ) ∣ Nat.card (β → ZMod n) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
    exact dvd_pow_self _ hβ
  have h1 : Nat.card (β → ZMod n) % n = Nat.card (fixedPoints S (β → ZMod n)) % n :=
    hS.card_modEq_card_fixedPoints _
  have hDvdFixed : (n : ℕ) ∣ Nat.card (fixedPoints S (β → ZMod n)) :=
    Nat.dvd_of_mod_eq_zero (by rw [← h1]; exact Nat.mod_eq_zero_of_dvd hDvdCard)
  have hFixedNonempty : (fixedPoints S (β → ZMod n)).Nonempty := ⟨0, fun x => h0 x.1 x.2⟩
  have hfin : (fixedPoints S (β → ZMod n)).Finite := Set.toFinite _
  haveI := hFixedNonempty.to_subtype
  rw [← hfin.cast_ncard_eq, ← Nat.card_coe_set_eq]
  exact_mod_cast Nat.le_of_dvd Nat.card_pos hDvdFixed

theorem perm_apply_eq_of_fixes_torsion {K : Ground2} {A : AbelianVariety2 K} {g : ℕ} (Φ : TorsionPoints2.LevelStructure3 A g) (n : ℕ+) (s : TorsionPoints2.absoluteGaloisGroup K)
    (h : ∀ P : TorsionPoints2.GeometricPoint2 A, P ^ (n : ℕ) = 1 → TorsionPoints2.act2 s P = P) (p : Siegel2.SymplecticIndex g → ZMod n) :
    pm Φ.L n s p = p := by
  have e := Φ.law s n p
  rw [h (Φ.t n (ofAdd p)) (((Φ.tEmbedding n).2 _).1 (MonoidHom.mem_range.2 ⟨_, rfl⟩))] at e
  rw [modular_perm_apply]
  exact (ofAdd.injective ((Φ.tEmbedding n).1 e)).symm

theorem change_support_weight_bound {K : Ground2} {A : AbelianVariety2 K} {g : ℕ} (Φ : TorsionPoints2.LevelStructure3 A g) (hg : g ≠ 0) (n : ℕ+)
    (hn : (n : ℕ).Prime) (H : Subgroup (TorsionPoints2.absoluteGaloisGroup K))
    (hs : ∀ s ∈ H, ∃ k : ℕ, ∀ P : TorsionPoints2.GeometricPoint2 A, P ^ (n : ℕ) = 1 → TorsionPoints2.act2 (s ^ (n : ℕ) ^ k) P = P) :
    ((n : ℕ) : ℕ∞) ≤ {P : TorsionPoints2.GeometricPoint2 A | IsOfFinOrder P ∧ ∀ s ∈ H, TorsionPoints2.act2 s P = P}.encard := by
  haveI := Fact.mk hn
  have hG : IsPGroup (n : ℕ) (H.map (pm Φ.L n)) := by
    rintro ⟨x, hx⟩
    obtain ⟨s, hMem143, rfl⟩ := Subgroup.mem_map.1 hx
    obtain ⟨k, hk⟩ := hs s hMem143
    refine ⟨k, Subtype.ext ?_⟩
    have e : pm Φ.L n (s ^ (n : ℕ) ^ k) = 1 := Equiv.ext (perm_apply_eq_of_fixes_torsion Φ n _ hk)
    rw [map_pow] at e
    simpa using e
  have hc : Fintype.card (Siegel2.SymplecticIndex g) ≠ 0 := by
    simp only [Siegel2.SymplecticIndex, Fintype.card_sum, Fintype.card_fin]; omega
  have hinj : Set.InjOn (fun p : Siegel2.SymplecticIndex g → ZMod n => Φ.t n (ofAdd p))
      (fixedPoints (H.map (pm Φ.L n)) (Siegel2.SymplecticIndex g → ZMod n)) :=
    fun p _ q _ h => ofAdd.injective ((Φ.tEmbedding n).1 h)
  refine (prime_le_encard_fixed_points n hc _ hG ?_).trans (hinj.encard_image.symm.le.trans (Set.encard_mono ?_))
  · intro x hx
    obtain ⟨s, -, rfl⟩ := Subgroup.mem_map.1 hx
    rw [modular_perm_apply, mulVec_zero]
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨isOfFinOrder_iff_pow_eq_one.2 ⟨(n : ℕ), n.pos,
      ((Φ.tEmbedding n).2 _).1 (MonoidHom.mem_range.2 ⟨_, rfl⟩)⟩, fun s hMem143 => ?_⟩
    have e : pm Φ.L n s p = p := hp ⟨pm Φ.L n s, Subgroup.mem_map_of_mem _ hMem143⟩
    rw [modular_perm_apply] at e
    show TorsionPoints2.act2 s (Φ.t n (ofAdd p)) = Φ.t n (ofAdd p)
    rw [Φ.law, e]

end TorsionPoints2.P.FixedTorsionBound

open NumberFieldHeights4 in
theorem TorsionPoints2.P.fixed_torsion_bound_of_cm_properties (hW : TorsionPoints2.CMFieldProperties2) : TorsionPoints2.FixedTorsionBound := by
  intro K _ A _ Φ X hT hd l hl hs
  have h := TorsionPoints2.P.FixedTorsionBound.change_support_weight_bound Φ hd ⟨l, hl.pos⟩ hl (fixingSubgroup (TorsionPoints2.absoluteGaloisGroup K) {ζ : Algebraic2 | IsOfFinOrder ζ})
    (fun s hMem143 => hs s fun ζ hζ => (mem_fixingSubgroup_iff _).1 hMem143 ζ hζ)
  have h' : (l : ℕ∞) ≤ _ := h
  have hsub : {P : TorsionPoints2.GeometricPoint2 A | IsOfFinOrder P ∧
        ∀ s ∈ fixingSubgroup (TorsionPoints2.absoluteGaloisGroup K) {ζ : Algebraic2 | IsOfFinOrder ζ}, TorsionPoints2.act2 s P = P} ⊆
      {P : TorsionPoints2.GeometricPoint2 A | IsOfFinOrder P ∧
        ∀ s : Algebraic2 ≃ₐ[K] Algebraic2, (∀ x, TorsionPoints2.IsCM2 x → s x = x) → TorsionPoints2.act2 s P = P} :=
    fun P hP => ⟨hP.1, fun s hs' => hP.2 s ((mem_fixingSubgroup_iff _).2 fun ζ hζ => hs' ζ (hW.1 ζ hζ))⟩
  exact_mod_cast h'.trans ((Set.encard_mono hsub).trans hT.1)
