module

public import AbcConjecture.Foundations.WittJets.LevelOperators.Cancellation
public import AbcConjecture.Foundations.WittJets.LevelOperators.GeneralLinear

@[expose] public section

open Filter Finsupp
noncomputable section
namespace AbcFoundations.WittJets
open HCone AbcFoundations.JetTheory
variable {p m : ℕ}

abbrev onS (p m : ℕ) (S : Set ℕ) : Sm p m := Finsupp.supported _ _ S

theorem mem_coordSpan_iff {S : Set ℕ} {v : AA p m} : v ∈ onS p m S ↔ ∀ l, l ∉ S → v l = 0 := Finsupp.mem_supported' _ _

theorem eA_mem_onS_of_mem {S : Set ℕ} {l : ℕ} (h : l ∈ S) : (eA l : AA p m) ∈ onS p m S :=
  Finsupp.single_mem_supported _ _ h

theorem coordSpan_mono {S T : Set ℕ} (h : S ⊆ T) : onS p m S ≤ onS p m T := Finsupp.supported_mono h

theorem map_coordSpan_le {S : Set ℕ} {f : AA p m →ₗ[ZMod (p ^ (m + 1))] AA p m} {N : Sm p m}
    (h : ∀ l ∈ S, f (eA l) ∈ N) : (onS p m S).map f ≤ N := by
  rw [onS, Finsupp.supported_eq_span_single, Submodule.map_span_le]
  rintro _ ⟨l, hl, rfl⟩
  exact h l hl

theorem map_congr {B : Sm p m} {f g : AA p m →ₗ[ZMod (p ^ (m + 1))] AA p m} (h : ∀ v ∈ B, f v = g v) :
    B.map f = B.map g :=
  SetLike.coe_injective (Set.image_congr h)

theorem exists_le_coordSpan_of_fg {B : Sm p m} (h : B.FG) : ∃ s : Finset ℕ, B ≤ onS p m s := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨t.biUnion Finsupp.support, Submodule.span_le.2 fun v hv => ?_⟩
  exact (Finsupp.mem_supported _ _).2 (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem Finsupp.support hv))

theorem exists_weight (s : Finset ℕ) (w : ℕ → ℤ) : ∃ k : ℕ →₀ ℤ, ∀ l ∈ s, k l = w l :=
  ⟨Finsupp.indicator s fun l _ => w l, fun _ hl => Finsupp.indicator_of_mem hl _⟩

def keep (S : Set ℕ) [DecidablePred (· ∈ S)] : AA p m →ₗ[ZMod (p ^ (m + 1))] AA p m where
  toFun := Finsupp.filter (· ∈ S)
  map_add' _ _ := Finsupp.filter_add
  map_smul' _ _ := Finsupp.filter_smul

theorem keep_apply (S : Set ℕ) [DecidablePred (· ∈ S)] (v : AA p m) (l : ℕ) :
    keep S v l = if l ∈ S then v l else 0 := rfl

theorem keep_of_mem {S : Set ℕ} [DecidablePred (· ∈ S)] {v : AA p m} (h : v ∈ onS p m S) : keep S v = v := by
  ext l
  rw [keep_apply]
  split_ifs with hl
  · rfl
  · exact (mem_coordSpan_iff.1 h l hl).symm

theorem keep_of_mem_compl {S : Set ℕ} [DecidablePred (· ∈ S)] {v : AA p m} (h : v ∈ onS p m Sᶜ) : keep S v = 0 := by
  ext l
  rw [keep_apply]
  split_ifs with hl
  · exact mem_coordSpan_iff.1 h l (not_not.2 hl)
  · rfl

theorem prj_apply (a : ℕ) (v : AA p m) (l : ℕ) : prj a v l = if l = a then 0 else v l := by
  by_cases h : l = a <;> simp [prj, h]

def unip (φ : AA p m →ₗ[ZMod (p ^ (m + 1))] AA p m) (h2 : ∀ v, φ (φ v) = 0) (h0 : ∀ᶠ l in atTop, φ (eA l) = 0) :
    FinitaryGLZModPow p m :=
  ⟨{ LinearMap.id + φ with
      invFun := fun v => v - φ v
      left_inv := fun v => by simp [h2]
      right_inv := fun v => by simp [h2] },
    h0.mono fun l hl => by
      change eA l + φ (eA l) = eA l
      rw [hl, add_zero]⟩

theorem grMap_unip {φ : AA p m →ₗ[ZMod (p ^ (m + 1))] AA p m} (h2 : ∀ v, φ (φ v) = 0)
    (h0 : ∀ᶠ l in atTop, φ (eA l) = 0) {k : ℕ →₀ ℤ} (hk : ∀ l, φ (eA l) ∈ onW p m k (k l)) :
    GrMap (unip φ h2 h0) k k := by
  intro c
  have hφ : ∀ v ∈ onW p m k c, φ v ∈ onW p m k c := fun v hv =>
    map_coordSpan_le (S := {l | k l = c}) (fun l (hl : k l = c) => hl ▸ hk l) ⟨v, hv, rfl⟩
  refine le_antisymm ?_ fun v hv => ⟨v - φ v, sub_mem hv (hφ v hv), ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact add_mem hv (hφ v hv)
  · exact (unip φ h2 h0).1.apply_symm_apply v

variable [Fact p.Prime] {Ω : FiniteLengthSystem.{0} (Kb p)} {κ : ℝ} {X : ExactModuleSystem m Ω κ}

theorem fg_of_le' {N N' : Sm p m} (h : N'.FG) (le : N ≤ N') : N.FG := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  exact h.of_le le

namespace ExactModuleSystem
namespace ModuleWeightFixedProperty
variable {k k' : ℕ →₀ ℤ} {B : Sm p m}

theorem congr (hB : B.FG) (e : B ≤ onS p m {l | k l = k' l}) (h : X.ModuleWeightFixedProperty k B) : X.ModuleWeightFixedProperty k' B := by
  have h0 : X.ModuleWeightFixedProperty (k' - k) B := of_homog (.inl hB) <| homog_of_le (c := 0) <|
    e.trans <| coordSpan_mono fun l (hl : k l = k' l) => show (k' - k) l = 0 by simp [hl]
  simpa using h.add h0

theorem kill (hB : B.FG) (h : X.ModuleWeightFixedProperty k B) (s : Finset ℕ) : X.ModuleWeightFixedProperty k (B.map (keep (↑s)ᶜ)) := by
  induction s using Finset.induction_on with
  | empty =>
    have : (keep (↑(∅ : Finset ℕ))ᶜ : AA p m →ₗ[_] _) = LinearMap.id := by
      ext1 v; ext1; ext l; simp [keep_apply]
    rwa [this, Submodule.map_id]
  | insert a s _ ih =>
    have e : (keep (↑(insert a s))ᶜ : AA p m →ₗ[_] _) = prj a ∘ₗ keep (↑s)ᶜ := by
      refine LinearMap.ext fun v => Finsupp.ext fun l => ?_
      by_cases hl : l = a <;> simp [keep_apply, prj_apply, hl]
    rw [e, Submodule.map_comp]
    refine (ih.proj (hB.map _) a).congr ((hB.map _).map _) ?_
    rintro _ ⟨v, -, rfl⟩
    refine mem_coordSpan_iff.2 fun l hl => ?_
    by_cases hla : l = a
    · simp [prj_apply, hla]
    · exact absurd (Finsupp.erase_ne hla) hl

theorem cut (hB : B.FG) (h : X.ModuleWeightFixedProperty k B) (s : Finset ℕ) : X.ModuleWeightFixedProperty k (B ⊓ onS p m (↑s)ᶜ) := by
  induction s using Finset.induction_on with
  | empty => simpa [onS] using h
  | insert a s _ ih =>
    have e : B ⊓ onS p m (↑(insert a s))ᶜ = B ⊓ onS p m (↑s)ᶜ ⊓ hyp 1 a := by
      ext v
      simp only [Submodule.mem_inf, mem_coordSpan_iff, mem_hyp, Set.mem_compl_iff, not_not, Finset.mem_coe,
        Finset.forall_mem_insert]
      tauto
    rw [e]
    refine (ih.inf (fg_of_le' hB inf_le_left) a).congr (fg_of_le' hB (inf_le_left.trans inf_le_left)) ?_
    rintro v ⟨-, hv⟩
    refine mem_coordSpan_iff.2 fun l hl => ?_
    by_cases hla : l = a
    · exact hla ▸ mem_hyp.1 hv
    · exact absurd (Finsupp.erase_ne hla) hl

theorem map_fresh (hB : B.FG) {s : Finset ℕ} (hs : B ≤ onS p m s) {f : AA p m →ₗ[ZMod (p ^ (m + 1))] AA p m}
    (hf : ∀ l ∈ s, f (eA l) ∈ onS p m (↑s)ᶜ) (hk : ∀ l ∈ s, f (eA l) ∈ onW p m k (k l)) (h : X.ModuleWeightFixedProperty k B) :
    X.ModuleWeightFixedProperty k (B.map f) := by
  set φ : AA p m →ₗ[ZMod (p ^ (m + 1))] AA p m := f ∘ₗ keep (↑s) with hφ
  have off : ∀ l, l ∉ s → φ (eA l) = 0 := fun l hl => by
    rw [hφ, LinearMap.comp_apply, keep_of_mem_compl (eA_mem_onS_of_mem hl), map_zero]
  have on : ∀ v ∈ onS p m s, φ v = f v := fun v hv => by rw [hφ, LinearMap.comp_apply, keep_of_mem hv]
  have im : ∀ v, φ v ∈ onS p m (↑s)ᶜ := fun v =>
    map_coordSpan_le hf ⟨keep (↑s) v, mem_coordSpan_iff.2 fun l hl => by rw [keep_apply, ite_eq_right hl], rfl⟩
  have h2 : ∀ v, φ (φ v) = 0 := fun v => by
    rw [hφ, LinearMap.comp_apply, keep_of_mem_compl (im v), map_zero]
  have h0 : ∀ᶠ l in atTop, φ (eA l) = 0 :=
    (eventually_gt_atTop (s.sup id)).mono fun l hl => off l fun hs => (Finset.le_sup (f := id) hs).not_gt hl
  have hk' : ∀ l, φ (eA l) ∈ onW p m k (k l) := fun l => by
    by_cases hl : l ∈ s
    · exact on _ (eA_mem_onS_of_mem hl) ▸ hk l hl
    · exact off l hl ▸ zero_mem _
  have key : X.ModuleWeightFixedProperty k ((B.map (LinearMap.id + φ)).map (keep (↑s)ᶜ)) :=
    (h.map (grMap_unip h2 h0 hk') (.inl hB)).kill (hB.map _) s
  rw [← Submodule.map_comp] at key
  refine map_congr (fun v hv => ?_) ▸ key
  change keep (↑s)ᶜ (v + φ v) = f v
  rw [map_add, keep_of_mem (im v), keep_of_mem_compl (by simpa using hs hv), zero_add, on v (hs hv)]
end ModuleWeightFixedProperty
end ExactModuleSystem
end AbcFoundations.WittJets
