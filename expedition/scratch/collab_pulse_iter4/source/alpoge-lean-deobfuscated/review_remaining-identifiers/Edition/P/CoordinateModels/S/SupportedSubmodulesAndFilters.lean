/- Reading edition
Develops supported submodules of finitely supported vectors over ZMod, support filters,
unipotent automorphisms from square-zero maps, and shows level compatibility survives
coordinate removal, support restriction and suitable maps.
-/

module

public import P.CoordinateModels.O.OverClosureAndLevelCompatibility
public import P.CoordinateModels.F.FinitaryTransvectionsAndLevelSets

@[expose] public section

open Filter Finsupp
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {p m : ℕ}

abbrev supportedOn (p m : ℕ) (S : Set ℕ) : Condition p m := Finsupp.supported _ _ S

theorem mem_supportedOn_iff {S : Set ℕ} {v : LevelVector p m} : v ∈ supportedOn p m S ↔ ∀ l, l ∉ S → v l = 0 :=
  Finsupp.mem_supported' _ _

theorem basisVector_mem_supportedOn {S : Set ℕ} {l : ℕ} (h : l ∈ S) : (basisVector l : LevelVector p m) ∈ supportedOn p m S :=
  Finsupp.single_mem_supported _ _ h

theorem supportedOn_mono {S T : Set ℕ} (h : S ⊆ T) : supportedOn p m S ≤ supportedOn p m T :=
  Finsupp.supported_mono h

theorem map_supportedOn_le {S : Set ℕ} {f : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] LevelVector p m} {N : Condition p m}
    (h : ∀ l ∈ S, f (basisVector l) ∈ N) : (supportedOn p m S).map f ≤ N := by
  rw [supportedOn, Finsupp.supported_eq_span_single, Submodule.map_span_le]
  exact fun _ ⟨l, hl, e⟩ => e ▸ h l hl

theorem map_eq_of_le_ker_sub {B : Condition p m} {f g : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] LevelVector p m}
    (h : ∀ v ∈ B, f v = g v) : B.map f = B.map g := by
  ext
  exact exists_congr fun y => and_congr_right fun hy => by rw [h y hy]

theorem exists_finset_supportedOn_of_fg {B : Condition p m} (h : B.FG) : ∃ s : Finset ℕ, B ≤ supportedOn p m s := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t.biUnion Finsupp.support, Submodule.span_le.2 fun v hWitness => mem_supportedOn_iff.2 fun l hl =>
    Finsupp.notMem_support_iff.1 fun h' => hl (Finset.mem_biUnion.2 ⟨v, hWitness, h'⟩)⟩

theorem exists_finsupp_eq_on_finset (s : Finset ℕ) (w : ℕ → ℤ) : ∃ k : ℕ →₀ ℤ, ∀ l ∈ s, k l = w l :=
  ⟨Finsupp.indicator s fun l _ => w l, fun _ hl => Finsupp.indicator_of_mem hl _⟩

def restrictedStabilizer (S : Set ℕ) [DecidablePred (· ∈ S)] : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] LevelVector p m where
  toFun := Finsupp.filter (· ∈ S)
  map_add' _ _ := Finsupp.filter_add
  map_smul' _ _ := Finsupp.filter_smul

theorem filterMap_apply (S : Set ℕ) [DecidablePred (· ∈ S)] (v : LevelVector p m) (l : ℕ) :
    restrictedStabilizer S v l = if l ∈ S then v l else 0 := rfl

theorem filter_eq_self_of_mem {S : Set ℕ} [DecidablePred (· ∈ S)] {v : LevelVector p m} (h : v ∈ supportedOn p m S) :
    restrictedStabilizer S v = v := by
  ext l
  rw [filterMap_apply]
  split_ifs with hl
  exacts [rfl, (mem_supportedOn_iff.1 h l hl).symm]

theorem filter_eq_zero_of_mem_compl {S : Set ℕ} [DecidablePred (· ∈ S)] {v : LevelVector p m}
    (h : v ∈ supportedOn p m Sᶜ) : restrictedStabilizer S v = 0 := by
  ext l
  rw [filterMap_apply]
  split_ifs with hl
  exacts [mem_supportedOn_iff.1 h l (not_not.2 hl), rfl]

theorem eraseCoordinate_apply (a : ℕ) (v : LevelVector p m) (l : ℕ) : eraseCoordinate a v l = if l = a then 0 else v l := by
  rcases eq_or_ne l a with rfl | h
  · simp [eraseCoordinate]
  · simp [eraseCoordinate, Finsupp.single_apply, h, h.symm]

def unipotentOfSquareZero (φ : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] LevelVector p m) (h2 : ∀ v, φ (φ v) = 0)
    (h0 : ∀ᶠ l in atTop, φ (basisVector l) = 0) : LinearGroup p m :=
  ⟨{ LinearMap.id + φ with
      invFun := fun v => v - φ v
      left_inv := fun v => by simp [h2]
      right_inv := fun v => by simp [h2] },
    h0.mono fun l hl => by
      change basisVector l + φ (basisVector l) = basisVector l
      rw [hl, add_zero]⟩

theorem unipotent_preserves_levels {φ : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] LevelVector p m} (h2 : ∀ v, φ (φ v) = 0)
    (h0 : ∀ᶠ l in atTop, φ (basisVector l) = 0) {k : ℕ →₀ ℤ} (hk : ∀ l, φ (basisVector l) ∈ levelSet p m k (k l)) :
    mapsLevels (unipotentOfSquareZero φ h2 h0) k k := fun c => by
  have hN : ∀ v ∈ levelSet p m k c, φ v ∈ levelSet p m k c := fun v hWitness =>
    map_supportedOn_le (S := {l | k l = c}) (fun l hl => hl ▸ hk l) (Submodule.mem_map_of_mem hWitness)
  refine modularAction_eq_of_mem_iff fun v => ⟨fun h => ?_, fun h => add_mem h (hN v h)⟩
  change v + φ v ∈ _ at h
  simpa [h2] using sub_mem h (hN _ h)

variable [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} {X : TorusOrbits m Ω κ}

theorem fg_of_le2 {N N' : Condition p m} (h : N'.FG) (le : N ≤ N') : N.FG :=
  Submodule.FG.of_le h le

namespace TorusOrbits
namespace levelCompatible
variable {k k' : ℕ →₀ ℤ} {B : Condition p m}

theorem congr (hB : B.FG) (e : B ≤ supportedOn p m {l | k l = k' l}) (h : X.levelCompatible k B) :
    X.levelCompatible k' B := by
  simpa using h.add (of_homogeneous (.inl hB) (homogeneous_of_le_grade (c := 0) fun v hWitness =>
    mem_grade_iff.2 fun l hl => mem_supportedOn_iff.1 (e hWitness) l fun h' => hl (by simp [show k l = k' l from h']))
    : X.levelCompatible (k' - k) B)

theorem map_filter_compl (hB : B.FG) (h : X.levelCompatible k B) (s : Finset ℕ) : X.levelCompatible k (B.map (restrictedStabilizer (↑s)ᶜ)) := by
  induction s using Finset.induction_on with
  | empty =>
    convert h using 1
    rw [map_eq_of_le_ker_sub (g := LinearMap.id) fun v _ => by ext l; simp [filterMap_apply], Submodule.map_id]
  | insert a s ha ih =>
    convert (ih.proj (hB.map _) a).congr ((hB.map _).map _) ?_ using 1
    · rw [← Submodule.map_comp]
      refine map_eq_of_le_ker_sub fun v _ => ?_
      ext l
      by_cases hl : l = a <;> by_cases hs : l ∈ s <;> simp [filterMap_apply, eraseCoordinate_apply, hl, hs]
    · rintro _ ⟨v, -, rfl⟩
      refine mem_supportedOn_iff.2 fun l hl => ?_
      obtain rfl : l = a := by_contra fun hla => hl (Finsupp.erase_ne hla)
      simp [eraseCoordinate_apply]

theorem cut2 (hB : B.FG) (h : X.levelCompatible k B) (s : Finset ℕ) : X.levelCompatible k (B ⊓ supportedOn p m (↑s)ᶜ) := by
  induction s using Finset.induction_on with
  | empty => simpa using h
  | insert a s ha ih =>
    have e : B ⊓ supportedOn p m (↑(insert a s))ᶜ = B ⊓ supportedOn p m (↑s)ᶜ ⊓ hyp 1 a := by
      ext v
      simp only [Submodule.mem_inf, mem_supportedOn_iff, mem_hyp_one_iff, Set.mem_compl_iff, not_not,
        Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe]
      exact ⟨fun ⟨hWitness, h⟩ => ⟨⟨hWitness, fun l hl => h l (.inr hl)⟩, h a (.inl rfl)⟩,
        fun ⟨⟨hWitness, h⟩, ha⟩ => ⟨hWitness, fun l hl => hl.elim (· ▸ ha) (h l)⟩⟩
    rw [e]
    refine (ih.inf2 (fg_of_le2 hB inf_le_left) a).congr
      (fg_of_le2 hB (inf_le_left.trans inf_le_left)) fun v hWitness => mem_supportedOn_iff.2 fun l hl => ?_
    obtain rfl : l = a := by_contra fun hla => hl (Finsupp.erase_ne hla)
    exact mem_hyp_one_iff.1 hWitness.2

theorem map_of_disjoint_support (hB : B.FG) {s : Finset ℕ} (hs : B ≤ supportedOn p m s)
    {f : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] LevelVector p m} (hf : ∀ l ∈ s, f (basisVector l) ∈ supportedOn p m (↑s)ᶜ)
    (hk : ∀ l ∈ s, f (basisVector l) ∈ levelSet p m k (k l)) (h : X.levelCompatible k B) : X.levelCompatible k (B.map f) := by
  have fs : ∀ {w : LevelVector p m}, w ∈ supportedOn p m s → f w ∈ supportedOn p m (↑s)ᶜ := fun hw =>
    map_supportedOn_le hf (Submodule.mem_map_of_mem hw)
  have hImageMem : ∀ w : LevelVector p m, restrictedStabilizer (↑s) w ∈ supportedOn p m s := fun w =>
    mem_supportedOn_iff.2 fun _ hl => if_neg hl
  have h2 : ∀ v, (f ∘ₗ restrictedStabilizer (↑s)) ((f ∘ₗ restrictedStabilizer (↑s)) v) = 0 := fun v => by
    simp only [LinearMap.comp_apply]
    rw [filter_eq_zero_of_mem_compl (fs (hImageMem v)), map_zero]
  have h0 : ∀ᶠ l in atTop, (f ∘ₗ restrictedStabilizer (↑s)) (basisVector l) = 0 :=
    (eventually_gt_atTop (s.sup id)).mono fun l hl => by
      rw [LinearMap.comp_apply, filter_eq_zero_of_mem_compl (basisVector_mem_supportedOn (S := (↑s)ᶜ)
        fun h => (Finset.le_sup (f := id) h).not_gt hl), map_zero]
  have hg : mapsLevels (unipotentOfSquareZero _ h2 h0) k k := unipotent_preserves_levels h2 h0 fun l => by
    by_cases hl : l ∈ s
    · rw [LinearMap.comp_apply, filter_eq_self_of_mem (basisVector_mem_supportedOn (S := ↑s) hl)]
      exact hk l hl
    · rw [LinearMap.comp_apply, filter_eq_zero_of_mem_compl (basisVector_mem_supportedOn (S := (↑s)ᶜ) hl), map_zero]
      exact zero_mem _
  convert (h.map hg (.inl hB)).map_filter_compl (hB.map _) s using 1
  rw [← Submodule.map_comp]
  refine map_eq_of_le_ker_sub fun v hWitness => ?_
  have hv' := hs hWitness
  change f v = restrictedStabilizer (↑s)ᶜ (v + (f ∘ₗ restrictedStabilizer ↑s) v)
  rw [LinearMap.comp_apply, filter_eq_self_of_mem hv', map_add,
    filter_eq_zero_of_mem_compl (by rwa [compl_compl]), zero_add, filter_eq_self_of_mem (fs hv')]
end levelCompatible
end TorusOrbits
end AuxiliaryTheory.CoordinateModels
