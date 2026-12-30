module

public import AbcConjecture.Foundations.WittJets.LevelOperators.WeightClosure.ClosureRules

@[expose] public section

open Filter Finsupp
noncomputable section
namespace AbcFoundations.WittJets
open HCone AbcFoundations.JetTheory
variable {p m : ℕ}

abbrev renameBasis (p m : ℕ) (r : ℕ → ℕ) : AA p m →ₗ[ZMod (p ^ (m + 1))] AA p m := Finsupp.lmapDomain _ _ r

theorem rename_eA (r : ℕ → ℕ) (l : ℕ) : renameBasis p m r (eA l) = eA (r l) := Finsupp.mapDomain_single

theorem rename_comp_rename₂ (r r' : ℕ → ℕ) : renameBasis p m r ∘ₗ renameBasis p m r' = renameBasis p m (r ∘ r') := (Finsupp.lmapDomain_comp _ _ _ _).symm

theorem rename_comp_rename_eq_id {r r' : ℕ → ℕ} (h : ∀ l, r (r' l) = l) : renameBasis p m r ∘ₗ renameBasis p m r' = LinearMap.id := by
  rw [rename_comp_rename₂, show r ∘ r' = id from funext h, renameBasis, Finsupp.lmapDomain_id]

theorem map_rename_le_coordSpan {B : Sm p m} {S T : Set ℕ} {r : ℕ → ℕ} (hB : B ≤ onS p m S) (h : ∀ l ∈ S, r l ∈ T) :
    B.map (renameBasis p m r) ≤ onS p m T :=
  (Submodule.map_mono hB).trans (map_coordSpan_le fun l hl => rename_eA r l ▸ eA_mem_onS_of_mem (h l hl))

theorem le_coordSpan_univ (B : Sm p m) : B ≤ onS p m Set.univ := fun _ _ => mem_coordSpan_iff.2 fun _ h => absurd trivial h

theorem mem_coordSpan_inter {S T : Set ℕ} {v : AA p m} : v ∈ onS p m (S ∩ T) ↔ v ∈ onS p m S ∧ v ∈ onS p m T := by
  rw [onS, Finsupp.supported_inter, Submodule.mem_inf]

def Grd (f : AA p m →ₗ[ZMod (p ^ (m + 1))] AA p m) (w w' : ℕ → ℤ) : Prop :=
  ∀ l, f (eA l) ∈ onS p m {l' | w' l' = w l}

theorem graded_rename {r : ℕ → ℕ} {w w' : ℕ → ℤ} (h : ∀ l, w' (r l) = w l) : Grd (renameBasis p m r) w w' :=
  fun l => rename_eA (p := p) (m := m) r l ▸ eA_mem_onS_of_mem (h l)

theorem Grd.sub {f g : AA p m →ₗ[ZMod (p ^ (m + 1))] AA p m} {w w' : ℕ → ℤ} (hf : Grd f w w') (hg : Grd g w w') :
    Grd (f - g) w w' := fun l => sub_mem (hf l) (hg l)

theorem Grd.smul {f : AA p m →ₗ[ZMod (p ^ (m + 1))] AA p m} {w w' : ℕ → ℤ} (hf : Grd f w w')
    (c : ZMod (p ^ (m + 1))) : Grd (c • f) w w' := fun l => Submodule.smul_mem _ c (hf l)

variable [Fact p.Prime] {Ω : FiniteLengthSystem.{0} (Kb p)} {κ : ℝ} {X : ExactModuleSystem m Ω κ}

namespace ExactModuleSystem
variable (X) in
def IsFineForWeight (w : ℕ → ℤ) (B : Sm p m) : Prop :=
  B.FG ∧ ∀ k : ℕ →₀ ℤ, B ≤ onS p m {l | k l = w l} → X.ModuleWeightFixedProperty k B

namespace IsFineForWeight
variable {w w' : ℕ → ℤ} {B B' : Sm p m} {f : AA p m →ₗ[ZMod (p ^ (m + 1))] AA p m}

theorem of {k : ℕ →₀ ℤ} (hB : B.FG) (e : B ≤ onS p m {l | k l = w l}) (h : X.ModuleWeightFixedProperty k B) : X.IsFineForWeight w B :=
  ⟨hB, fun _ e' => h.congr hB fun _ hv =>
    coordSpan_mono (fun _ hl => hl.1.trans hl.2.symm) (mem_coordSpan_inter.2 ⟨e hv, e' hv⟩)⟩

theorem totalWeight_of_finsupp_weight {k : ℕ →₀ ℤ} (hB : B.FG) (h : X.ModuleWeightFixedProperty k B) : X.IsFineForWeight k B :=
  of hB (fun _ _ => mem_coordSpan_iff.2 fun _ hl => absurd rfl hl) h

theorem auxiliary_fact {k : ℕ →₀ ℤ} (h : X.IsFineForWeight k B) : X.ModuleWeightFixedProperty k B := h.2 k fun _ _ => mem_coordSpan_iff.2 fun _ hl => absurd rfl hl

theorem congr (h : X.IsFineForWeight w B) (e : B ≤ onS p m {l | w l = w' l}) : X.IsFineForWeight w' B :=
  ⟨h.1, fun k e' => h.2 k fun _ hv =>
    coordSpan_mono (fun _ hl => hl.1.trans hl.2.symm) (mem_coordSpan_inter.2 ⟨e' hv, e hv⟩)⟩

theorem homog (hB : B.FG) {c : ℤ} (e : B ≤ onS p m {l | w l = c}) : X.IsFineForWeight w B :=
  ⟨hB, fun _ e' => .of_homog (.inl hB) <| homog_of_le (c := c) fun _ hv =>
    coordSpan_mono (fun _ hl => hl.1.trans hl.2) (mem_coordSpan_inter.2 ⟨e' hv, e hv⟩)⟩

theorem bot : X.IsFineForWeight w ⊥ := homog Submodule.fg_bot (c := 0) bot_le

theorem add (h : X.IsFineForWeight w B) (h' : X.IsFineForWeight w' B) : X.IsFineForWeight (w + w') B := by
  obtain ⟨s, hs⟩ := exists_le_coordSpan_of_fg h.1
  obtain ⟨k, hk⟩ := exists_weight s w
  obtain ⟨k', hk'⟩ := exists_weight s w'
  refine of h.1 (hs.trans (coordSpan_mono fun l hl => ?_))
    ((h.2 k (hs.trans (coordSpan_mono hk))).add (h'.2 k' (hs.trans (coordSpan_mono hk'))))
  exact congrArg₂ (· + ·) (hk l hl) (hk' l hl)

theorem cut (h : X.IsFineForWeight w B) (T : Set ℕ) : X.IsFineForWeight w (B ⊓ onS p m T) := by
  classical
  obtain ⟨s, hs⟩ := exists_le_coordSpan_of_fg h.1
  obtain ⟨k, hk⟩ := exists_weight s w
  have e : B ⊓ onS p m (↑(s.filter (· ∉ T)))ᶜ = B ⊓ onS p m T := by
    refine le_antisymm (fun v hv => ⟨hv.1, ?_⟩) (inf_le_inf_left _ (coordSpan_mono fun l hl => by simp [hl]))
    refine coordSpan_mono (fun l hl => ?_) (mem_coordSpan_inter.2 ⟨hs hv.1, hv.2⟩)
    by_contra hT
    exact hl.2 (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hl.1, hT⟩))
  exact of (fg_of_le' h.1 inf_le_left) (inf_le_left.trans (hs.trans (coordSpan_mono hk)))
    (e ▸ (h.2 k (hs.trans (coordSpan_mono hk))).cut h.1 _)

theorem map_fresh (h : X.IsFineForWeight w B) {s t : Finset ℕ} (hs : B ≤ onS p m s) (d : Disjoint s t)
    (hf : ∀ l ∈ s, f (eA l) ∈ onS p m (t ∩ {l' | w l' = w l})) : X.IsFineForWeight w (B.map f) := by
  obtain ⟨k, hk⟩ := exists_weight (s ∪ t) w
  have hks : ∀ l ∈ s, k l = w l := fun l hl => hk l (Finset.mem_union_left _ hl)
  have hkt : ∀ l ∈ t, k l = w l := fun l hl => hk l (Finset.mem_union_right _ hl)
  refine of (h.1.map f) ((Submodule.map_mono hs).trans (map_coordSpan_le fun l hl => ?_))
    (ModuleWeightFixedProperty.map_fresh h.1 hs (fun l hl => ?_) (fun l hl => ?_) (h.2 k (hs.trans (coordSpan_mono hks))))
  · exact coordSpan_mono (fun l' hl' => hkt l' hl'.1) (hf l hl)
  · exact coordSpan_mono (fun l' hl' => Finset.disjoint_right.1 d hl'.1) (hf l hl)
  · exact coordSpan_mono (fun l' hl' => (hkt l' hl'.1).trans (hl'.2.trans (hks l hl).symm)) (hf l hl)

theorem map_off (h : X.IsFineForWeight w B) {s t : Finset ℕ} (hs : B ≤ onS p m s) (d : Disjoint s t)
    (hf : ∀ l ∈ s, f (eA l) ∈ onS p m (t ∩ {l' | w' l' = w l})) : X.IsFineForWeight w' (B.map f) := by
  have h₁ : X.IsFineForWeight (fun l => if l ∈ s then w l else w' l) B :=
    h.congr (hs.trans (coordSpan_mono fun l (hl : l ∈ s) => (ite_eq_left hl).symm))
  have off : ∀ l ∈ t, (if l ∈ s then w l else w' l) = w' l := fun l hl => ite_eq_right (Finset.disjoint_right.1 d hl)
  refine (h₁.map_fresh hs d fun l hl => coordSpan_mono ?_ (hf l hl)).congr ?_
  · exact fun l' hl' => ⟨hl'.1, (off l' hl'.1).trans (hl'.2.trans (ite_eq_left hl).symm)⟩
  · exact (Submodule.map_mono hs).trans (map_coordSpan_le fun l hl => coordSpan_mono (fun l' hl' => off l' hl'.1) (hf l hl))

theorem map (h : X.IsFineForWeight w B) (hf : Grd f w w') : X.IsFineForWeight w' (B.map f) := by
  obtain ⟨s, hs⟩ := exists_le_coordSpan_of_fg h.1
  set t := s.biUnion fun l => (f (eA l)).support
  set N := (s ∪ t).sup id + 1
  have lt : ∀ l ∈ s ∪ t, l < N := fun l hl => Nat.lt_succ_of_le (Finset.le_sup (f := id) hl)
  have d : ∀ u ⊆ s ∪ t, Disjoint u (s.image (· + N)) := fun u hu => Finset.disjoint_left.2 fun l hl hl' => by
    obtain ⟨l', -, rfl⟩ := Finset.mem_image.1 hl'
    exact absurd (lt _ (hu hl)) (by omega)
  have h₁ : X.IsFineForWeight (fun l => w (l - N)) (B.map (renameBasis p m (· + N))) :=
    h.map_off hs (d s Finset.subset_union_left) fun l hl => rename_eA (p := p) (m := m) (· + N) l ▸
      eA_mem_onS_of_mem ⟨Finset.mem_image_of_mem _ hl, by simp⟩
  have h₂ : X.IsFineForWeight w' ((B.map (renameBasis p m (· + N))).map (f ∘ₗ renameBasis p m (· - N))) := by
    refine h₁.map_off (s := s.image (· + N)) (map_rename_le_coordSpan hs fun l hl => Finset.mem_image_of_mem (· + N) hl)
      (d t Finset.subset_union_right).symm fun l hl => ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hl
    rw [LinearMap.comp_apply, rename_eA, Nat.add_sub_cancel]
    exact mem_coordSpan_inter.2 ⟨(Finsupp.mem_supported _ _).2
      (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem (fun l => (f (eA l)).support) ha)), hf a⟩
  rwa [← Submodule.map_comp, LinearMap.comp_assoc, rename_comp_rename_eq_id (fun l => Nat.add_sub_cancel l N),
    LinearMap.comp_id] at h₂

theorem sup_disjoint (h : X.IsFineForWeight w B) (h' : X.IsFineForWeight w B') (d : Disjoint B B') : X.IsFineForWeight w (B ⊔ B') :=
  ⟨h.1.sup h'.1, fun k e => ModuleWeightFixedProperty.sup (.inl h.1) (.inl h'.1) d (h.2 k (le_sup_left.trans e))
    (h'.2 k (le_sup_right.trans e))⟩

theorem sup (h : X.IsFineForWeight w B) (h' : X.IsFineForWeight w B') : X.IsFineForWeight w (B ⊔ B') := by
  have e₀ : ∀ l, 2 * l / 2 = l := fun l => by omega
  have e₁ : ∀ l, (2 * l + 1) / 2 = l := fun l => by omega
  have h₀ : X.IsFineForWeight (fun l => w (l / 2)) (B.map (renameBasis p m (2 * ·))) := h.map (graded_rename fun l => by rw [e₀])
  have h₁ : X.IsFineForWeight (fun l => w (l / 2)) (B'.map (renameBasis p m (2 * · + 1))) := h'.map (graded_rename fun l => by rw [e₁])
  have d : Disjoint (B.map (renameBasis p m (2 * ·))) (B'.map (renameBasis p m (2 * · + 1))) :=
    (Finsupp.disjoint_supported_supported (s := {l | l % 2 = 0}) (t := {l | l % 2 = 1})
      (Set.disjoint_left.2 fun l (a : l % 2 = 0) (b : l % 2 = 1) => by omega)).mono
      (map_rename_le_coordSpan (le_coordSpan_univ B) fun l _ => show 2 * l % 2 = 0 by omega)
      (map_rename_le_coordSpan (le_coordSpan_univ B') fun l _ => show (2 * l + 1) % 2 = 1 by omega)
  have key := (h₀.sup_disjoint h₁ d).map (w' := w) (graded_rename (r := (· / 2)) fun _ => rfl)
  rwa [Submodule.map_sup, ← Submodule.map_comp, ← Submodule.map_comp, rename_comp_rename_eq_id e₀, rename_comp_rename_eq_id e₁,
    Submodule.map_id, Submodule.map_id] at key

theorem isFineForWeight_coordSpan_finset (s : Finset ℕ) : X.IsFineForWeight w (onS p m s) := by
  induction s using Finset.induction_on with
  | empty => simpa [onS] using bot
  | insert a s _ ih =>
    have e : onS p m (insert a s : Finset ℕ) = sp (eA a) ⊔ onS p m s := by
      rw [onS, onS, Finset.coe_insert, Finsupp.supported_eq_span_single, Finsupp.supported_eq_span_single,
        Set.image_insert_eq, Submodule.span_insert]
    rw [e]
    exact (homog (Submodule.fg_span_singleton _) (c := w a)
      ((Submodule.span_singleton_le_iff_mem _ _).2 (eA_mem_onS_of_mem rfl))).sup ih
end IsFineForWeight
end ExactModuleSystem
end AbcFoundations.WittJets
