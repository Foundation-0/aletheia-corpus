/- Reading edition
Builds the product of quotient modules along an antitone sequence, maps coordinatewise
towers into it, characterizes membership and inclusion modulo base powers, and recovers
normalized towers from the resulting submodule system.
-/

module
public import P.Auxiliary.M.MeasuredSystemRelationCompletion
public import P.Auxiliary.P.PowersOfSubspacesRelativeDimension

@[expose] public section

open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory.SubmoduleTheory
open SubmoduleModel SubmoduleModel.Sub
universe u
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} (P : ℕ → M.Sub Unit) {ι κ : Type}

def levelSubmodule (q : ℕ) : Submodule R M.W := (P q).1.comap (LinearMap.pi fun _ => LinearMap.id)

abbrev QuotientFamily : Type u := ∀ q, M.W ⧸ levelSubmodule P q

def dropUnit (ι : Type) : (ℕ → ι → M.W) →ₗ[R] ι → QuotientFamily P where
  toFun y k q := Submodule.Quotient.mk (y q k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem quotientProjection_surjective : Function.Surjective (dropUnit P ι) := fun x => by
  choose y hy using fun k q => Submodule.Quotient.mk_surjective (levelSubmodule P q) (x k q)
  exact ⟨fun q k => y k q, funext₂ hy⟩

def towerImage (A : ℕ → M.Sub ι) : Submodule R (ι → QuotientFamily P) :=
  (Submodule.pi Set.univ fun q => (A q).1).map (dropUnit P ι)

theorem quotientProjection_mem_towerImage {A : ℕ → M.Sub ι} {y : ℕ → ι → M.W} (h : ∀ q, y q ∈ (A q).1) : dropUnit P ι y ∈ towerImage P A :=
  Submodule.mem_map_of_mem (Submodule.mem_pi.2 fun q _ => h q)

variable [Fintype ι] [Fintype κ]

omit [Fintype κ] in
theorem action_quotientProjection (t : Matrix κ ι R) (y : ℕ → ι → M.W) :
    act2 (QuotientFamily P) t (dropUnit P ι y) = dropUnit P κ fun q => act2 M.W t (y q) := by
  funext k q
  simp [dropUnit, arithmeticAction_apply, ← Submodule.mkQ_apply, map_sum]

theorem quotientProjection_eq_iff {y z : ℕ → ι → M.W} : dropUnit P ι y = dropUnit P ι z ↔ ∀ q, y q - z q ∈ ((P q).pow ι).1 := by
  refine ⟨fun h q => mem_step_iff_fixed.2 fun k => (Submodule.Quotient.eq (levelSubmodule P q)).1 (congrFun (congrFun h k) q),
    fun h => funext₂ fun k q => (Submodule.Quotient.eq (levelSubmodule P q)).2 (mem_step_iff_fixed.1 (h q) k)⟩

theorem quotientProjection_mem_towerImage_iff {A : ℕ → M.Sub ι} {y : ℕ → ι → M.W} :
    dropUnit P ι y ∈ towerImage P A ↔ ∀ q, y q ∈ (A q ⊔ (P q).pow ι).1 := by
  refine ⟨fun ⟨x, hx, e⟩ q => ?_, fun h => ?_⟩
  · exact Submodule.mem_sup.2 ⟨x q, Submodule.mem_pi.1 hx q trivial, y q - x q,
       (quotientProjection_eq_iff P).1 e.symm q, add_sub_cancel _ _⟩
  · choose a ha b hb e using fun q => Submodule.mem_sup.1 (h q)
    refine ⟨a, Submodule.mem_pi.2 fun q _ => ha q, ((quotientProjection_eq_iff P).2 fun q => ?_).symm⟩
    simpa only [← e q, add_sub_cancel_left] using hb q

theorem towerImage_le_iff {A B : ℕ → M.Sub ι} : towerImage P A ≤ towerImage P B ↔ ∀ q, A q ≤ B q ⊔ (P q).pow ι := by
  constructor
  · intro h q a ha
    simpa using (quotientProjection_mem_towerImage_iff P).1 (h (quotientProjection_mem_towerImage P (y := Pi.single q a) fun q' => by
      by_cases e : q' = q <;> simp [e, ha])) q
  · rintro h _ ⟨y, hy, rfl⟩
    exact (quotientProjection_mem_towerImage_iff P).2 fun q => h q (Submodule.mem_pi.1 hy q trivial)

theorem towerImage_sup_pow (A : ℕ → M.Sub ι) : towerImage P (fun q => A q ⊔ (P q).pow ι) = towerImage P A :=
  le_antisymm ((towerImage_le_iff P).2 fun _ => le_rfl) ((towerImage_le_iff P).2 fun _ => le_sup_left.trans le_sup_left)

theorem towerImage_bot : towerImage P (fun _ => (⊥ : M.Sub ι)) = ⊥ := by simp [towerImage]

theorem towerImage_sup (A B : ℕ → M.Sub ι) : towerImage P (fun q => A q ⊔ B q) = towerImage P A ⊔ towerImage P B := by
  refine le_antisymm ?_ (sup_le ((towerImage_le_iff P).2 fun _ => le_sup_left.trans le_sup_left)
    ((towerImage_le_iff P).2 fun _ => le_sup_right.trans le_sup_left))
  rintro _ ⟨y, hy, rfl⟩
  choose a ha b hb e using fun q => Submodule.mem_sup.1 (Submodule.mem_pi.1 hy q trivial)
  obtain rfl : a + b = y := funext e
  rw [map_add]
  exact Submodule.add_mem_sup (quotientProjection_mem_towerImage P ha) (quotientProjection_mem_towerImage P hb)

theorem towerImage_map (t : Matrix κ ι R) (A : ℕ → M.Sub ι) :
    towerImage P (fun q => (A q).map t) = (towerImage P A).map (act2 (QuotientFamily P) t) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    choose x hx e using fun q => Sub.mem_map2.1 (Submodule.mem_pi.1 hy q trivial)
    rw [← funext e, ← action_quotientProjection]
    exact Submodule.mem_map_of_mem (quotientProjection_mem_towerImage P hx)
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [action_quotientProjection]
    exact quotientProjection_mem_towerImage P fun q => Sub.mem_map2.2 ⟨x q, Submodule.mem_pi.1 hx q trivial, rfl⟩

structure IsTower (A : ℕ → M.Sub ι) : Prop where
  anti : Antitone A
  ge : ∀ q, (P q).pow ι ≤ A q

variable {P} {A B : ℕ → M.Sub ι} {C : ℕ → M.Sub κ}

theorem IsTower.sup_pow_eq_self (hA : IsTower P A) (q : ℕ) : A q ⊔ (P q).pow ι = A q := sup_eq_left.2 (hA.ge q)
theorem IsTower.inf2 (hA : IsTower P A) (hB : IsTower P B) : IsTower P fun q => A q ⊓ B q :=
  ⟨fun _ _ h => inf_le_inf (hA.anti h) (hB.anti h), fun q => le_inf (hA.ge q) (hB.ge q)⟩
theorem IsTower.comap2 (t : Matrix κ ι R) (hC : IsTower P C) : IsTower P fun q => (C q).comap2 t :=
  ⟨fun _ _ h => Sub.comap_mono2 t (hC.anti h), fun q => map_le_iff_le_comap2.1 ((map_pow_le t _).trans (hC.ge q))⟩
theorem isTower_sup_pow (hP : Antitone P) (hA : Antitone A) : IsTower P fun q => A q ⊔ (P q).pow ι :=
  ⟨fun _ _ h => sup_le_sup (hA h) (Sub.pow_mono (hP h)), fun _ => le_sup_right⟩

private theorem towerImage_le_iff_of_isTower (hB : IsTower P B) : towerImage P A ≤ towerImage P B ↔ ∀ q, A q ≤ B q := by
  simp only [towerImage_le_iff, hB.sup_pow_eq_self]

private theorem mem_towerImage_iff_of_isTower (hA : IsTower P A) {y : ℕ → ι → M.W} : dropUnit P ι y ∈ towerImage P A ↔ ∀ q, y q ∈ (A q).1 := by
  simp only [quotientProjection_mem_towerImage_iff, hA.sup_pow_eq_self]

theorem towerImage_inf (hA : IsTower P A) (hB : IsTower P B) :
    towerImage P (fun q => A q ⊓ B q) = towerImage P A ⊓ towerImage P B := by
  refine le_antisymm (le_inf ((towerImage_le_iff_of_isTower hA).2 fun _ => inf_le_left)
    ((towerImage_le_iff_of_isTower hB).2 fun _ => inf_le_right)) ?_
  rintro x ⟨h₁, h₂⟩
  obtain ⟨y, rfl⟩ := quotientProjection_surjective P x
  exact quotientProjection_mem_towerImage P fun q => Submodule.mem_inf.2 ⟨(mem_towerImage_iff_of_isTower hA).1 h₁ q, (mem_towerImage_iff_of_isTower hB).1 h₂ q⟩

theorem towerImage_comap (t : Matrix κ ι R) (hC : IsTower P C) :
    towerImage P (fun q => (C q).comap2 t) = (towerImage P C).comap (act2 (QuotientFamily P) t) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    rw [Submodule.mem_comap, action_quotientProjection]
    exact quotientProjection_mem_towerImage P fun q => Submodule.mem_pi.1 hy q trivial
  · intro x hx
    obtain ⟨y, rfl⟩ := quotientProjection_surjective P x
    rw [Submodule.mem_comap, action_quotientProjection, mem_towerImage_iff_of_isTower hC] at hx
    exact quotientProjection_mem_towerImage P hx

variable (P) in
def towerSubmodules (ι : Type) : Set (Submodule R (ι → QuotientFamily P)) :=
  {S | ∃ A : ℕ → M.Sub ι, (Antitone fun q => (A q).1) ∧ towerImage P A = S}

theorem exists_tower_of_mem (hP : Antitone P) {S : Submodule R (ι → QuotientFamily P)} (h : S ∈ towerSubmodules P ι) :
    ∃ A, IsTower P A ∧ towerImage P A = S := by
  obtain ⟨A, hA, rfl⟩ := h
  exact ⟨_, isTower_sup_pow hP fun _ _ h => hA h, towerImage_sup_pow P A⟩

theorem isSubmoduleSystem (hP : Antitone P) : IsSubmoduleSystem R (QuotientFamily P) (towerSubmodules P) where
  bot_mem ι _ := ⟨fun _ => ⊥, antitone_const, towerImage_bot P⟩
  inf_mem hS hT := by
    obtain ⟨A, hA, rfl⟩ := exists_tower_of_mem hP hS
    obtain ⟨B, hB, rfl⟩ := exists_tower_of_mem hP hT
    exact ⟨_, fun _ _ h => (hA.inf2 hB).anti h, towerImage_inf hA hB⟩
  sup_mem := by
    rintro ι _ _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨_, fun _ _ h => sup_le_sup (hA h) (hB h), towerImage_sup P A B⟩
  map_mem := by
    rintro ι κ _ _ t _ ⟨A, hA, rfl⟩
    exact ⟨_, fun _ _ h => Sub.map_mono2 t (hA h), towerImage_map P t A⟩
  closedUnderReindexing t _ hS := by
    obtain ⟨C, hC, rfl⟩ := exists_tower_of_mem hP hS
    exact ⟨_, fun _ _ h => (hC.comap2 t).anti h, towerImage_comap t hC⟩

abbrev rankStructure (hP : Antitone P) : SubmoduleModel.{u} R := SubmoduleModel.of_dist_le2 (QuotientFamily P) (towerSubmodules P) (isSubmoduleSystem hP)

variable (hP : Antitone P)

def mk (A : ℕ → M.Sub ι) (hA : Antitone A) : (rankStructure hP).Sub ι := ⟨towerImage P A, A, hA, rfl⟩

def tow (S : (rankStructure hP).Sub ι) : ℕ → M.Sub ι := (exists_tower_of_mem hP S.2).choose

theorem tow_isTower (S : (rankStructure hP).Sub ι) : IsTower P (tow hP S) := (exists_tower_of_mem hP S.2).choose_spec.1
theorem towerImage_tow (S : (rankStructure hP).Sub ι) : towerImage P (tow hP S) = S.1 := (exists_tower_of_mem hP S.2).choose_spec.2
theorem tow_eq_sup_pow {S : (rankStructure hP).Sub ι} (h : towerImage P A = S.1) (q : ℕ) : tow hP S q = A q ⊔ (P q).pow ι := by
  have hT := tow_isTower hP S
  exact le_antisymm ((towerImage_le_iff P).1 ((towerImage_tow hP S).trans h.symm).le q)
    (sup_le ((towerImage_le_iff_of_isTower hT).1 (h.trans (towerImage_tow hP S).symm).le q) (hT.ge q))
theorem tow_mono {S T : (rankStructure hP).Sub ι} (h : S ≤ T) (q : ℕ) : tow hP S q ≤ tow hP T q := by
  exact (towerImage_le_iff_of_isTower (tow_isTower hP T)).1 (by rwa [towerImage_tow, towerImage_tow]) q
private theorem tow_eq_of_isTower (hA : IsTower P A) {S : (rankStructure hP).Sub ι} (h : towerImage P A = S.1) (q : ℕ) : tow hP S q = A q :=
  (tow_eq_sup_pow hP h q).trans (hA.sup_pow_eq_self q)
theorem tow_inf (S T : (rankStructure hP).Sub ι) (q : ℕ) : tow hP (S ⊓ T) q = tow hP S q ⊓ tow hP T q :=
  tow_eq_of_isTower hP ((tow_isTower hP S).inf2 (tow_isTower hP T))
    (by rw [towerImage_inf (tow_isTower hP S) (tow_isTower hP T), towerImage_tow, towerImage_tow]; rfl) q
theorem tow_comap (t : Matrix κ ι R) (T : (rankStructure hP).Sub κ) (q : ℕ) :
    tow hP (T.comap2 t) q = (tow hP T q).comap2 t :=
  tow_eq_of_isTower hP ((tow_isTower hP T).comap2 t) (by rw [towerImage_comap t (tow_isTower hP T), towerImage_tow]; rfl) q
theorem tow_map_sup (t : Matrix κ ι R) (S : (rankStructure hP).Sub ι) (T : (rankStructure hP).Sub κ) (q : ℕ) :
    tow hP (S.map t ⊔ T) q = (tow hP S q).map t ⊔ tow hP T q := by
  rw [tow_eq_sup_pow hP (A := fun q => (tow hP S q).map t ⊔ tow hP T q)
    (by rw [towerImage_sup, towerImage_map, towerImage_tow, towerImage_tow]; rfl) q,
    sup_assoc, (tow_isTower hP T).sup_pow_eq_self]

end AuxiliaryTheory.SubmoduleTheory
