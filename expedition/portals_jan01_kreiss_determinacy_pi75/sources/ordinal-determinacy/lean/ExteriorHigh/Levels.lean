import ExteriorHigh.TableCode
namespace UniversalDet.ExteriorHigh
noncomputable section
open ZFSet Search.Code Search.Code.Small Foundations Limit
variable {M W X A Y U V T H P R g : Z} {π : Z → Z}

open Descriptive Foundations.Tower Companion
variable {K L B I C F D O Q S Z' a b p q r i j k n o y z f x : Z} {χ μ : Ord} {ι : Type}

def Degree (M a U : Z) :=
  ∀ i ∈ a, ∀ F ∈ M, IsFunc i U F → ∃ S ∈ U,
    ∀ j ∈ i, ∀ B ∈ U, pair j B ∈ F → ∀ z ∈ S, z ∈ B

theorem degree_iff : Degree M a U ↔ TA.CompleteBelow M a U := by
  constructor
  · intro h i hi f hf g
    obtain ⟨b,k,e⟩ := h _ hi _ hf g
    exact ⟨_,k,fun j l u t _ v => e _ l _ (pair_mem_prod.mp (g.1 t)).2 t _ v⟩
  intro h i hi f hf g
  obtain ⟨b,k,e⟩ := h _ hi _ hf g
  exact ⟨_,k,fun j l u _ t _ v => e j l u t v⟩

def Level (M O K a i U : Z) :=
  ∃ I ∈ M, ∃ C ∈ M, (∀ p ∈ M, p ∈ I ↔ IsFunc i K p) ∧
    (∀ b ∈ M, b ∈ C ↔ ∀ z ∈ b, z ∈ I) ∧ Point.TestUltra M O I C U ∧ Degree M a U

def Levels (M O K a X L : Z) :=
  ∀ i ∈ O, ∀ p ∈ M, IsFunc i X p → ∀ u ∈ M, pair p u ∈ L → Level M O K a i u

theorem levels_code : Expressible (fun M (v : Fin 5 → Z) =>
    Levels M (v 0) (v 1) (v 2) (v 3) (v 4)) := by
  unfold Levels Level
  apply Expressible.boundedAll
  apply Expressible.univ
  apply Expressible.impl (by firstOrder)
  apply Expressible.univ
  apply Expressible.impl (by firstOrder)
  iterate 2 apply Expressible.bound
  iterate 2 apply Expressible.conj (by firstOrder)
  apply Expressible.conj (Point.ultra_code _ _ _ _)
  unfold Degree
  firstOrder

theorem level_iff (m : ModelsZF M) (hk : K ∈ M) (hu : U ∈ M) (i : ℕ) :
    Level M omegaZ K a (natZ i) U ↔
    TA.IsMeasure M (tuples M K i) U ∧ TA.CompleteBelow M a U := by
  have h := tuples_mem m hk i
  have c : TA.powers M (tuples M K i) ∈ M := m.power _ h
  have s : ∀ b ∈ M, b ∈ TA.powers M (tuples M K i) ↔ ∀ z ∈ b, z ∈ tuples M K i :=
    fun _ i => ⟨fun j _ z => (TA.mem_powers.mp j).2 z,
      fun j => TA.mem_powers.mpr ⟨i,fun _ z => j _ z⟩⟩
  constructor
  · rintro ⟨I,r,C,u,f,g,t,v⟩
    obtain rfl := Names.determine m h r (fun _ _ => tuple_iff m hk) f
    obtain rfl := Names.determine m c u s g
    exact ⟨⟨(Point.ultra_iff m h c hu).mp t,hu⟩,degree_iff.mp v⟩
  rintro ⟨t,v⟩
  exact ⟨_,h,_,c,fun _ _ => tuple_iff m hk,s,
    (Point.ultra_iff m h c hu).mpr t.toUltra,degree_iff.mpr v⟩

theorem levels_iff {μ : List (Letter X) → Z} (m : ModelsZF M)
    (hx : X ∈ M) (hk : K ∈ M) (hl : labels μ ∈ M) :
    Levels M omegaZ K a X (labels μ) ↔
      ∀ l, TA.IsMeasure M (tuples M K l.length) (μ l) ∧ TA.CompleteBelow M a (μ l) := by
  constructor
  · intro h l
    exact (level_iff m hk (label_mem m hl l) _).mp
      (h _ (natZ_in_omega _) _ (posZ_internal m hx l) (posZ_isFunc l) _
        (label_mem m hl l) ((label_at _).mpr rfl))
  intro h i hi p _ f u j e
  obtain ⟨i,rfl⟩ := omegaZ_cases hi
  obtain ⟨l,rfl,rfl⟩ := posZ_onto f
  obtain rfl := (label_at _).mp e
  exact (level_iff m hk j _).mpr (h l)

end
end UniversalDet.ExteriorHigh
