import ExteriorHigh.Exterior

/-! The support of the measure at s is the set of all K-tuples of length |s|.
The assignment and the sequence of tests in the definition of well-foundedness
are required to belong to the given model. -/
namespace UniversalDet.ExteriorHigh
noncomputable section
open ZFSet Search.Code Search.Code.Small Foundations Limit
variable {M W X A Y U V T H P R g : Z} {π : Z → Z}

open Foundations.Tower Descriptive

def tuples (M K : Z) (n : ℕ) := book M (natZ n) K

def labels (μ : List (Letter X) → Z) :=
  ZFSet.range fun l => pair (posZ l) (μ l)

def restrictPre (M K : Z) (n : ℕ) (B : Z) :=
  (tuples M K n).sep fun t => ∃ p ∈ B, ∀ z ∈ p, z ∈ t

def WellFoundedTower (M K : Z) (u : ℕ → Z) :=
  ∀ g : ℕ → Z, seqZ g ∈ M → (∀ n, g n ∈ u n) →
    ∃ v : Play (Letter K), playZ v ∈ M ∧ ∀ n, posZ (prefixAt v n) ∈ g n

structure System (M X K : Z) (χ : Ord) (μ : List (Letter X) → Z) : Prop where
  support : K ∈ M
  internal : labels μ ∈ M
  measure : ∀ l, TA.IsMeasure M (tuples M K l.length) (μ l)
  complete : ∀ l, TA.CompleteBelow M χ.toZFSet (μ l)
  projects : ∀ l : List (Letter X), ∀ k ≤ l.length, ∀ B ∈ M, B ⊆ tuples M K k →
    (B ∈ μ (l.take k) ↔ restrictPre M K l.length B ∈ μ l)

def Homogeneous (M X A : Z) (χ : Ord) :=
  ∃ K : Z, ∃ μ : List (Letter X) → Z, System M X K χ μ ∧
    (∀ x : Play (Letter X), playZ x ∈ M →
      (WellFoundedTower M K (fun i => μ (prefixAt x i)) ↔ playZ x ∈ A)) ∧
    ∃ t : tree (Letter X × Letter K), treeZ t ∈ M ∧
      (∀ l : List (Letter X), ∃ B ∈ μ l, ∀ p ∈ B, pair (posZ l) p ∈ treeZ t) ∧
      ∀ x : Play (Letter X), playZ x ∈ M →
        (Projects t (Tracks M K) x ↔ playZ x ∈ A)

def ArbitrarilyHigh (M X A : Z) :=
  ∀ χ : Ord, CardinalIn M χ → Ordinal.omega0 ≤ χ → Homogeneous M X A χ

theorem tuple_iff {K p : Z} {n : ℕ} (m : ModelsZF M) (hk : K ∈ M) :
    p ∈ tuples M K n ↔ IsFunc (natZ n) K p := by
  refine ⟨fun h => (book_iff.mp h).2,fun h => book_iff.mpr ⟨?_,h⟩⟩
  obtain ⟨l,_,rfl⟩ := posZ_onto h
  exact posZ_internal m hk l

theorem tuples_mem {K : Z} (m : ModelsZF M) (hk : K ∈ M) (n : ℕ) :
    tuples M K n ∈ M := book_mem m (natZ_mem m n) hk

theorem pre_mem {K B : Z} (m : ModelsZF M) (hk : K ∈ M) (hb : B ∈ M) (n : ℕ) :
    restrictPre M K n B ∈ M := by
  have e : Expressible (fun _ (v : Option (Fin 1) → Z) =>
      ∃ p ∈ v (some 0), ∀ z ∈ p, z ∈ v none) := by firstOrder
  exact e.sep m (tuples_mem m hk n) (fun _ => B) (fun _ => hb)

theorem restriction {K B : Z} (m : ModelsZF M) (hk : K ∈ M) (l : List (Letter K))
    {k : ℕ} (h : k ≤ l.length) (b : B ⊆ tuples M K k) :
    posZ l ∈ restrictPre M K l.length B ↔ posZ (l.take k) ∈ B := by
  have sub : posZ (l.take k) ⊆ posZ l := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := (posZ_mem_iff _ _).mp hz
    exact (posZ_iff _ _ _).mpr ⟨by simp at hi;omega,by rw [List.getElem_take]⟩
  rw [restrictPre,mem_sep]
  constructor
  · rintro ⟨_,p,hp,s⟩
    have a : IsFunc (natZ k) K (posZ (l.take k)) := by
      simpa only [List.length_take,min_eq_left h] using posZ_isFunc (l.take k)
    rw [Match.agree a ((tuple_iff m hk).mp (b hp)) (isFunc_iff.mp (posZ_isFunc l)).2.1
      sub (fun _ i => s _ i)]
    exact hp
  exact fun e => ⟨(tuple_iff m hk).mpr (posZ_isFunc l),_,e,fun _ i => sub i⟩

end
end UniversalDet.ExteriorHigh
