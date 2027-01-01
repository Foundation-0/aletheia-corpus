import Continuum.FirstClub
namespace CanonicalContinuum.Seeds
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration
open UniversalDet.Search.Code UniversalDet.Search.Code.Small UniversalDet.Successor
variable {M D V W B F T U P R Q A C I S X Y x f g h i j t : Z}
variable {η α β δ ρ : UniversalDet.Ord}
variable {ι : Type} {κ : Type*}
local notation "E" => η.toZFSet
open CanonicalContinuum.Algebras CanonicalContinuum.Referee
open UniversalDet.Limit.Packing UniversalDet.Foundations
variable {d : Bool} {K y L : Z}
local notation "Λ" => α.toZFSet
open CanonicalContinuum.Positions
open UniversalDet.Foundations.Tower
variable {s : OrdinaryTower M δ}
local notation "F₀" => Long.lists M Λ E
local notation "C₀" => trace M Λ
variable {n : ℕ} {H : (Fin n → Z) → Z → Prop} {v : Fin n → Z}

def LocalCode (H : (Fin n → Z) → Z → Prop) :=
  ∀ {ι : Type} (u : Fin n → ι) (a : ι), Expressible (fun _ w => H (w ∘ u) (w a))

theorem coded_region (m : ModelsZF M) (e : LocalCode H) (hv : InModel M v)
    (x : X ∈ M) :
    ∃ A ∈ M, A ⊆ X ∧ (∀ i ∈ X, i ∈ A ↔ H v i) ∧ ∀ j : Image M, ∀ i ∈ j.map X, i ∈ j.map A ↔ H (j.map ∘ v) i := by
  let A := X.sep (H v)
  have a : A ∈ M := (e some none).sep m x v hv
  refine ⟨_,a,sep_subset,fun _ i => mem_sep.trans (and_iff_right i),fun j => ?_⟩
  have c : Expressible (fun _ (w : Fin (n+2) → Z) =>
      ∀ i ∈ w 0, i ∈ w 1 ↔ H (fun l : Fin n => w l.succ.succ) i) := by
    apply Expressible.boundedAll
    apply Expressible.iff
    · firstOrder
    exact e (fun i => some i.succ.succ) none
  have k : InModel M (Fin.cons X (Fin.cons A v) : Fin (n+2) → Z) := by
    intro i
    refine Fin.cases ?_ (fun l => ?_) i
    · exact x
    refine Fin.cases ?_ (fun t => ?_) l
    · exact a
    simpa using hv t
  have b : ∀ i ∈ X, i ∈ A ↔ H v i := fun i hi => mem_sep.trans (and_iff_right hi)
  simpa [Function.comp_def] using (c.transfer j.elem m.trans j.trans _ k).mp
    (by simpa using b)

structure Point (M : Z) (α δ : UniversalDet.Ord) (s : OrdinaryTower M δ) : Prop where
  model : ModelsZFC M
  first : Next M Ordinal.omega0 α
  limit : Order.IsSuccLimit δ
  below : α < δ

namespace Point
variable (p : Point M α δ s)
include p

theorem height : (Λ : Z).rank < δ := by rw [Ordinal.rank_toZFSet]; exact p.below

theorem seed (k : s.Index) : imageSupport (s.images k).map Λ ∈ (s.images k).map Λ :=
  seed_club p.model p.first.mem p.limit p.height s k (first_club p.model p.first)

theorem club_test (e : LocalCode H) (hv : InModel M v) :
    (∃ T ∈ C₀, ∀ i ∈ T, H v i) ↔
    ∀ k, H ((s.images k).map ∘ v) (imageSupport (s.images k).map Λ) := by
  have c := first_club p.model p.first
  obtain ⟨A,a,sub,g,r⟩ := coded_region p.model.1 e hv p.first.mem
  have q : A ⊆ CountableIn M Λ := fun _ l => c.domain (sub l)
  constructor
  · rintro ⟨T,t,h⟩ k
    let j := s.images k
    have b := Algebras.club_iff.mp (trace_iff.mp t).1
    have l : imageSupport j.map Λ ∈ j.map T :=
      (seed_iff p.model p.first.mem p.limit p.height s b.1.2 b.1.1).mp b.2 k
    have d : Expressible (fun _ (w : Fin 2 → Z) => ∀ i ∈ w 0, i ∈ w 1) := by firstOrder
    have w : InModel M ![T,A] := by intro i; fin_cases i; exact b.1.2; exact a
    apply (r _ _ (p.seed k)).mp
    exact (d.transfer j.elem p.model.1.trans j.trans _ w).mp (fun i hi =>
      (g _ ((trace_iff.mp t).2 hi)).mpr (h i hi)) _ l
  intro k
  have b := (seed_iff p.model p.first.mem p.limit p.height s a q).mpr fun i =>
    (r _ _ (p.seed i)).mpr (k i)
  refine ⟨A,trace_iff.mpr ⟨Algebras.club_iff.mpr ⟨⟨q,a⟩,b⟩,sub⟩,?_⟩
  exact fun i hi => (g _ (sub hi)).mp hi

end Point
end
end CanonicalContinuum.Seeds
