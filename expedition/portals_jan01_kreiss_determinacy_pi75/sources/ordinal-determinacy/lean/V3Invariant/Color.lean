import V3Invariant.Ramsey
namespace V3Invariant
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Search.Code.Small UniversalDet.Foundations
open UniversalDet.Foundations.Berkeley UniversalDet.Successor UniversalDet.Search.Code.Collapse
open CanonicalContinuum
noncomputable section
variable {M V X Y D A P R G H K W B C t p a x : Z} {κ δ η α β : UniversalDet.Ord}

open Foundation Descriptive
variable {T U Ω Θ α₀ : Z}

open CanonicalContinuum.Labels CanonicalContinuum.Definition
variable {ι τ : Type} {L S F Z₀ : Z} {φ : Form ι} {n : ℕ} {j : Z → Z}
open Boundary
variable {γ : UniversalDet.Ord} {Y₀ : Z}
variable {q u y z b i l : Z}

open Measure
variable {E R₀ F₀ : Z}
local notation "Λ" => κ.toZFSet
open TA
open CanonicalContinuum.Coding
variable {Z' : Z}
local notation "Δ" => δ.toZFSet

open Limit.Packing
namespace Ramsey
variable {r g Q E₀ : Z}
local notation "Ω₀" => Ordinal.omega0

/-- All genuinely finite subsets, including the empty set. -/
def finiteSubsets (K : Z) := K.powerset.sep UniversalDet.Search.Code.Collapse.finite

theorem member : X ∈ finiteSubsets K ↔ X ⊆ K ∧ ∃ n, Arity n X := by
  rw [finiteSubsets,mem_sep,mem_powerset,arity_iff]

theorem internal (m : ModelsZF M) (k : K ∈ M) :
    finiteSubsets K = (TA.powers M K).sep (FiniteIn M omegaZ) := by
  ext x
  rw [finiteSubsets,mem_sep,mem_sep,mem_powerset,TA.mem_powers]
  constructor
  · rintro ⟨s,u⟩
    have h := Forcing.finite_mem m u (fun _ t=>m.trans _ k (s t))
    exact ⟨⟨h,s⟩,(UniversalDet.Search.Code.Collapse.finite_iff m h).mpr u⟩
  rintro ⟨⟨h,s⟩,u⟩
  exact ⟨s,(UniversalDet.Search.Code.Collapse.finite_iff m h).mp u⟩

theorem finite_mem (m : ModelsZF M) (k : K ∈ M) : finiteSubsets K ∈ M := by
  have e : Expressible (fun W (v : Option (Fin 1) → Z) =>
      FiniteIn W (v (some 0)) (v none)) := by unfold FiniteIn; firstOrder
  rw [internal m k]
  exact e.sep m (m.power _ k) (fun _=>omegaZ) (fun _=>m.omega_mem)

def ConstantPerArity (H F : Z) := ∀ n : ℕ, ∀ X Y : Z,
  X ⊆ H → Y ⊆ H → Arity n X → Arity n Y → ev F X = ev F Y

def Positive (K F : Z) := (finiteSubsets K).sep fun x=>pair x (natZ 0) ∈ F

theorem positive_mem (m : ModelsZF M) (k : K ∈ M) (f : F ∈ M) : Positive K F ∈ M := by
  have h := natZ_mem m 0
  exact Rel.sep m (finite_mem m k) (by model)

theorem positive_iff (g : IsFunc (finiteSubsets K) Two F) (h : X ∈ finiteSubsets K) :
    X ∈ Positive K F ↔ ev F X = natZ 0 := by
  rw [Positive,mem_sep,and_iff_right h]
  exact ⟨fun a=>ev_eq (isFunc_unique g) a,fun e=>e ▸ entry g h⟩

theorem color (g : IsFunc (finiteSubsets K) Two F) (s : H ⊆ K)
    (h : Homogeneous H (Positive K F)) : ConstantPerArity H F := by
  intro n X Y a b u v
  have x := member.mpr ⟨fun _ r=>s (a r),n,u⟩
  have y := member.mpr ⟨fun _ r=>s (b r),n,v⟩
  have e := h n _ _ a b u v
  rw [positive_iff g x,positive_iff g y] at e
  obtain ⟨i,l,r⟩ := natZ_cases (value g x)
  obtain ⟨j,k,q⟩ := natZ_cases (value g y)
  rw [← r,← q,natZ_inj,natZ_inj] at e
  rw [← r,← q,natZ_inj]
  omega

theorem small (m : ModelsZFC M) (p : Cutoffs.Measurable M κ)
    (x : X ∈ M) (s : X ⊆ rankIn M κ) : X ∈ Hered M Λ := by
  obtain ⟨F,f,r,t⟩ := lists_rank m p
  have b := m.1.rank_mem p.2.1.1
  have z := m.1.adjoin x b
  have c := Recovery.append_list m p.2.1.1 p.1.le z (mem_insert _ _) b
    (fun _ e=>mem_insert_of_mem _ e) ⟨F,f,isFunc_unique r,t⟩
  refine mem_sep.mpr ⟨x,_,z,?_,mem_insert _ _,c⟩
  intro y u w v
  apply mem_insert_of_mem
  rcases mem_insert_iff.mp u with rfl|h
  · exact s v
  exact rankIn_trans m.1.trans _ _ h v

theorem small_sub (m : ModelsZFC M) (p : Cutoffs.Measurable M κ)
    (x : X ∈ M) (s : X ⊆ Λ) : X ∈ Hered M Λ := by
  apply small m p x
  exact fun _ i=>rankIn_iff.mpr ⟨m.1.trans _ p.2.1.1 (s i),
    (rank_lt_of_mem (s i)).trans_eq (Ordinal.rank_toZFSet _)⟩

theorem small_graph (m : ModelsZFC M) (p : Cutoffs.Measurable M κ)
    (x : X ∈ M) (s : X ⊆ prod Λ Λ) : X ∈ Hered M Λ := by
  apply small m p x
  intro z i
  refine rankIn_iff.mpr ⟨m.1.trans _ x i,?_⟩
  obtain ⟨a,l,b,k,rfl⟩ := mem_prod.mp (s i)
  exact pair_below (p.2.1.limit m.1 p.1.le)
    ((rank_lt_of_mem l).trans_eq (Ordinal.rank_toZFSet _))
    ((rank_lt_of_mem k).trans_eq (Ordinal.rank_toZFSet _))

theorem small_coloring (m : ModelsZFC M) (p : Cutoffs.Measurable M κ)
    (x : F ∈ M) (g : IsFunc (finiteSubsets Λ) Two F) : F ∈ Hered M Λ := by
  apply small m p x
  intro z i
  refine rankIn_iff.mpr ⟨m.1.trans _ x i,?_⟩
  obtain ⟨a,l,b,k,rfl⟩ := mem_prod.mp (g.1 i)
  obtain ⟨s,_,a'⟩ := member.mp l
  have lim := p.2.1.limit m.1 p.1.le
  have h := (Ordinal.natCast_lt_omega0 2).trans p.1
  exact pair_below lim (finite_small lim a'.finite
    (fun _ t=>(rank_lt_of_mem (s t)).trans_eq (Ordinal.rank_toZFSet _)))
    ((rank_lt_of_mem k).trans ((Ordinal.rank_toZFSet _).trans_lt h))

end Ramsey
end
end V3Invariant
