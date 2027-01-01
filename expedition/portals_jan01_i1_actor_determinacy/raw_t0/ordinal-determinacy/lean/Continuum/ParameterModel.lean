import Continuum.ParameterRelation
namespace CanonicalContinuum.Parameters
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.OrdinalDefinition UniversalDet.Search.Code.Small
open CanonicalContinuum.Definition CanonicalContinuum.Matrix CanonicalContinuum.Long
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Ω₀" => Ordinal.omega0

def Inside (M T x : Z) :=
  ∃ B ∈ M, x ∈ B ∧ ∀ a ∈ B, (∀ z ∈ a, z ∈ B) ∧ Rep M T a

def hereditary (M T : Z) := M.sep (Inside M T)

theorem code (t x : ι) : Expressible (fun M v => Inside M (v t) (v x)) := by
  unfold Inside
  apply Expressible.bound
  apply Expressible.conj
  · firstOrder
  apply Expressible.boundedAll
  apply Expressible.conj
  · firstOrder
  apply rep_code

theorem sub : hereditary M T ⊆ M := sep_subset

theorem member (m : ModelsZF M) : x ∈ hereditary M T ↔ Inside M T x :=
  mem_sep.trans (and_iff_right_of_imp fun ⟨_,h,k,_⟩ => m.trans _ h k)

theorem trans (m : ModelsZF M) : (hereditary M T).IsTransitive := by
  intro a i x k
  obtain ⟨B,h,y,l⟩ := (member m).mp i
  exact (member m).mpr ⟨B,h,(l a y).1 _ k,l⟩

theorem represented (m : ModelsZF M) (h : x ∈ hereditary M T) : Rep M T x := by
  obtain ⟨_,_,y,l⟩ := (member m).mp h
  exact (l _ y).2

theorem definable (m : ModelsZF M) (h : x ∈ hereditary M T) : Def M (Params T) x :=
  sound m (sub h) (represented m h)

theorem description (m : ModelsZF M) (d : Def M π T) :
    Class M π (hereditary M T) := by
  apply ((Pred.of_code m (code (none : Option Unit) (some ()))).fix d).change
  exact fun _ _ => (member m).symm

theorem portion (m : ModelsZF M) (k : T ∈ M) (a : A ∈ M) :
    A ∩ hereditary M T ∈ M := by
  have e : A ∩ hereditary M T = A.sep (Inside M T) := by
    ext x
    rw [mem_inter,member m,mem_sep]
  rw [e]
  exact (code (some (0 : Fin 1)) none).sep m a ![T] (by intro i; fin_cases i; exact k)

theorem introduce (m : ModelsZF M) (k : T ∈ M) (a : Def M (Params T) x)
    (s : x ⊆ hereditary M T) : x ∈ hereditary M T := by
  let U := rankIn M x.rank ∩ hereditary M T
  have e : x ⊆ U := fun _ i => mem_inter.mpr
    ⟨rankIn_iff.mpr ⟨m.trans _ a.1 i,rank_lt_of_mem i⟩,s i⟩
  have b := portion m k (m.rank_mem (m.rankOrdinal a.1))
  refine (member m).mpr ⟨insert x U,m.adjoin a.1 b,mem_insert _ _,?_⟩
  intro y j
  rcases mem_insert_iff.mp j with rfl|i
  · exact ⟨fun _ u => mem_insert_of_mem _ (e u),complete m a⟩
  obtain ⟨l,h⟩ := mem_inter.mp i
  exact ⟨fun _ u => mem_insert_of_mem _ (mem_inter.mpr
    ⟨rankIn_trans m.trans _ _ l u,trans m _ h u⟩),represented m h⟩

theorem hod (m : ModelsZF M) : hereditary M ∅ = HOD M := by
  ext x
  rw [member m]
  change Inside M ∅ x ↔ x ∈ M.sep (fun z =>
    ∃ B ∈ M, z ∈ B ∧ B.IsTransitive ∧ ∀ y ∈ B, OD M y)
  rw [mem_sep]
  constructor
  · rintro ⟨B,b,u,p⟩
    refine ⟨m.trans _ b u,B,b,u,fun y h _ i => (p y h).1 _ i,?_⟩
    intro y h
    exact od_iff.mpr ((sound m (m.trans _ b h) (p y h).2).enlarge
      (fun _ j => j.elim id fun l => (notMem_empty _ l).elim))
  rintro ⟨_,B,b,u,p,t⟩
  exact ⟨_,b,u,fun y i => ⟨fun _ h => p _ i h,
    complete m ((od_iff.mp (t y i)).enlarge (fun _ j => .inl j))⟩⟩

end
end CanonicalContinuum.Parameters
