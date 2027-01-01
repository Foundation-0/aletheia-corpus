import Continuum.BinaryOutcome
import Continuum.OrdinalTags
namespace CanonicalContinuum.Flat
noncomputable section
open UniversalDet ZFSet UniversalDet.Iteration UniversalDet.Forcing
open UniversalDet.Search.Code UniversalDet.Search.Code.Collapse
open UniversalDet.Limit.Packing
local notation "Ord" => UniversalDet.Ord
variable {M V K D I J P Q R S A X Y U W G H L F p q r s t a b x y z : Z}
variable {γ ε δ α β η τ : Ord} {ι : Type}
local notation "Γ" => γ.toZFSet
local notation "Δ" => δ.toZFSet
local notation "E₀" => ε.toZFSet


/- A limit height denotes the old collapse. A successor height ε+1 denotes
   the binary graph on γ × ε. Height zero has no entries. -/
def Last (D t : Z) := t ∈ D ∧ ∀ z ∈ D, z ∈ t ∨ z = t

def Rule (w D b z r : Z) := r ∈ D ∧
  (((¬ ∃ t ∈ D, Last D t) ∧ Columns.Admissible w b r) ∨
   ∃ t ∈ D, Last D t ∧ b ∈ t ∧ (z = natZ 0 ∨ z = natZ 1))

theorem rule_code (w d b z r : ι) :
    Expressible (fun _ v => Rule (v w) (v d) (v b) (v z) (v r)) := by
  unfold Rule Last Columns.Admissible
  apply Expressible.conj
  · firstOrder
  apply Expressible.disj
  · firstOrder
  apply Expressible.bounded
  apply Expressible.conj
  · firstOrder
  apply Expressible.conj
  · firstOrder
  exact (Referee.number_code 0 (some z)).disj (Referee.number_code 1 (some z))

theorem last_iff : Last (Ordinal.toZFSet (ε+1)) t ↔ t = E₀ := by
  rw [Last,Ordinal.toZFSet_add_one]
  constructor
  · rintro ⟨h,k⟩
    rcases mem_insert_iff.mp h with r|r
    · exact r
    rcases k _ (mem_insert _ _) with o|o
    · exact (mem_asymm r o).elim
    exact o.symm
  rintro rfl
  refine ⟨mem_insert _ _,fun _ h => ?_⟩
  exact (mem_insert_iff.mp h).symm

theorem rule_limit (l : Order.IsSuccLimit δ) (k : b ∈ Δ) :
    Rule omegaZ Δ b z r ↔ Columns.Admissible omegaZ b r := by
  have no : ¬ ∃ t ∈ Δ, Last Δ t := by
    rintro ⟨t,h,_,a⟩
    obtain ⟨u,i,x⟩ := ((Limit.noLast_iff _).mpr l).2 _ h
    rcases a _ i with g|rfl
    · exact mem_asymm x g
    exact mem_irrefl _ x
  refine ⟨?_,fun h => ⟨?_,.inl ⟨no,h⟩⟩⟩
  · rintro ⟨_,h|⟨u,g,p,_⟩⟩
    · exact h.2
    exact (no ⟨u,g,p⟩).elim
  rcases h with h|⟨_,e⟩
  · exact (isOrdinal_toZFSet _).mem_trans h k
  exact e.symm ▸ k

theorem two : z ∈ natZ 2 ↔ z = natZ 0 ∨ z = natZ 1 := by
  constructor
  · intro h
    obtain ⟨i,k,rfl⟩ := index_lt h
    rcases show i = 0 ∨ i = 1 from by omega with rfl|rfl <;> simp
  rintro (rfl|rfl) <;> exact natZ_lt.mpr (by decide)

theorem rule_succ (l : Ordinal.omega0 ≤ ε) :
    Rule omegaZ (Ordinal.toZFSet (ε+1)) b z z.rank.toZFSet ↔ b ∈ E₀ ∧ z ∈ natZ 2 := by
  have k : E₀ ∈ Ordinal.toZFSet (ε+1) :=
    Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_succ _)
  constructor
  · rintro ⟨_,⟨f,_⟩|⟨u,_,v,p,q⟩⟩
    · exact (f ⟨_,k,last_iff.mpr rfl⟩).elim
    obtain rfl := last_iff.mp v
    exact ⟨p,two.mpr q⟩
  rintro ⟨p,q⟩
  refine ⟨?_,.inr ⟨_,k,last_iff.mpr rfl,p,two.mp q⟩⟩
  obtain ⟨n,_,rfl⟩ := index_lt q
  rw [natZ,Ordinal.rank_toZFSet]
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (((Ordinal.natCast_lt_omega0 n).trans_le l).trans
    (Order.lt_succ _))

end
end CanonicalContinuum.Flat
