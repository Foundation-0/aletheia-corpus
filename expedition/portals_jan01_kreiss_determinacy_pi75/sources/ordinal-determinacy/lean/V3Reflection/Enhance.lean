import V3Reflection.Alphabet
import V3Main.ClubFind
namespace V3Reflection
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open UniversalDet.OrdinalDefinition CanonicalContinuum.Definition
open CanonicalContinuum CanonicalContinuum.Labels
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u v : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "W₀" => omegaZ
local notation "Ω₀" => Ordinal.omega0
local notation "T₀" => Fixed M x

open V3Main

theorem word_range (m : ModelsZF M) (k : K ∈ M) (a : z ∈ sequences M K) :
    ∃ X ∈ M, X ⊆ K ∧ Lists M W₀ X ∧ IsFunc W₀ X z := by
  let X := K.sep fun x => ∃ i ∈ W₀, pair i x ∈ z
  have d := (word.mp a).2
  have w : Approx.Surjects W₀ X z := by
    refine ⟨isFunc_iff.mpr ⟨?_,isFunc_unique d,?_⟩,fun _ h => (mem_sep.mp h).2⟩
    · intro t h
      obtain ⟨i,j,u,v,rfl⟩ := mem_prod.mp (d.1 h)
      exact pair_mem_prod.mpr ⟨j,mem_sep.mpr ⟨v,_,j,h⟩⟩
    intro i j
    obtain ⟨x,v,h⟩ := (isFunc_iff.mp d).2.2 _ j
    exact ⟨_,mem_sep.mpr ⟨v,_,j,h⟩,h⟩
  have b := (word.mp a).1
  exact ⟨_,range_in m k sep_subset b w,sep_subset,⟨_,b,isFunc_unique d,w.2⟩,w.1⟩

theorem containing {P : Z → Prop} (m : ModelsZFC M) (k : K ∈ M) (o : W₀ ⊆ K)
    (c : Club M K P) (a : z ∈ sequences M K) :
    ∃ L, V3Main.Small M K L ∧ z ∈ sequences M L ∧ P L := by
  obtain ⟨X,b,s,t,u⟩ := word_range m.1 k a
  obtain ⟨L,h,v,g⟩ := c.find m k o b s t
  exact ⟨_,h,word.mpr ⟨(word.mp a).1,Companion.widen v u⟩,g⟩

theorem even_inclusion (m : ModelsZF M) (k : K ∈ M) (o : K.IsOrdinal)
    (a : z ∈ sequences M K) (b : y ∈ sequences M K)
    (t : ∀ (n : ℕ) u, pair (natZ (2*n)) u ∈ y ↔ pair (natZ n) u ∈ z) :
    Fixed M z ⊆ Fixed M y := by
  obtain ⟨q,_,rfl⟩ := as_play a
  obtain ⟨p,j,rfl⟩ := as_play b
  have e : track .first p = q := by
    exact funext fun n => Subtype.ext ((at_nat p (2*n)).mp
      ((t n _).mpr ((at_nat q n).mpr rfl)))
  have f := fixedZF m j
  have d : playZ (track .first p) ∈ Fixed M (playZ p) :=
    track_mem f (Parameters.ord_mem m k o) _ (word.mp (generator m k o b)).1
  rw [e] at d
  exact V3Reflection.mono m (Parameters.definable m d)

def Enhanced (M K z : Z) := ∃ L, V3Main.Small M K L ∧ z ∈ sequences M L ∧
    ∃ E ∈ M, Approx.Surjects W₀ L E ∧ ∃ x ∈ reals M, ∃ y ∈ sequences M K,
      (∀ (n : ℕ) t, pair (natZ (2*n)) t ∈ y ↔ pair (natZ n) t ∈ z) ∧
      (∀ (n : ℕ) t, pair (natZ (4*n+1)) t ∈ y ↔ pair (natZ n) t ∈ E) ∧
      (∀ (n : ℕ) t, pair (natZ (4*n+3)) t ∈ y ↔ pair (natZ n) t ∈ x) ∧
      Fixed M y = Fixed M (pair L x) ∧ Fixed M z ⊆ Fixed M y ∧
      rows M z ⊆ rows M y ∧ Good (Fixed M y)

theorem enhance (m : ModelsZFC M) (k : ν.toZFSet ∈ M) (o : Ω₀ ≤ ν)
    (g : DeterminedOD M ν.toZFSet) (a : z ∈ sequences M ν.toZFSet) :
    Enhanced M ν.toZFSet z := by
  obtain ⟨L,h,w,_,e⟩ := containing m k (Ordinal.toZFSet_subset_toZFSet_iff.mpr o)
    (alphabet_determination m.1 k o g) a
  obtain ⟨E,j,u⟩ := h.onto m.1
  obtain ⟨t,q,d⟩ := relative_cone m.1 h.mem e
  obtain ⟨x,r,y,b,c,f,l,v,j',p⟩ := extraction (P₀ := Good) m.1 k (isOrdinal_toZFSet _)
    h.mem h.sub h.omega j u w ⟨t,q,fun x i s => (d x i s).1⟩
  exact ⟨_,h,w,_,j,u,_,r,_,b,c,f,l,v,even_inclusion m.1 k (isOrdinal_toZFSet _) a b c,j',p⟩

theorem ambient_bound (m : ModelsZFC M) (k : ν.toZFSet ∈ M) (o : Ω₀ ≤ ν)
    (g : DeterminedOD M ν.toZFSet) (a : z ∈ sequences M ν.toZFSet)
    (n : Next M Ω₀ α) : Lists M α.toZFSet (rows M z) := by
  obtain ⟨_,_,_,_,_,_,_,_,y,b,_,_,_,_,_,s,_,⟨_,_,v,_,c,_⟩,_⟩ := enhance m k o g a
  exact ambient m (word.mp b).1 s v c n

end
end V3Reflection
