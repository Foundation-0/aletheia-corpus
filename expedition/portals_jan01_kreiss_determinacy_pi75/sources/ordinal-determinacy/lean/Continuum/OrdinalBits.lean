import Continuum.GlobalNumbers
namespace CanonicalContinuum.Diagram
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing
open CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ : UniversalDet.Ord} {ι : Type} {seat : Seat}
variable {x₁ x₂ : Play (Letter X)}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
local notation "V₁" => extension M G
open UniversalDet.OrdinalDefinition UniversalDet.Foundations.Levy
variable {C Q Z₁ Z₂ H₁ H₂ c d f g h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}
open CanonicalContinuum.Referee
variable {v q w l m₁ b₁ p₁ : Z}

/-- A single class predicate in the ground. It codes all membership diagrams at once. -/
def Bit (M i : Z) :=
  ∃ L ∈ M, Listing.OrdinalTest L ∧ ∃ G ∈ M, Chart M L G ∧
    ∃ K ∈ M, Listing.OrdinalTest K ∧ ∃ F ∈ M, Chart M K F ∧
      ∃ j ∈ K, Number G i K j ∧ Symbol M K F j

theorem bit_code (i : ι) : Expressible (fun M v => Bit M (v i)) := by
  unfold Bit
  iterate 2
    apply Expressible.bound
    apply Expressible.conj (by unfold Listing.OrdinalTest; firstOrder)
    apply Expressible.bound
    apply Expressible.conj (chart_code _ _)
  apply Expressible.bounded
  exact (number_expr _ _ _ _).conj (symbol_code _ _ _)

theorem ordinal (m : ModelsZF M) (h : Bit M i) : i.IsOrdinal := by
  obtain ⟨L,l,o,G,_,c,_,_,_,_,_,_,_,_,r,_⟩ := h
  obtain ⟨_,_,s,p⟩ := (chart_iff m l).mp c
  exact (Listing.ordinal_iff.mp o).mem (s (pair_mem_prod.mp (p.1.2.1.1 r)).1)

theorem bit_iff (m : ModelsZF M) (s : M ⊆ N)
    (k : Λ ∈ M) (f : F ∈ M) (p : Chart M Λ F)
    (l : Γ ∈ M) (g : G ∈ M) (u : Chart M Γ G) (h : Λ ∈ Γ) :
    x ∈ bits M Λ F ↔ x ∈ Λ ∧ ∃ i ∈ N, Number G i Λ x ∧ Bit M i := by
  constructor
  · intro a
    obtain ⟨w,b⟩ := mem_sep.mp a
    obtain ⟨i,t,r⟩ := (chart_full m l u).1 _ h _ ((isOrdinal_toZFSet _).mem_trans w h)
    exact ⟨w,i,s (m.trans _ l t),r,_,l,Listing.ordinal_iff.mpr (isOrdinal_toZFSet _),
      _,g,u,_,k,Listing.ordinal_iff.mpr (isOrdinal_toZFSet _),_,f,p,x,w,r,b⟩
  rintro ⟨w,i,_,e,L,a,o,T,_,z,K,b,_,Q,_,y,j,_,d,c⟩
  obtain ⟨rfl,rfl⟩ := global_unique m m l (isOrdinal_toZFSet _) u a (Listing.ordinal_iff.mp o) z e d
  obtain rfl := chart_agree m m k b p y
  exact mem_sep.mpr ⟨w,c⟩

def Visible (M N : Z) := Pred N ZFSet.IsOrdinal (fun v : Env Unit => Bit M (v ()))

theorem visible_self (m : ModelsZF M) : Visible M M := Pred.of_code m (bit_code ())

theorem read_bits (m : ModelsZF M) (n : ModelsZF N) (s : M ⊆ N) (d : Visible M N)
    (k : Λ ∈ M) (f : F ∈ M) (p : Chart M Λ F) : OD N (bits M Λ F) := by
  have a := Width.max_mem k m.omega_mem
  obtain ⟨γ,b⟩ := next_exists m a
  obtain ⟨q,r⟩ := max_lt_iff.mp (b.above m a)
  obtain ⟨G,g,u⟩ := chart_exists m (b.initial m a) r.le
  have w := chart_def n (s b.mem) (s g) (upward m n s b.mem u)
  have t : Def N ZFSet.IsOrdinal Λ := parameter (s k) (isOrdinal_toZFSet _)
  have l : Pred N ZFSet.IsOrdinal (fun v : Env (Option Unit) => Number G (v none) Λ (v (some ()))) :=
    ((Pred.of_code n (number_expr none (some (some none)) (some none)
      (some (some (some ()))))).fix w).fix t
  have c : Definition.Class N ZFSet.IsOrdinal (bits M Λ F) := by
    apply (t.members.conj (l.conj (d.relabel (fun _ => none))).bind).change
    intro v _
    exact (bit_iff m s k f p b.mem g u (Ordinal.toZFSet_mem_toZFSet_iff.mpr q)).symm
  exact od_iff.mpr (c.define n (s (bits_od m k f p).1))

theorem from_class (m : ModelsZF M) (n : ModelsZF N) (s : M ⊆ N) (d : Visible M N) :
    HOD M ⊆ HOD N := by
  apply recover m n s
  intro α i
  have l := Width.max_mem i m.omega_mem
  obtain ⟨κ,r⟩ := next_exists m l
  obtain ⟨q,u⟩ := max_lt_iff.mp (r.above m l)
  obtain ⟨F,f,p⟩ := chart_exists m (r.initial m l) u.le
  exact ⟨κ,q.le,r.mem,F,f,p,read_bits m n s d r.mem f p⟩

end
end CanonicalContinuum.Diagram
