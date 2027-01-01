import Continuum.IgnoreReferee
namespace CanonicalContinuum.Referee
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
open CanonicalContinuum.Gap CanonicalContinuum.Coding CanonicalContinuum.Matrix
variable {ρ μ : UniversalDet.Ord} {n : ℕ} {s₁ : Strategy (Letter X)}
local notation "Κ" => ρ.toZFSet

namespace ListsFrom
variable (p₀ : ListsFrom K V ρ)
include p₀

theorem dc : DC K := by
  intro B b E e w a
  obtain ⟨f,h,i,t⟩ := dc_zfc p₀.outer B (p₀.sub b) E (p₀.sub e) w a
  exact ⟨f,p₀.plays _ b _ h,i,t⟩

theorem graphs (a : X ∈ K) (i : I ∈ K) (v : F ∈ V) (f : IsFunc I X F)
    (l : Lists V Κ I) : F ∈ K :=
  p₀.functions i v ⟨fun _ j => prod_sub (fun _ u => u) (fun _ k => p₀.ground.trans _ a k)
    (f.1 j),f.2⟩ l

theorem listing_iff (i : I ∈ K) (a : X ∈ K) (l : Lists V Κ I) :
    Lists K I X ↔ Lists V I X := by
  refine ⟨fun h => enlarge h p₀.sub,?_⟩
  intro h
  by_cases n : X.Nonempty
  · obtain ⟨G,g,u,c⟩ := h
    obtain ⟨F,v,w,t⟩ := Columns.total p₀.outer.1 (p₀.sub i) (p₀.sub a) n g u c
    exact ⟨F,p₀.graphs a i v w l,isFunc_unique w,t⟩
  exact (Lists.idle p₀.ground i).adjust (fun _ u => u) (fun _ j => (n ⟨_,j⟩).elim)

theorem successor (i : A₀ ∈ K) (l : α ≤ ρ) :
    Next K α β ↔ Next V α β := by
  have z := (Lists.idle p₀.outer.1 (p₀.sub p₀.width)).adjust (fun _ j => j) (Limit.Packing.sub l)
  constructor
  · intro b
    exact ⟨p₀.sub b.mem,fun h => b.large ((p₀.listing_iff i b.mem z).mpr h),
      fun _ k => enlarge (b.small _ k) p₀.sub⟩
  intro b
  obtain ⟨γ,g⟩ := next_exists p₀.ground i
  rcases lt_trichotomy β γ with w|rfl|w
  · exact (b.large (enlarge (g.small _ w) p₀.sub)).elim
  · exact g
  exact (g.large ((p₀.listing_iff i g.mem z).mpr (b.small _ w))).elim

theorem histories (a : A₀ ∈ K) (l : Lists V Κ A₀) : HistoryDC K α := by
  intro X v R r w
  have b (F I) (f : F ∈ V) (t : IsFunc I X F) (s : I ⊆ A₀) (k : I ∈ K) : F ∈ K :=
    p₀.graphs v k f t (l.adjust (fun _ j => j) s)
  obtain ⟨F,c,g,t⟩ := Coding.history p₀.outer (p₀.sub a) X (p₀.sub v) R (p₀.sub r)
    (fun _ h _ j q => w _ h _ (b _ _ j q ((isOrdinal_toZFSet _).isTransitive _ h)
      (p₀.ground.trans _ a h)) q)
  exact ⟨F,b _ _ c g (fun _ i => i) a,g,t⟩

theorem level (w : Next V ρ κ) :
    Next K ρ κ ∧ Omega.Big K κ ∧ ∀ α < κ, HistoryDC K α := by
  have i := p₀.width
  have n := (p₀.successor i le_rfl).mpr w
  have s := p₀.histories i (Lists.idle p₀.outer.1 (p₀.sub i))
  exact ⟨n,⟨n.initial p₀.ground i,p₀.infinite.trans_lt (n.above p₀.ground i),
    n.regular p₀.ground i p₀.infinite s⟩,fun α l => p₀.histories
      (p₀.ground.trans _ n.mem (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)) (w.small _ l)⟩

theorem below_successor (w : Next V ρ κ) (l : α < κ) (p : Prefixes K B) (a : A ∈ K) :
    (∀ i, Wins B A₀ A i ↔ Wins V A₀ A i) ∧
    (∀ i, Wins V A₀ A i ↔ Weak.Can K A₀ A i) ∧
    (∀ i, Wins V A₀ A i ↔ Wins K A₀ A i) ∧
    (WinnerIn V A₀ A ↔ Weak.Determined K A₀ A) := by
  have v := p₀.ground.trans _ (p₀.level w).1.mem (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)
  have t := w.small _ l
  exact ⟨fun _ => p₀.small_game p v a t,fun _ => p₀.small_referee v t,
    fun _ => p₀.small_ordinary v t,or_congr (p₀.small_referee v t) (p₀.small_referee v t)⟩

end ListsFrom
end
end CanonicalContinuum.Referee
