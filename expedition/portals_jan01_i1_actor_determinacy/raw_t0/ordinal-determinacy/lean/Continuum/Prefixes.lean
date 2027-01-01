import Continuum.ReflectingPrefixes
import Continuum.ParameterFree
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
variable {s₀ : Forcing.Presentation} {π τ : Z → Prop}
local notation "V₂" => extension K G

/-- Structural data only. Countability is external and used for the
referee-from-a-name argument. -/
structure Prefixes (K B : Z) : Prop where
  ground : ModelsZF K
  dc : DC K
  cnt : (K : Set Z).Countable
  model : ModelsZFC B
  sub : K ⊆ B
  bound : BoundedStages K B
  reflect : Windows K B

theorem prefixes (u : Presented s₀ U K G P R) (cuts : CofinalCuts s₀ K G P R)
    (d : DC K) (cnt : (K : Set Z).Countable) : Prefixes K V₂ := by
  refine ⟨u.union.model,d,cnt,u.model cuts,u.sub,?_,windows u cuts⟩
  intro z hz
  obtain ⟨n,hn,e⟩ := (eval_extension _ _ _).mp hz
  obtain ⟨i,hi,Q,S,t,h,_⟩ := cuts _ (u.union.model.rankOrdinal hn)
  have eq := val_restrict h.union.model.trans (u.restrict h) n (rankIn_iff.mpr ⟨hn,hi⟩)
  exact ⟨Q,S,t,G ∩ Q,h.base,h.top,h.closed,u.prefix_generic h,
    evaluations_subset (eval_extension _ _) (u.model cuts).1 u.sub
      (u.partial_mem cuts h.base.conditions),(eval_extension _ _ _).mpr ⟨n,hn,eq.trans e⟩⟩

namespace Prefixes
variable (p₀ : Prefixes K B)
include p₀

theorem old : OldPlays K B := by
  intro X hx x h
  obtain ⟨P,R,_,G,o,_,cl,g,_,a⟩ := p₀.bound _ h
  have b : Base K P R := ⟨p₀.ground,o⟩
  exact b.old p₀.dc cl g (eval_extension _ _) _ hx _ a

theorem ordinal (a : A₀ ∈ B) : A₀ ∈ K := by
  obtain ⟨_,_,_,_,o,_,_,_,_,k⟩ := p₀.bound _ a
  exact Successor.old_ordinal ⟨p₀.ground,o⟩ k

theorem old_ord (a : x ∈ B) (b : x.IsOrdinal) : x ∈ K := by
  rw [← b.toZFSet_rank_eq] at a ⊢
  exact p₀.ordinal a

theorem games (hx : X ∈ K) (ha : A ∈ K) (i : Seat) : Wins B X A i ↔ Weak.Can K X A i :=
  referee_iff p₀.ground p₀.cnt p₀.model p₀.sub p₀.old p₀.bound hx ha i

theorem winner (hx : X ∈ K) (ha : A ∈ K) : WinnerIn B X A ↔ Weak.Determined K X A :=
  or_congr (p₀.games hx ha .first) (p₀.games hx ha .second)

theorem bounded (o : ∀ y : Z, y.IsOrdinal → τ y) (w : ∀ y ∈ B, π y → Def K τ y)
    (a : Def B π A) (s : A ⊆ K) : Def K τ A := by
  have r := p₀.ordinal (p₀.model.1.rankOrdinal a.1)
  exact windows_down p₀.ground p₀.model.1 p₀.sub p₀.reflect o w
    ((Obstruction.rank_def p₀.ground r).enlarge o)
    (fun _ i => rankIn_iff.mpr ⟨s i,rank_lt_of_mem i⟩) a.members

theorem down (o : ∀ y : Z, y.IsOrdinal → τ y) (w : ∀ y ∈ B, π y → Def K τ y)
    (hx : X ∈ K) (a : IsPayoff B X A) (d : Def B π A) :
    IsPayoff K X A ∧ Def K τ A := by
  have s : A ⊆ K := by
    intro y i
    obtain ⟨x,rfl⟩ := a.2 _ i
    exact p₀.old X hx x (p₀.model.1.trans _ a.1 i)
  have l := p₀.bounded o w d s
  exact ⟨⟨l.1,a.2⟩,l⟩

theorem equal (h : Class B ZFSet.IsOrdinal K) (o : ∀ y : Z, y.IsOrdinal → τ y)
    (w : ∀ y ∈ B, τ y → y ∈ K) (hx : X ∈ K) :
    (IsPayoff B X A ∧ Def B τ A) ↔ (IsPayoff K X A ∧ Def K τ A) :=
  ⟨fun a => p₀.down o (fun _ b j => parameter (w _ b j) j) hx a.1 a.2,
    fun a => ⟨⟨p₀.sub a.1.1,a.1.2⟩,ascend p₀.sub (h.enlarge o) a.2⟩⟩

theorem equal_od (h : Class B ZFSet.IsOrdinal K) (hx : X ∈ K) :
    (IsPayoff B X A ∧ OD B A) ↔ (IsPayoff K X A ∧ OD K A) := by
  rw [od_iff,od_iff]
  exact p₀.equal h (fun _ j => j) (fun _ a b => p₀.old_ord a b) hx

theorem equal_with (h : Class B ZFSet.IsOrdinal K) (hx : X ∈ K) (hz : z ∈ K) :
    (IsPayoff B X A ∧ Def B (With z) A) ↔ (IsPayoff K X A ∧ Def K (With z) A) :=
  p₀.equal h (fun _ j => .inl j) (fun _ a b => b.elim (p₀.old_ord a)
    (fun e => e.symm ▸ hz)) hx

theorem lists (f : ℕ → Z) (a : seqZ f ∈ B) (o : ∀ n, (f n).IsOrdinal) : seqZ f ∈ K :=
  old_lists p₀.ground p₀.model.1 p₀.old (fun _ => p₀.ordinal) f a (fun n =>
    p₀.old_ord (snd_in p₀.model.1.trans (p₀.model.1.trans _ a
      ((seqZ_apply f n _).mpr rfl))) (o n))

end Prefixes
end
end CanonicalContinuum.Referee
