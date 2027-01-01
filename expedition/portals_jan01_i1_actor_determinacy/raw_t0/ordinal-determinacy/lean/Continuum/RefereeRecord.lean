import Continuum.RefereeRequest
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

theorem record_iff (m : ModelsZF M) (l : X ∈ M) (w : Weak.Program M X)
    {r₁ : Play (Letter w.state)} :
    Record seat M omegaZ (natZ 0) X w.state w.start.val w.rule (playZ x₁) (playZ r₁) ↔
    w.Transcript seat x₁ r₁ := by
  constructor
  · rintro ⟨g,e⟩
    refine ⟨Subtype.ext ((seqZ_apply _ _ _).mp g),?_⟩
    intro n
    have p := e _ (natZ_in_omega n) _ (natZ_in_omega (n+1)) ((succ_iff _ _).mpr rfl)
      _ (posZ_internal m l (prefixAt x₁ n)) (Match.history _ _) (Weak.prefix_sub _ _)
      _ (r₁ n).property _ (r₁ (n+1)).property _ (x₁ n).property
      ((seqZ_apply _ _ _).mpr rfl) ((seqZ_apply _ _ _).mpr rfl) ((seqZ_apply _ _ _).mpr rfl)
    exact ⟨fun h => (message_iff m w.states l (r₁ (n+1)).property (x₁ n).property).mp
      (p.1 ((Weak.own_iff m n).mpr h)),fun h =>
        Subtype.ext (p.2 (fun t => h ((Weak.own_iff m n).mp t)))⟩
  rintro ⟨a,v⟩
  refine ⟨(seqZ_apply _ _ _).mpr (congrArg Subtype.val a),?_⟩
  intro i t j _ d P _ f h r _ s _ x _ u q z
  obtain ⟨n,rfl⟩ := omegaZ_cases t
  obtain rfl := (succ_iff _ _).mp d
  obtain rfl := Match.agree (Match.history x₁ n) f (isFunc_unique (play_isFunc x₁)) (Weak.prefix_sub _ _) h
  obtain rfl := (seqZ_apply _ _ _).mp u
  obtain rfl := (seqZ_apply _ _ _).mp q
  obtain rfl := (seqZ_apply _ _ _).mp z
  exact ⟨fun e => (message_iff m w.states l (r₁ (n+1)).property (x₁ n).property).mpr
    ((v n).1 ((Weak.own_iff m n).mp e)),
    fun e => congrArg Subtype.val ((v n).2 (fun p => e ((Weak.own_iff m n).mpr p)))⟩

def ForceWin (b : Seat) (M w o X A : Z) :=
  ∃ B ∈ M, ∃ h ∈ B, ∃ H ∈ M, Total M w X B H ∧
    ∀ F ∈ M, IsFunc w X F → ∀ R ∈ M, IsFunc w B R →
      Record b M w o X B h H F R → Weak.Outcome b F A

theorem force_code (b : Seat) (w o x a : ι) :
    Expressible (fun M v => ForceWin b M (v w) (v o) (v x) (v a)) := by
  unfold ForceWin
  apply Expressible.bound
  apply Expressible.bounded
  apply Expressible.bound
  apply Expressible.conj (total_code _ _ _ _)
  apply Expressible.univ
  apply Expressible.impl
  · firstOrder
  apply Expressible.univ
  apply Expressible.impl
  · firstOrder
  apply Expressible.impl (record_code _ _ _ _ _ _ _ _ _)
  cases b <;> firstOrder

theorem force_iff (m : ModelsZF M) (l : X ∈ M) :
    ForceWin seat M omegaZ (natZ 0) X A ↔ Weak.Can M X A seat := by
  constructor
  · rintro ⟨B,t,h,i,H,u,d,w⟩
    let a : Weak.Program M X := ⟨B,⟨h,i⟩,H,t,u,(total_iff m t l).mp d⟩
    exact ⟨a,fun x f r g v => w _ f (play_isFunc x) _ g (play_isFunc r)
      ((record_iff m l a).mpr v)⟩
  rintro ⟨a,w⟩
  refine ⟨_,a.states,_,a.start.property,_,a.instructions,(total_iff m a.states l).mpr a.total,?_⟩
  intro F f i R g j p
  obtain ⟨x,rfl⟩ := isFunc_iff_play.mp i
  obtain ⟨r,rfl⟩ := isFunc_iff_play.mp j
  exact w x f r g ((record_iff m l a).mp p)

end
end CanonicalContinuum.Referee
