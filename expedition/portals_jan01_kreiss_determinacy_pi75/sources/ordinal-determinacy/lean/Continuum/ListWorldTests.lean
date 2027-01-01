import Continuum.NestedWorlds
namespace CanonicalContinuum.Long
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Matrix CanonicalContinuum.Referee
noncomputable section
variable {M N V D K B X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ρ μ : UniversalDet.Ord} {ι : Type}
local notation "Λ" => κ.toZFSet
local notation "Κ" => ρ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
variable {E₀ : Expanded} {L₀ : Language}
local notation "J₀" => E₀.carrier
local notation "K₀" => world V J₀ I

def RankTest (L₀ : Language) (M d X : Z) :=
  ∃ B ∈ M, Limit.Hierarchy.Value M d B ∧
    ∀ x ∈ M, x ∈ X ↔ x ∈ B ∧ Holds M L₀.inside (fun _ => x)

def ListsTest (M I X Y : Z) := ∀ f ∈ M, f ∈ Y ↔ IsFunc I X f

def BaseTest (M X Y T : Z) :=
  ∀ x ∈ M, x ∈ T ↔ x = X ∨ x = Y ∨ x ∈ X ∨ x ∈ Y ∨
    (∃ f ∈ Y, x ∈ f) ∨ (∃ f ∈ Y, ∃ p ∈ f, x ∈ p) ∨ (∃ f ∈ Y, ∃ p ∈ f, ∃ q ∈ p, x ∈ q)

theorem rank_code (L₀ : Language) (d x : ι) :
    Expressible (fun M v => RankTest L₀ M (v d) (v x)) := by
  unfold RankTest
  apply Expressible.bound
  apply Expressible.conj (Limit.Hierarchy.code_value _ _)
  apply Expressible.univ
  apply Expressible.iff (Expressible.member _ _)
  exact (Expressible.member _ _).conj (pure_expr L₀.inside (fun _ => none))

theorem lists_code (i x y : ι) :
    Expressible (fun M v => ListsTest M (v i) (v x) (v y)) := by
  unfold ListsTest; firstOrder

theorem base_code (x y z : ι) :
    Expressible (fun M v => BaseTest M (v x) (v y) (v z)) := by
  unfold BaseTest; firstOrder

theorem rank_test (m : ModelsZF V) (h : Search.Code.Describes L₀ V E₀)
    (d : A₀ ∈ V) (x : X ∈ V) : RankTest L₀ V A₀ X ↔ X = rankIn J₀ α := by
  constructor
  · rintro ⟨B,b,r,p⟩
    obtain rfl := (Limit.Hierarchy.value_iff m d b).mp r
    ext y
    rw [rankIn_iff]
    constructor
    · intro k
      have a := m.trans _ x k
      have u := (p _ a).mp k
      exact ⟨(h.inside _ a).mp u.2,(rankIn_iff.mp u.1).2⟩
    rintro ⟨a,l⟩
    exact (p _ (h.sub a)).mpr ⟨rankIn_iff.mpr ⟨h.sub a,l⟩,(h.inside _ (h.sub a)).mpr a⟩
  rintro rfl
  exact ⟨_,m.rank_mem d,(Limit.Hierarchy.value_iff m d (m.rank_mem d)).mpr rfl,
    fun _ a => by rw [h.inside _ a,rankIn_iff,rankIn_iff,and_iff_right a,and_comm]⟩

theorem lists_test (m : ModelsZF V) (y : Y ∈ V) :
    ListsTest V I X Y ↔ Y = lists V I X := by
  constructor
  · intro t
    ext f
    rw [lists_iff]
    exact ⟨fun a => ⟨m.trans _ y a,(t _ (m.trans _ y a)).mp a⟩,fun a => (t _ a.1).mpr a.2⟩
  rintro rfl f h
  rw [lists_iff,and_iff_right h]

theorem base_test (m : ModelsZF V) (x : X ∈ V) (y : Y ∈ V) (z : T ∈ V) :
    BaseTest V X Y T ↔ T = base X Y := by
  constructor
  · intro t
    ext f
    exact ⟨fun a => in_base.mpr ((t _ (m.trans _ z a)).mp a),
      fun a => (t _ (m.trans _ (base_mem m x y) a)).mpr (in_base.mp a)⟩
  rintro rfl _ _
  exact in_base

end
end CanonicalContinuum.Long
