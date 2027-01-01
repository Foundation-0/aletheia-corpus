import Foundations.DoubleNames

/-! Semantic tests for the second step, and their ground forcing formulas. -/
namespace UniversalDet.Foundations.Double
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Search.Code.Collapse Limit.Packing
variable {γ μ : Ord}
open Fusion
variable {τ σ ν u v : Z}

structure Ground (M : Z) (κ : Ord) : Prop where
  model : ModelsZFC M
  count : (M : Set Z).Countable
  unb : UnboundedSupercompacts M
  card : SupercompactIn M κ

abbrev Gen (M : Z) (κ : Ord) := Generic M (space M κ) (Tower.order M κ)
abbrev Body (M : Z) (κ : Ord) (g : Z) := Partials.conditions M κ (extension M g)
abbrev tests (M : Z) (κ : Ord) (p : Z) (φ : Form ι) := forces M (space M κ) (Tower.order M κ) p φ
def Valid (M : Z) (κ : Ord) (p τ : Z) :=
  ∀ g, Gen M κ g → p ∈ g → val g τ ∈ Body M κ g
def Above (M : Z) (κ : Ord) (p τ σ : Z) :=
  ∀ g, Gen M κ g → p ∈ g → val g σ ⊆ val g τ

theorem valid_code : Expressible (fun V (v : Fin 5 → Z) =>
    ∃ a ∈ v 0, ∃ A ∈ v 1, Partials.sectionTest V (v 2) (v 3) a A ∧
      Partials.passes (v 1) A (v 4)) := by
  unfold Partials.sectionTest Collapse.rows Partials.passes Dense
  firstOrder

theorem above_code : Expressible (fun _ (v : Fin 2 → Z) => ∀ x ∈ v 1, x ∈ v 0) := by
  firstOrder

def params (M : Z) (κ : Ord) (τ : Z) : Env (Fin 5) :=
  ![check unitCondition κ.toZFSet, check unitCondition (rankIn M κ),
    check unitCondition (levy κ), check unitCondition omegaZ, τ]

namespace Ground
variable (d : Ground M κ)
include d

theorem tower : Base M (space M κ) (Tower.order M κ) :=
  Tower.base d.model.1 d.card.2.1.1

theorem run (gen : Gen M κ g) : Founded M κ g :=
  ⟨⟨d.model,d.card,gen⟩,precipitous d.model d.count d.unb d.card _ gen⟩

theorem cap : rankIn M κ ∈ M := d.model.1.rank_mem d.card.2.1.1

theorem top : IsTop (space M κ) (Tower.order M κ) unitCondition :=
  Tower.top d.model.1 d.card

theorem parameters (h : τ ∈ rankIn M κ) : InModel M (params M κ τ) := by
  have t := d.tower.point d.top.1
  intro i
  fin_cases i
  · exact check_mem d.model.1 t d.card.2.1.1
  · exact check_mem d.model.1 t d.cap
  · exact check_mem d.model.1 t (levy_in d.model.1 d.card.2.1.1)
  · exact check_mem d.model.1 t d.model.1.omega_mem
  exact Preserve.low h

theorem valid_eval (h : τ ∈ rankIn M κ) (gen : Gen M κ g) :
    Holds (extension M g) valid_code.choose (val g ∘ params M κ τ) ↔ val g τ ∈ Body M κ g := by
  have v := d.tower.zf gen
  have i := d.tower.ground gen
  have inV : InModel (extension M g) (val g ∘ params M κ τ) :=
    fun j => (eval_extension _ _ _).mpr ⟨_,d.parameters h j,rfl⟩
  refine (valid_code.choose_spec _ v.trans _ _ inV).trans ?_
  change (∃ a ∈ val g (check unitCondition κ.toZFSet), ∃ A ∈ val g (check unitCondition (rankIn M κ)),
    Partials.sectionTest (extension M g) (val g (check unitCondition (levy κ)))
      (val g (check unitCondition omegaZ)) a A ∧
      Partials.passes (val g (check unitCondition (rankIn M κ))) A (val g τ)) ↔ _
  simp only [val_check (d.top.member gen)]
  rw [Partials.inside,and_iff_right ((eval_extension _ _ _).mpr ⟨τ,Preserve.low h,rfl⟩)]
  constructor
  · rintro ⟨a,ha,A,hA,t,p⟩
    have x := ((isOrdinal_toZFSet _).mem ha).toZFSet_rank_eq
    have l := Ordinal.toZFSet_mem_toZFSet_iff.mp (x.symm ▸ ha : a.rank.toZFSet ∈ κ.toZFSet)
    rw [← x] at t
    obtain rfl := (Partials.section_iff v (i d.card.2.1.1) l).mp t
    exact ⟨_,l,(Partials.passes_iff hA).mp p⟩
  rintro ⟨α,l,u⟩
  have t := small_levy d.model.1 d.card l
  exact ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr l,_,t,
    (Partials.section_iff v (i d.card.2.1.1) l).mpr rfl,(Partials.passes_iff t).mpr u⟩

theorem valid_iff (hp : p ∈ space M κ) (h : τ ∈ rankIn M κ) :
    tests M κ p valid_code.choose (params M κ τ) ↔ Valid M κ p τ := by
  rw [tests,d.tower.semantics d.count hp _ _ (d.parameters h)]
  exact ⟨fun k _ gen i => (d.valid_eval h gen).mp (k _ gen i),
    fun k _ gen i => (d.valid_eval h gen).mpr (k _ gen i)⟩

theorem exists_valid (gen : Gen M κ g) (h : τ ∈ rankIn M κ) (v : val g τ ∈ Body M κ g) :
    ∃ p ∈ g, Valid M κ p τ := by
  obtain ⟨p,i,k⟩ := (d.tower.truth gen _ _ (d.parameters h)).mp ((d.valid_eval h gen).mpr v)
  exact ⟨_,i,(d.valid_iff (gen.cond _ i) h).mp k⟩

theorem two (h : τ ∈ rankIn M κ) (j : σ ∈ rankIn M κ) : InModel M ![τ,σ] := by
  intro i; fin_cases i; exact d.model.1.trans _ d.cap h; exact Preserve.low j

theorem above_eval (h : τ ∈ rankIn M κ) (j : σ ∈ rankIn M κ) (gen : Gen M κ g) :
    Holds (extension M g) above_code.choose (val g ∘ ![τ,σ]) ↔ val g σ ⊆ val g τ := by
  have i : InModel (extension M g) (val g ∘ ![τ,σ]) :=
    fun k => (eval_extension _ _ _).mpr ⟨_,d.two h j k,rfl⟩
  refine (above_code.choose_spec _ (d.tower.zf gen).trans _ _ i).trans ?_
  exact ⟨fun t _ l => t _ l,fun t _ l => t l⟩

theorem above_iff (hp : p ∈ space M κ) (h : τ ∈ rankIn M κ) (j : σ ∈ rankIn M κ) :
    tests M κ p above_code.choose ![τ,σ] ↔ Above M κ p τ σ := by
  rw [tests,d.tower.semantics d.count hp _ _ (d.two h j)]
  exact ⟨fun k _ gen i => (d.above_eval h j gen).mp (k _ gen i),
    fun k _ gen i => (d.above_eval h j gen).mpr (k _ gen i)⟩

theorem exists_above (gen : Gen M κ g) (h : τ ∈ rankIn M κ) (j : σ ∈ rankIn M κ)
    (v : val g σ ⊆ val g τ) : ∃ p ∈ g, Above M κ p τ σ := by
  obtain ⟨p,i,k⟩ := (d.tower.truth gen _ _ (d.two h j)).mp ((d.above_eval h j gen).mpr v)
  exact ⟨_,i,(d.above_iff (gen.cond _ i) h j).mp k⟩

end Ground
end
end UniversalDet.Foundations.Double
