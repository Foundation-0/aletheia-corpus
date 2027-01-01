import UniversalDet.SearchDecoder
import UniversalDet.FinalTransfer

/-!
# The arbitrary-alphabet reduction

The surjection from the canonical alphabet and the pullback payoff are
in the inner model J. Only the outer ground needs to contain the section.
-/
namespace UniversalDet.Search.Code
noncomputable section
open ZFSet
variable {M X Y J F A : Z}
local notation "P₂" => ZFSet.pair

def Onto (Y X F : Z) := IsFunc Y X F ∧ ∀ x ∈ X, ∃ y ∈ Y, P₂ y x ∈ F

def fiber (Y F x : Z) := Y.sep (fun y => P₂ y x ∈ F)

theorem fiber_in (m : ModelsZF M) (hy : Y ∈ M) (hf : F ∈ M) {x : Z} (hx : x ∈ M) :
    fiber Y F x ∈ M := by
  have ep : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      P₂ (v none) (v (some 0)) ∈ v (some 1)) := by firstOrder
  exact ep.sep m hy ![x,F] (by intro i; fin_cases i; exact hx; exact hf)

def IsFiber (Y F x b : Z) :=
  (∀ y ∈ b, y ∈ Y) ∧ ∀ y ∈ Y, y ∈ b ↔ P₂ y x ∈ F

theorem isFiber_iff {x b : Z} : IsFiber Y F x b ↔ b = fiber Y F x := by
  constructor
  · intro h
    ext y
    rw [fiber,mem_sep]
    exact ⟨fun k => ⟨h.1 _ k,(h.2 _ (h.1 _ k)).mp k⟩,fun k => (h.2 _ k.1).mpr k.2⟩
  · rintro rfl
    exact ⟨fun _ h => sep_subset h,fun _ h => by rw [fiber,mem_sep,and_iff_right h]⟩

theorem section_exists (m : ModelsZF M) (ac : ChoiceIn M)
    (hx : X ∈ M) (hy : Y ∈ M) (hf : F ∈ M) (surj : Onto Y X F) :
    ∃ f : El X → El Y, letterZ f ∈ M ∧ ∀ x, P₂ (f x).val x.val ∈ F := by
  obtain ⟨s⟩ := selection_exists m ac hy
  have pick (x : El X) : ∃ y : El Y, P₂ y.val x.val ∈ F ∧
      ∀ z, P₂ (fiber Y F x.val) z ∈ s.graph ↔ y.val = z := by
    obtain ⟨y,hy',p⟩ := surj.2 _ x.property
    obtain ⟨z,hz,g,u⟩ := s.picks _ (fiber_in m hy hf (m.trans _ hx x.property)) sep_subset
      ⟨y,mem_sep.mpr ⟨hy',p⟩⟩
    exact ⟨⟨_,sep_subset hz⟩,(mem_sep.mp hz).2,fun t =>
      ⟨fun k => (u t k).symm,fun e => e ▸ g⟩⟩
  let f : El X → El Y := fun x => (pick x).choose
  refine ⟨f,?_,fun x => (pick x).choose_spec.1⟩
  let P := fun z => ∃ x ∈ X, ∃ y ∈ Y, ∃ b ∈ M, z = P₂ x y ∧
    IsFiber Y F x b ∧ P₂ b y ∈ s.graph
  have eq : letterZ f = (prod X Y).sep P := by
    ext z
    constructor
    · intro h
      obtain ⟨x,rfl⟩ := mem_range.mp h
      exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨x.property,(f x).property⟩,
        _,x.property,_,(f x).property,_,fiber_in m hy hf (m.trans _ hx x.property),
        rfl,isFiber_iff.mpr rfl,((pick x).choose_spec.2 _).mpr rfl⟩
    · intro h
      obtain ⟨x,hx',y,_,b,_,rfl,g,p⟩ := (mem_sep.mp h).2
      obtain rfl := isFiber_iff.mp g
      exact (letterZ_at f ⟨x,hx'⟩ _).mpr (((pick ⟨x,hx'⟩).choose_spec.2 _).mp p)
  have ep : Expressible (fun W (v : Option (Fin 4) → Z) =>
      ∃ x ∈ v (some 0), ∃ y ∈ v (some 1), ∃ b ∈ W, v none = P₂ x y ∧
        IsFiber (v (some 1)) (v (some 2)) x b ∧ P₂ b y ∈ v (some 3)) := by
    unfold IsFiber
    firstOrder
  rw [eq]
  exact ep.sep m (m.product hx hy) ![X,Y,F,s.graph]
    (by intro i; fin_cases i; exact hx; exact hy; exact hf; exact s.member)

def Preimage (ω Y X F A y : Z) :=
  IsFunc ω Y y ∧ ∃ u ∈ A, ∀ i ∈ ω, ∀ z ∈ Y, P₂ i z ∈ y →
    ∃ x ∈ X, P₂ i x ∈ u ∧ P₂ z x ∈ F

def preimageZ (J Y X F A : Z) :=
  ((prod omegaZ Y).powerset ∩ J).sep (Preimage omegaZ Y X F A)

set_option maxHeartbeats 800000 in
theorem preimage_payoff (m : ModelsZF J) (hx : X ∈ J) (hy : Y ∈ J)
    (hf : F ∈ J) (ha : A ∈ J) : IsPayoff J Y (preimageZ J Y X F A) := by
  have ep : Expressible (fun _ (v : Option (Fin 5) → Z) =>
      Preimage (v (some 0)) (v (some 1)) (v (some 2)) (v (some 3)) (v (some 4)) (v none)) := by
    unfold Preimage
    firstOrder
  have hv : InModel J ![omegaZ,Y,X,F,A] := by
    intro i; fin_cases i; exact m.omega_mem; exact hy; exact hx; exact hf; exact ha
  exact ⟨ep.sep m (m.power _ (m.product m.omega_mem hy)) ![omegaZ,Y,X,F,A] hv,
    fun _ h => isFunc_iff_play.mp (mem_sep.mp h).2.1⟩

theorem preimage_reduces (m : ModelsZF M) (inc : J ⊆ M) (oldPlays : OldPlays J M)
    (hx : X ∈ J) (hy : Y ∈ J) (hA : IsPayoff J X A) (surj : Onto Y X F)
    (f : El X → El Y) (hf : letterZ f ∈ M) (sectionOf : ∀ x, P₂ (f x).val x.val ∈ F) :
    Reduces M f A (preimageZ J Y X F A) := by
  refine ⟨hf,fun x hm => ?_⟩
  have internal := oldPlays Y hy (f ∘ x) (compose_play m m.omega_mem (inc hx) (inc hy) f hf x hm)
  have fn := play_isFunc (f ∘ x)
  constructor
  · intro h
    refine mem_sep.mpr ⟨mem_inter.mpr ⟨mem_powerset.mpr fn.1,internal⟩,
      fn,_,h,?_⟩
    intro i hi z _ k
    obtain ⟨n,rfl⟩ := omegaZ_cases hi
    obtain rfl := (at_nat _ _).mp k
    exact ⟨_,(x n).property,(at_nat _ _).mpr rfl,sectionOf _⟩
  · intro h
    obtain ⟨_,u,hu,rel⟩ := (mem_sep.mp h).2
    obtain ⟨y,rfl⟩ := hA.2 u hu
    have eq : y = x := by
      funext n
      obtain ⟨z,_,e,g⟩ := rel (natZ n) (natZ_in_omega _) _ (f (x n)).property
        ((at_nat (f ∘ x) _).mpr rfl)
      exact Subtype.ext (((at_nat y n).mp e).trans
        ((surj.1.2 _ (f (x n)).property).unique g (sectionOf _)))
    exact eq ▸ hu

/-- Closure of the inner model under countable sequences of its elements
in M is enough. No hypotheses about closure in the later extensions. -/
theorem old_plays (m : ModelsZF J) (closed : ∀ x : Play Z, seqZ x ∈ M →
    (∀ n, x n ∈ J) → seqZ x ∈ J) : OldPlays J M :=
  fun _ hx x h => closed (fun i => (x i).val) h (fun i => m.trans _ hx (x i).property)

end
end UniversalDet.Search.Code
