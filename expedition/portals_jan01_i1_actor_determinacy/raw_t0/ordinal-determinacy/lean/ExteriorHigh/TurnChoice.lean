import ExteriorHigh.TurnPad
namespace UniversalDet.ExteriorHigh.Flow
noncomputable section
open Foundations ZFSet Search.Code Search.Code.Small Iteration Order Preserve
open Foundations.Tower Foundations.Stretch Companion Successor Forcing
open Foundations.Program Foundations.Auxiliary Foundations.Band
open Foundations.Race (AtNode Deck Ready Frame Bid Stream Can Landing Landed Answer Answered Past Stored
  State Linked Request Motion FromParent Route Round init Upper Scale Logged Listed Interlace Low)
variable {M P X Y Z' C Q R S T E K U V G F A B I J L H D a w : Z}
variable {α β κ δ η ζ : Ord} {ι : Type} {n : ℕ}
variable {j ρ : Z → Z}

variable {p q v z i k j' t f y x o u b c : Z}
open Descriptive

theorem turn_choice (m : ModelsZF M) (hk : K ∈ M) (a : Letter K)
    (r : R ∈ M) (sub : R ⊆ prod (Positions M K) K) (f : Play (Letter K) → ℕ → Letter K)
    (act : ∀ x n z, z ∈ K → (pair (posZ (prefixAt x n)) z ∈ R ↔ (f x n).val = z)) :
    ∃ s : Strategy (Letter K), strategyZ s ∈ M ∧ ∀ x n, s (prefixAt x n) = f x n := by
  have t : IsFunc (Positions M K) K R := by
    refine ⟨sub,?_⟩
    intro p hp
    obtain ⟨l,rfl⟩ := as_list hp
    obtain ⟨x,_,e⟩ := pad_mem m hk a l
    refine ⟨(f x l.length).val,?_,?_⟩
    · simpa only [e] using (act x l.length _ (f x l.length).property).mpr rfl
    intro b hb
    have i := sub hb
    have h := hb
    exact ((act x l.length b (pair_mem_prod.mp i).2).mp (by rwa [e])).symm
  obtain ⟨s,e⟩ := (strategy_iff m hk).mp t
  refine ⟨s,by rw [e];exact r,?_⟩
  intro x n
  apply Subtype.ext
  apply (strategyZ_at _ _ _).mp
  rw [e]
  exact (act x n _ (f x n).property).mpr rfl

def Second : Forcing.Binary (Fin 6) := fun _ v p z =>
  ∃ n ∈ v 0, IsFunc n (v 1) p ∧ ∃ i ∈ v 0,
    (pair i n ∈ v 2 ∧ z = v 3) ∨ (pair i n ∈ v 4 ∧ pair i z ∈ v 5)

theorem scripts (m : ModelsZF M) (hk : K ∈ M)
    (y : Play (Letter K)) (h : playZ y ∈ M) :
    ∃ s : Strategy (Letter K), strategyZ s ∈ M ∧ ∀ x, Follows .second s x → right x = y := by
  let a := y 0
  let v := ![omegaZ,K,rounds .first,a.val,rounds .second,playZ y]
  have d : Forcing.Definable Second := by intro β v i j;unfold Second;firstOrder
  have g := relation_mem m d (v := v) (by
    intro i;fin_cases i;exact m.omega_mem;exact hk;exact rounds_mem m _;exact m.trans _ hk a.property
    exact rounds_mem m _;exact h) (positions_in m hk) hk
  let f := fun (_ : Play (Letter K)) (n : ℕ) => if turn n = .first then a else y (n/2)
  have t : ∀ x n z, z ∈ K → (pair (posZ (prefixAt x n)) z ∈ Tower.relation Second M v
      (Positions M K) K ↔ (f x n).val = z) := by
    intro x n z hz
    rw [relation_iff,and_iff_right (position m hk _),and_iff_right hz]
    constructor
    · rintro ⟨_,_,u,_,hi,j⟩
      have e := length_of (X := K) (l := prefixAt x n) u
      rw [Search.prefix_length] at e
      subst_vars
      obtain ⟨i,rfl⟩ := omegaZ_cases hi
      rcases j with ⟨l,r⟩|⟨l,r⟩
      · obtain rfl := natZ_inj.mp ((rounds_at _ _ _).mp l)
        simpa [f,player_turn,v] using r.symm
      obtain rfl := natZ_inj.mp ((rounds_at _ _ _).mp l)
      simpa [f,player_turn,playerIndex,turn,show (2*i+1)/2 = i by omega] using (at_nat y _).mp r
    rintro rfl
    refine ⟨_,natZ_in_omega _,Match.history x n,_,natZ_in_omega (n/2),?_⟩
    cases e : turn n with
    | first => exact .inl ⟨(rounds_at _ _ _).mpr (congrArg natZ (turn_index e).symm),by simp [f,e,v]⟩
    | second => exact .inr ⟨(rounds_at _ _ _).mpr (congrArg natZ (turn_index e).symm),
        (at_nat y _).mpr (by simp [f,e])⟩
  obtain ⟨s,i,b⟩ := turn_choice m hk a g sep_subset f t
  refine ⟨s,i,fun x j => funext fun n => ?_⟩
  change x (playerIndex .second n) = y n
  rw [j _ (player_turn _ _),b]
  simp [f,playerIndex,turn,show (2*n+1)/2 = n by omega]

end
end UniversalDet.ExteriorHigh.Flow
