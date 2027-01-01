import ExteriorHigh.TurnChoice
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

def First : Forcing.Binary (Fin 8) := fun M v p z =>
  ∃ n ∈ v 0, IsFunc n (v 1) p ∧ ∃ i ∈ v 0,
    (pair i n ∈ v 2 ∧ z = v 3) ∨ (pair i n ∈ v 4 ∧
      ∃ q ∈ M, ReadOdd (v 0) (v 2) (v 1) i p q ∧
        ∃ t ∈ v 0, Machine.Early (v 1) (v 5) (v 6) q t z ∧ q ∈ v 7)

def state (m : ModelsZF M) (hk : K ∈ M) (x : Play (Letter K)) (i : ℕ) :
    Letter (Positions M K) :=
  ⟨_,position m hk (prefixAt (right x) i)⟩

theorem prompt (m : ModelsZF M) (hk : K ∈ M) (d : ModelsZF E) (lo : M ⊆ E)
    (l : L ∈ M) {u : Play (Letter K)} (h : playZ u ∈ E)
    {e : Letter (Positions M K) → ℕ} (b : Machine.Least L u e) :
    ∃ s : Strategy (Letter K), strategyZ s ∈ E ∧
      ∀ x, Follows .first s x → left x = u ∘ e ∘ state m hk x := by
  let a := u 0
  let v := ![omegaZ,K,rounds .second,a.val,rounds .first,L,playZ u,Positions M K]
  have c : Forcing.Definable First := by
    intro β v i j;unfold First ReadOdd Machine.Early;firstOrder
  have g := relation_mem d c (v := v) (by
    intro i;fin_cases i;exact d.omega_mem;exact lo hk;exact rounds_mem d _
    exact lo (m.trans _ hk a.property);exact rounds_mem d _;exact lo l;exact h
    exact lo (positions_in m hk)) (positions_in d (lo hk)) (lo hk)
  let f := fun (x : Play (Letter K)) (n : ℕ) =>
    if turn n = .second then a else u (e (state m hk x (n/2)))
  have t : ∀ x n z, z ∈ K → (pair (posZ (prefixAt x n)) z ∈ Tower.relation First E v
      (Positions E K) K ↔ (f x n).val = z) := by
    intro x n z hz
    rw [relation_iff,and_iff_right (position d (lo hk) _),and_iff_right hz]
    constructor
    · rintro ⟨_,_,fr,_,hi,j⟩
      have q := length_of (X := K) (l := prefixAt x n) fr
      rw [Search.prefix_length] at q
      subst_vars
      obtain ⟨i,rfl⟩ := omegaZ_cases hi
      rcases j with ⟨l,r⟩|⟨l,_,_,p,_,ht,k,_⟩
      · obtain rfl := natZ_inj.mp ((rounds_at _ _ _).mp l)
        simpa [f,player_turn,v] using r.symm
      obtain rfl := natZ_inj.mp ((rounds_at _ _ _).mp l)
      obtain rfl := (read_pre x (n := i) (r := 2*i) le_rfl).mp p
      obtain ⟨j,rfl⟩ := omegaZ_cases ht
      obtain ⟨rfl,r⟩ := (Machine.early_iff b (state m hk x i) j z).mp k
      simpa [f,playerIndex,turn] using r
    rintro rfl
    refine ⟨_,natZ_in_omega _,Match.history x n,_,natZ_in_omega (n/2),?_⟩
    cases r : turn n with
    | second => exact .inl ⟨(rounds_at _ _ _).mpr (congrArg natZ (turn_index r).symm),by simp [f,r,v]⟩
    | first =>
      exact .inr ⟨(rounds_at _ _ _).mpr (congrArg natZ (turn_index r).symm),_,
        posZ_internal d (lo hk) _,(read_pre x (n := n/2) (by omega)).mpr rfl,_,
        natZ_in_omega _,(Machine.early_iff b (state m hk x (n/2)) _ _).mpr
          ⟨rfl,by simp [f,r]⟩,(state m hk x (n/2)).property⟩
  obtain ⟨s,i,j⟩ := turn_choice d (lo hk) a g sep_subset f t
  refine ⟨s,i,fun x h => funext fun n => ?_⟩
  change x (playerIndex .first n) = u (e (state m hk x n))
  rw [h _ (player_turn _ _),j]
  simp [f,playerIndex,turn]

end
end UniversalDet.ExteriorHigh.Flow
