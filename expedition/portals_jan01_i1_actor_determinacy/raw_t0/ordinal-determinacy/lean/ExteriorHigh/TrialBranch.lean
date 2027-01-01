import ExteriorHigh.Trial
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

variable (m : ModelsZF M) (hk : K ∈ M) (hu : U ∈ M)
    (x : Play (Letter K)) (y : Play (Letter (markers U)))

abbrev exam (M X L T : Z) (x : Play (Letter K)) (y : Play (Letter (markers U))) (i : ℕ) :=
  Trial M omegaZ K X U L T (natZ i) (posZ (prefixAt (right x) i))
    (posZ (prefixAt y (2*i+1+1))) (left x i).val (right x i).val (y 0).val

theorem shorter {p : Z} {i n : ℕ} (f : IsFunc (natZ i) K p)
    (s : ∀ z ∈ p, z ∈ posZ (prefixAt x n)) : p = posZ (prefixAt x i) :=
  Match.agree f (Match.history x i) (isFunc_iff.mp (play_isFunc x)).2.1
    (fun _ h => history_sub x n (s _ h)) (history_sub x i)

include m hk hu in
theorem branch_iff :
    Branch (gameTree M K X U L T) x y ↔ ∀ i, exam M X L T x y i := by
  constructor
  · intro h i
    let n := 2*i+1+1
    have a := h n
    change test M K X U L T (natZ (prefixAt (fun j => (x j,y j)) n).length)
      (posZ ((prefixAt (fun j => (x j,y j)) n).map Prod.fst))
      (posZ ((prefixAt (fun j => (x j,y j)) n).map Prod.snd)) at a
    have eq := pair_inj.mp (zip_prefix x y n)
    rw [eq.1,eq.2,Search.prefix_length] at a
    obtain ⟨_,_,k,_,_,v,_,_,z,_,_,b,r,_,u,t⟩ := a _ (natZ_in_omega n) (.inr rfl)
      _ (posZ_internal m hk (prefixAt x n)) _ (posZ_internal m (markers_mem m hu) (prefixAt y n))
      ⟨Match.history _ _,Match.history _ _⟩ (fun _ j => j) (fun _ j => j)
      _ (natZ_in_omega i) _ (natZ_in_omega (2*i+1)) ((rounds_at _ _ _).mpr rfl) ((succ_iff _ _).mpr rfl)
    obtain rfl := (rounds_at _ _ _).mp k
    obtain rfl := (entry_pre x (i := 2*i) (n := n) (by unfold n;omega)).mp v
    obtain rfl := (entry_pre x (i := 2*i+1) (n := n) (Nat.lt_succ_self _)).mp z
    obtain rfl := (entry_pre y (i := 0) (n := n) (Nat.zero_lt_succ _)).mp b
    obtain rfl := (read_pre x (n := i) (r := n) (by unfold n;omega)).mp u
    exact t
  intro h n
  change test M K X U L T (natZ (prefixAt (fun j => (x j,y j)) n).length)
    (posZ ((prefixAt (fun j => (x j,y j)) n).map Prod.fst))
    (posZ ((prefixAt (fun j => (x j,y j)) n).map Prod.snd))
  have eq := pair_inj.mp (zip_prefix x y n)
  rw [eq.1,eq.2,Search.prefix_length]
  intro k _ _ p _ q _ f s g i hi j _ d t
  obtain ⟨i,rfl⟩ := omegaZ_cases hi
  obtain rfl := (rounds_at _ _ _).mp d
  obtain rfl := (succ_iff _ _).mp t
  obtain rfl := shorter x f.1 s
  obtain rfl := shorter y f.2 g
  exact ⟨_,natZ_in_omega _,(rounds_at _ _ _).mpr rfl,_,(left x i).property,
    (entry_pre x (i := 2*i) (n := 2*i+1+1) (by omega)).mpr rfl,_,(right x i).property,
    (entry_pre x (i := 2*i+1) (n := 2*i+1+1) (Nat.lt_succ_self _)).mpr rfl,_,(y 0).property,
    (entry_pre y (i := 0) (n := 2*i+1+1) (Nat.zero_lt_succ _)).mpr rfl,_,
    posZ_internal m hk _,(read_pre x (n := i) (r := 2*i+1+1) (by omega)).mpr rfl,h i⟩

end
end UniversalDet.ExteriorHigh.Flow
