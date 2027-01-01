import ExteriorHigh.TurnFirst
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

def markers (U : Z) := ({omegaZ} : Z) ∪ (omegaZ ∪ U)

theorem markers_mem (m : ModelsZF M) (h : U ∈ M) : markers U ∈ M :=
  m.un (m.sing m.omega_mem) (m.un m.omega_mem h)

theorem mark_top : omegaZ ∈ markers U := mem_union.mpr (.inl (mem_singleton.mpr rfl))
theorem mark_nat (i : ℕ) : natZ i ∈ markers U :=
  mem_union.mpr (.inr (mem_union.mpr (.inl (natZ_in_omega i))))
theorem mark_sub : U ⊆ markers U := fun _ h => mem_union.mpr (.inr (mem_union.mpr (.inr h)))

def Grant (K X v z : Z) :=
  ∃ w ∈ K, Response K v w ∧ ∃ x ∈ X, Auxiliary.Record K v w x z

def Shift (O U i q u : Z) :=
  IsFunc i U u ∧ ∀ h ∈ i, ∃ j ∈ O, Succ h j ∧ ∃ y ∈ U, pair h y ∈ u ∧ pair j y ∈ q

def Trial (M O K X U L T i p q v z a : Z) :=
  (a ∈ O ∨ a = O) ∧ ((i ∈ a ∨ i = a) → pair p v ∈ L) ∧
  (i = a → ¬ Grant K X v z) ∧ (a = O →
    ∃ b ∈ M, ∃ u ∈ M, IsFunc i X b ∧ Matches X K i b p ∧ Shift O U i q u ∧ pair b u ∈ T)

def Stage (M O o D R K J X U L T n p q : Z) :=
  ∀ i ∈ O, ∀ t ∈ O, pair i t ∈ R → Succ t n →
    ∃ k ∈ O, pair i k ∈ D ∧ ∃ v ∈ K, pair k v ∈ p ∧ ∃ z ∈ K, pair t z ∈ p ∧
    ∃ a ∈ J, pair o a ∈ q ∧ ∃ r ∈ M, ReadOdd O R K i p r ∧ Trial M O K X U L T i r q v z a

def Test (M O o D R K J X U L T n p q : Z) :=
  ∀ k ∈ O, (k ∈ n ∨ k = n) → ∀ r ∈ M, ∀ s ∈ M, Node K J k r s →
    (∀ z ∈ r, z ∈ p) → (∀ z ∈ s, z ∈ q) → Stage M O o D R K J X U L T k r s

abbrev test (M K X U L T n p q : Z) :=
  Test M omegaZ (natZ 0) (rounds .first) (rounds .second) K (markers U) X U L T n p q

def gameTree (M K X U L T : Z) : tree (Letter K × Letter (markers U)) :=
  ⟨{l | test M K X U L T (natZ l.length) (posZ (l.map Prod.fst)) (posZ (l.map Prod.snd))},by
    intro l z h k hk r u hu b hb t f g
    obtain ⟨i,rfl⟩ := omegaZ_cases hk
    have le : i ≤ l.length := r.elim (fun a => (natZ_lt.mp a).le) (fun a => (natZ_inj.mp a).le)
    apply h _ (natZ_in_omega i) (.inl (natZ_lt.mpr (by simp;omega))) _ hu _ hb t
    · rw [List.map_append,List.map_singleton];exact fun _ a => init_sub _ _ (f _ a)
    rw [List.map_append,List.map_singleton];exact fun _ a => init_sub _ _ (g _ a)⟩

def rawTree : Forcing.Binary (Fin 10) := fun M v p q => ∃ n ∈ v 0, Node (v 4) (v 5) n p q ∧
  Test M (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) n p q

set_option maxHeartbeats 4000000 in
theorem raw_code : Forcing.Definable rawTree := by
  intro β v p q
  unfold rawTree Test Node Stage Trial ReadOdd Matches Shift Entry Grant Response Auxiliary.Record Succ
  firstOrder

theorem gameTree_mem (m : ModelsZF M) (hk : K ∈ M) (hx : X ∈ M) (hu : U ∈ M)
    (hl : L ∈ M) (ht : T ∈ M) : treeZ (gameTree M K X U L T) ∈ M := by
  have j := markers_mem m hu
  let v := ![omegaZ,natZ 0,rounds .first,rounds .second,K,markers U,X,U,L,T]
  have e : treeZ (gameTree M K X U L T) =
      Tower.relation rawTree M v (Positions M K) (Positions M (markers U)) := by
    ext z
    constructor
    · intro h
      obtain ⟨⟨l,g⟩,rfl⟩ := mem_range.mp h
      exact relation_iff.mpr ⟨position m hk _,position m j _,_,natZ_in_omega _,node l,g⟩
    intro a
    obtain ⟨p,_,q,_,rfl,_,hi,⟨f,g⟩,t⟩ := (mem_sep.mp a).2
    obtain ⟨i,rfl⟩ := omegaZ_cases hi
    obtain ⟨l,il,rfl⟩ := posZ_onto (X := K) f
    obtain ⟨r,ir,rfl⟩ := posZ_onto (X := markers U) g
    have u := il.trans ir.symm
    rw [← nodeZ_zip u,mem_treeZ]
    change test M K X U L T (natZ (l.zip r).length)
      (posZ ((l.zip r).map Prod.fst)) (posZ ((l.zip r).map Prod.snd))
    rw [List.map_fst_zip u.le,List.map_snd_zip u.ge,List.length_zip,il,ir,min_self]
    exact t
  rw [e]
  exact relation_mem m raw_code (by
    intro i;fin_cases i;exact m.omega_mem;exact natZ_mem m _;exact rounds_mem m _;exact rounds_mem m _
    exact hk;exact j;exact hx;exact hu;exact hl;exact ht) (positions_in m hk) (positions_in m j)

end
end UniversalDet.ExteriorHigh.Flow
