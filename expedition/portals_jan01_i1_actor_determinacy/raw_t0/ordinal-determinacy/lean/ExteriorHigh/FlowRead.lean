import ExteriorHigh.FlowMap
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

variable {g : ℕ → Z}

def readAt : Forcing.Binary (Fin 2) := fun M v i y =>
  ∃ j ∈ v 0, Succ i j ∧ ∃ q ∈ M, pair j q ∈ v 1 ∧ pair i y ∈ q

theorem readAt_code : Forcing.Definable readAt := by
  intro β v i y
  unfold readAt Succ
  firstOrder

theorem read (m : ModelsZF M) (hk : K ∈ M) (h : seqZ g ∈ M)
    (p : ∀ i, IsFunc (natZ i) K (g i)) (u : ∀ i, g i ⊆ g (i+1)) :
    ∃ v : Play (Letter K), playZ v ∈ M ∧ ∀ n, posZ (prefixAt v n) = g n := by
  have e (i : ℕ) : ∃ y : Letter K, pair (natZ i) y.val ∈ g (i+1) := by
    obtain ⟨y,a,_⟩ := (p (i+1)).2 _ (natZ_lt.mpr (Nat.lt_succ_self i))
    exact ⟨⟨y,(pair_mem_prod.mp ((p _).1 a)).2⟩,a⟩
  choose v hv using e
  refine ⟨v,?_,?_⟩
  · have eq : playZ v = Tower.relation readAt M ![omegaZ,seqZ g] omegaZ K := by
      ext z
      constructor
      · intro k
        obtain ⟨i,rfl⟩ := mem_range.mp k
        have a := (seqZ_apply g (i+1) _).mpr rfl
        exact relation_iff.mpr ⟨natZ_in_omega i,(v i).property,_,natZ_in_omega (i+1),
          (succ_iff _ _).mpr rfl,_,snd_in m.trans (m.trans _ h a),a,hv i⟩
      intro k
      obtain ⟨i,l,y,_,rfl,j,_,a,q,_,b,t⟩ := (mem_sep.mp k).2
      obtain ⟨i,rfl⟩ := omegaZ_cases l
      obtain rfl := (succ_iff _ _).mp a
      obtain rfl := (seqZ_apply g _ _).mp b
      exact (at_nat v i).mpr (isFunc_unique (p _) (hv i) t)
    rw [eq]
    exact relation_mem m readAt_code (by intro i; fin_cases i; exact m.omega_mem; exact h)
      m.omega_mem hk
  intro n
  apply Match.agree (Match.history _ _) (p n) (isFunc_iff.mp (p n)).2.1 _ (fun _ i => i)
  intro z hz
  obtain ⟨i,hi,rfl⟩ := (Match.history_mem v n z).mp hz
  clear hz
  induction n,hi using Nat.le_induction with
  | base => exact hv i
  | succ j _ a => exact u j a

def allowed : Forcing.Binary (Fin 3) := fun M v p q =>
  ∃ i ∈ v 0, ∃ j ∈ v 0, Succ i j ∧ IsFunc i (v 1) p ∧ IsFunc j (v 1) q ∧
    (∀ z ∈ p, z ∈ q) ∧ ∃ B ∈ M, pair j B ∈ v 2 ∧ q ∈ B

theorem allowed_code : Forcing.Definable allowed := by
  intro β v i y
  unfold allowed Succ
  firstOrder

theorem length_unique {p K i j : Z} (a : IsFunc i K p) (b : IsFunc j K p) : i = j := by
  ext z
  constructor
  · intro hz
    obtain ⟨_,x,_⟩ := a.2 _ hz
    exact (pair_mem_prod.mp (b.1 x)).1
  intro hz
  obtain ⟨_,x,_⟩ := b.2 _ hz
  exact (pair_mem_prod.mp (a.1 x)).1

def Fails (M K : Z) (g : ℕ → Z) :=
  ¬ ∃ v : Play (Letter K), playZ v ∈ M ∧ ∀ n, posZ (prefixAt v n) ∈ g n

theorem certificate (m : ModelsZFC M) (hk : K ∈ M) (h : seqZ g ∈ M)
    (z : posZ ([] : List (Letter K)) ∈ g 0) (fail : Fails M K g) :
    ∃ F ∈ M, Section.Certificate M (Positions M K)
      (Tower.relation allowed M ![omegaZ,K,seqZ g] (Positions M K) (Positions M K))
      (posZ ([] : List (Letter K))) F := by
  have y := positions_in m.1 hk
  have t := relation_mem m.1 allowed_code (v := ![omegaZ,K,seqZ g])
    (by intro i; fin_cases i; exact m.1.omega_mem; exact hk; exact h) y y
  apply (Section.rank_or_play m y t (position m.1 hk [])).resolve_right
  rintro ⟨a,w,e,f⟩
  have p (i : ℕ) : IsFunc (natZ i) K (a i).val ∧ (a i).val ∈ g i := by
    induction i with
    | zero => rw [e]; exact ⟨posZ_isFunc [],z⟩
    | succ i ih =>
      obtain ⟨_,_,_,_,j,_,s,b,c,_,q,_,d,l⟩ := relation_iff.mp (f i)
      obtain rfl := length_unique ih.1 b
      obtain rfl := (succ_iff _ _).mp s
      obtain rfl := (seqZ_apply g _ _).mp d
      exact ⟨c,l⟩
  obtain ⟨v,vm,eq⟩ := read (g := fun n => (a n).val) m.1 hk w (fun i => (p i).1) (by
    intro i
    obtain ⟨_,_,_,_,_,_,_,_,_,s,_⟩ := relation_iff.mp (f i)
    exact fun _ l => s _ l)
  exact fail ⟨v,vm,fun n => (eq n).symm ▸ (p n).2⟩

end
end UniversalDet.ExteriorHigh.Flow
