import ExteriorHigh.GameReply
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

theorem in_collapse (m : ModelsZFC M) (sc : SupercompactIn M η)
    (col : Collapsed M η E) (h : K ∈ rankIn M η) (d : ModelsZF K) (hl : L ∈ M)
    (tot : ∀ p ∈ Positions M K, ∃ v ∈ K, pair p v ∈ L) :
    ∃ s : Strategy (Letter K), strategyZ s ∈ E ∧
      ∀ x, Follows .first s x → (∀ i, Chose L x i) ∧
        (Function.Injective (left x) → Machine.Fair M L (state m.1 (Preserve.low h) x) (left x)) := by
  have hk := Preserve.low h
  have o := Magidor.cut m.1 sc
  obtain ⟨_,hf,c⟩ := Magidor.onto_subset m sc hk (fun _ i => o.trans _ h i) ⟨_,d.empty⟩
  obtain ⟨f,rfl,surj⟩ := Machine.as_letters c
  obtain ⟨u,k,j,b⟩ := Schedule.enumeration m.1 sc.2.1.1 hk
    ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr sc.1⟩ hf surj col
  obtain ⟨e,l⟩ := Machine.least_exists (B := Positions M K) (L := L) u j (by
    intro p;obtain ⟨v,i,t⟩ := tot _ p.property;exact ⟨⟨v,i⟩,t⟩)
  obtain ⟨s,i,p⟩ := prompt m.1 hk col.1.1 col.2.1 hl k l
  refine ⟨s,i,fun x a => ⟨?_,?_⟩⟩
  · intro n;unfold Chose;rw [p _ a]
    exact (l (state m.1 hk x n)).1
  rw [p _ a]
  exact Machine.fair_of_least b l _

theorem pull_game (m : ModelsZFC M) (unb : UnboundedSupercompacts M)
    (sc : SupercompactIn M η) (col : Collapsed M η E) (h : K ∈ rankIn M η)
    (ne : K.Nonempty) (u : U ∈ M) {t : tree (Letter K × Letter U)}
    (i : treeZ t ∈ M) (w : (worldGames E K).Can .first (Projects t (Tracks E _))) :
    (worldGames M K).Can .first (Projects t (Tracks M _)) := by
  have k := Preserve.low h
  rcases Race.dichotomy m unb sc col h ne u (delay_mem m.1 k u i) with a|a
  · obtain ⟨z,l⟩ := ne
    exact reverse_hit m.1 k u ⟨z,l⟩ a
  obtain ⟨s,j,p⟩ := w
  have d := col.1.1
  have l := col.2.1
  obtain ⟨t',b,q⟩ := reverse_avoid d (l k) (l u) a
  have hx := Match.internal d (l k) j b
  exact False.elim (q _ hx (against_second _ _) (p _ hx (against_first _ _)))

abbrev top (M K : Z) (t : tree (Letter X × Letter V)) :=
  upper M K (nodes t) (edgesOf M t) root

variable {t : PairTrees (Letter X) (Letter U) (Letter V)}

theorem game_win (m : ModelsZFC M) (unb : UnboundedSupercompacts M)
    (sc : SupercompactIn M δ) (big : SupercompactIn M η)
    (col : Collapsed M η E) (h : rankIn M δ ∈ rankIn M η)
    (hx : X ∈ rankIn M δ) (ne : X.Nonempty) (ha : a ∈ rankIn M δ)
    (hu : U ∈ M) (hv : V ∈ M) (ht : TreePairIn M t)
    (c : t.Covers (Tracks E X) (Tracks E U) (Tracks E V)) :
    (worldGames M (rankIn M δ)).Can .first (Projects (gameTree M (rankIn M δ) X U
      (guarded M (rankIn M δ) X (top M (rankIn M δ) t.negative) a) (treeZ t.positive)) (Tracks M _)) := by
  have k := Preserve.low h
  have d := Magidor.cut m.1 sc
  have x := Preserve.low hx
  obtain ⟨_,r⟩ := tree_system m.1 k d x hv ht.2
  have l := r.up (root_in t.negative)
  obtain ⟨_,g⟩ := game m unb sc hx ne l sep_subset
  have b := guarded_mem m.1 d k x l (Preserve.low ha)
  apply pull_game m unb big col h ⟨_,d.empty⟩ (markers_mem m.1 hu) (gameTree_mem m.1 k x hu b ht.1)
  obtain ⟨s,i,w⟩ := in_collapse m big col h d b
    (fun _ p => guarded_total m.1 unb sc hx l sep_subset ha p)
  refine ⟨s,i,?_⟩
  intro y j p
  obtain ⟨z,f⟩ := w _ p
  have e := col.1.1
  have lo := col.2.1
  by_cases q : ∀ i, Good (rankIn M δ) X y i
  · obtain ⟨a',w',u,v⟩ := valid g m.1 k z q
    have n := reported_mem e (lo k) (lo x) j u
    exact projects_good m.1 k x hu e lo z u ((c a' n).mpr
      (limited m unb sc hv ht.2 g v (fun n => ((guarded_iff m.1 k).mp (z n)).2) f))
  obtain ⟨n,bad⟩ := not_forall.mp q
  exact projects_bad m.1 k hu e lo z n bad

end
end UniversalDet.ExteriorHigh.Flow
