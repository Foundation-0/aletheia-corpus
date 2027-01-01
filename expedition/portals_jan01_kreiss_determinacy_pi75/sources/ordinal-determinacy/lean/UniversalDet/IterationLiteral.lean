import UniversalDet.IterationChain

/-! Every ground countable descending play admits one literal lower
bound, including a play on an inverse or direct limit order. -/
namespace UniversalDet.Iteration.Frame
open ZFSet Forcing Search.Code
noncomputable section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {M H G F : Z}
    {C : Coding M T} {a : Alphabet C} {S : Stages.Series} {i j : Ord} {g : Set P}

variable {t : P} {u : ℕ → P} {worlds : Tower C}

theorem chain_active (A : T.Presentation)
    (top : ∀ i < T.endPt, T.read t i = ∅)
    (tail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅)
    (hg : g ∈ T.worlds) (ne : g.Nonempty) :
    T.active 0 (chainGuards t u) g = Set.range u := by
  obtain ⟨p,hp⟩ := ne
  have h := (A.filter g hg).up hp (A.proj_le (show (0 : Ord) ≤ T.endPt from bot_le) p)
  rw [zero_fix A top tail] at h
  ext q
  constructor
  · rintro ⟨_,k,_⟩
    exact k.2
  · exact fun z => ⟨t,⟨rfl,z⟩,(zero_fix A top tail t).symm ▸ h⟩

theorem literal_chain (A : T.Presentation) (m : ModelsZF M) (a : Alphabet C)
    (worlds : Tower C) (top : ∀ i < T.endPt, T.read t i = ∅)
    (tail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅)
    (short : ∀ h ∈ C.cuts, Ordinal.omega0 < h)
    (big : ∀ j, ∀ hj : j < T.endPt, ∀ g, ∀ hg : g ∈ T.worlds,
      Ordinal.omega0 < (worlds.atCut j hj g hg).row.κ) :
    LiteralClosed M C.poset a.relation := by
  intro f hf desc
  choose u code using fun n => C.range _ (f n).property
  have down : Antitone u := by
    apply antitone_nat_of_succ_le
    intro n
    apply (a.relates_code _ _).mp
    rw [code,code]
    exact desc n
  let v := T.merge 0 t (chainGuards t u)
  have nat := chain_native A m a top tail short hf code
  have base : ∀ s p, (s,p) ∈ chainGuards t u → T.proj 0 s ≤ T.proj 0 p := by
    intro s p _
    rw [zero_fix A top tail,zero_fix A top tail]
  have leg : T.legal T.endPt v := by
    apply merge_legal A (show (0 : Ord) ≤ T.endPt from bot_le) nat base
    · intro j _ hj g hg hr _ hit
      apply directed_agree A hj hg hit
      rw [chain_active A top tail hg ⟨_,hr⟩]
      rintro _ ⟨n,rfl⟩ _ ⟨k,rfl⟩
      exact ⟨_,⟨max n k,rfl⟩,down (le_max_left _ _),down (le_max_right _ _)⟩
    · intro j _ hj g hg hr _ sm
      let w := worlds.atCut j hj g hg
      apply w.row.biUnion _ _ _ sm
      rw [chain_active A top tail hg ⟨_,hr⟩]
      exact play_indexed w.row.model (domainsAt a A w.row.model w.extendsGround w.generic hj)
        (big j hj g hg) (w.extendsGround hf) code
  let q := T.stem T.endPt v
  refine ⟨_,a.contains q,?_⟩
  intro n
  have tag : (t,u n) ∈ chainGuards t u := ⟨rfl,n,rfl⟩
  have h : q ≤ T.proj 0 t := by
    have k := A.proj_le (show (0 : Ord) ≤ T.endPt from bot_le) q
    rwa [zero_fix A top tail q,← zero_fix A top tail t] at k
  have l := literal A bot_le le_rfl (nat _ le_rfl) leg tag (base _ _ tag)
    (show q ≤ T.stem T.endPt v from le_rfl) h
  rw [A.last] at l
  rw [← code n]
  exact (a.relates_code _ _).mpr l

theorem Staged.closed (d : Staged a S H) (e : Levels C S)
    (top : ∀ i < T.endPt, T.read t i = ∅) : LiteralClosed M C.poset a.relation := by
  apply literal_chain d.pres d.ctx.model a (d.tower e) top d.tail
  · intro h hh
    have pos : 0 < h := bot_lt_iff_ne_bot.mpr
      (Order.isSuccLimit_iff_of_orderBot.mp (C.direct _ hh).limit).1
    have ht := pos.trans_le (C.cutLe _ hh)
    obtain ⟨g,hg,_⟩ := d.pres.through t
    have gen := d.project ht (d.outer_gen hg)
    exact (e.level _ ht _ gen).infinite.trans (e.smaller _ hh _ pos)
  · intro j hj g hg
    exact (e.level _ hj _ (d.project hj (d.outer_gen hg))).infinite

end
end UniversalDet.Iteration.Frame
