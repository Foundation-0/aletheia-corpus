import UniversalDet.IterationLevel

/-! The limit ordinal is chosen by one ground formula. The table
of previous ordinals need only bound their ranks, with no assumption
of continuity of the level sequence. -/
namespace UniversalDet.Iteration.Frame
open ZFSet Forcing Order
noncomputable section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D E G B : Z}
    {C : Coding D T} {σ δ : Ord} {a : Alphabet C} {worlds : Tower C}
    {t : P} {γ : Ord → Ord}

theorem previous_sup {j : Ord} (d : ModelsZF D) (pos : 0 < j) (hb : B ∈ D)
    (cover : ∀ i < j, (γ i).toZFSet ∈ B) :
    ∃ σ, IsLUB (γ '' Set.Iio j) σ ∧ σ.toZFSet ∈ D := by
  have bound : B.rank ∈ upperBounds (γ '' Set.Iio j) := by
    rintro _ ⟨i,hi,rfl⟩
    exact ((Ordinal.rank_toZFSet _).symm.trans_lt (rank_lt_of_mem (cover i hi))).le
  have ne : (γ '' Set.Iio j).Nonempty := ⟨_,Set.mem_image_of_mem γ (show 0 ∈ Set.Iio j from pos)⟩
  have sup := isLUB_csSup ne (show BddAbove (γ '' Set.Iio j) from ⟨_,bound⟩)
  refine ⟨_,sup,?_⟩
  rcases (sup.2 bound).eq_or_lt with eq|lt
  · rw [eq]
    exact d.rankOrdinal hb
  · exact d.trans _ (d.rankOrdinal hb) (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)

theorem previous_sup_of_graph {j : Ord} (d : ModelsZF D) (pos : 0 < j) (hb : B ∈ D)
    (table : ∀ i < j, pair i.toZFSet (γ i).toZFSet ∈ B) :
    ∃ σ, IsLUB (γ '' Set.Iio j) σ ∧ σ.toZFSet ∈ D := by
  apply previous_sup d pos (d.union _ (d.union _ hb))
  intro i hi
  exact mem_sUnion_of_mem (show (γ i).toZFSet ∈ ({i.toZFSet,(γ i).toZFSet} : Z) by simp)
    (mem_sUnion_of_mem (show ({i.toZFSet,(γ i).toZFSet} : Z) ∈ pair i.toZFSet (γ i).toZFSet by
      simp [pair]) (table i hi))

theorem Earlier.sup_bounds (early : Earlier a worlds γ G) (d : ModelsZF D)
    (w : Realized E a worlds) (hg : Alphabet.fromWorld (C := C) G ∈ T.worlds)
    (pos : 0 < T.endPt) (sup : IsLUB (γ '' Set.Iio T.endPt) σ) :
    Ordinal.omega0 < σ ∧ IsSuccLimit σ := by
  have big := (early.level _ pos).infinite.trans_le (sup.1 (Set.mem_image_of_mem γ (show 0 ∈ Set.Iio T.endPt from pos)))
  refine ⟨big,?_⟩
  rw [isSuccLimit_iff_of_orderBot,isSuccPrelimit_iff_forall_lt_nonempty_Ioo]
  refine ⟨(bot_le.trans_lt big).ne',?_⟩
  intro i hi
  have h : ∃ j < T.endPt, i < γ j := by
    by_contra! no
    exact hi.not_ge (sup.2 (by rintro _ ⟨j,hj,rfl⟩; exact no j hj))
  obtain ⟨j,hj,lt⟩ := h
  have k := early.level j hj
  have m := (prefixBase d a hj).zf (initial_generic w hj hg)
  exact ⟨_,lt_succ i,((k.cardinal.limit m k.infinite.le).succ_lt lt).trans_le
    (sup.1 (Set.mem_image_of_mem γ hj))⟩

theorem limit_choice (A : T.Presentation) (d : ModelsZF D) (w : Realized E a worlds)
    (tokens : Tokens a worlds) (early : Earlier a worlds γ G)
    (top : ∀ i < T.endPt, T.read t i = ∅)
    (tail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅)
    (gen : GenericOver a D G) (hg : Alphabet.fromWorld (C := C) G ∈ T.worlds)
    (pos : 0 < T.endPt) (sup : IsLUB (γ '' Set.Iio T.endPt) σ) (hs : σ.toZFSet ∈ D) :
    ∃! K, K ∈ D ∧ Rows.Decision D C.poset a.relation (C.code t) σ.toZFSet K := by
  obtain ⟨big,lim⟩ := early.sup_bounds d w hg pos sup
  exact Rows.decision_exists ⟨d,a.groundOrder d⟩ (groundTop A a top)
    (homogeneous_at_end A d w tokens early top tail) gen hs big lim
    (limit_dc A d w tokens gen hg early sup)

theorem limit_level_at (A : T.Presentation) (d : ModelsZF D) (w : Realized E a worlds)
    (tokens : Tokens a worlds) (early : Earlier a worlds γ G)
    (top : ∀ i < T.endPt, T.read t i = ∅)
    (tail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅)
    (gen : GenericOver a D G) (hg : Alphabet.fromWorld (C := C) G ∈ T.worlds)
    (pos : 0 < T.endPt) (sup : IsLUB (γ '' Set.Iio T.endPt) σ)
    (hs : σ.toZFSet ∈ D) (hd : δ.toZFSet ∈ D)
    (decision : Rows.Decision D C.poset a.relation (C.code t) σ.toZFSet δ.toZFSet) :
    σ ≤ δ ∧ Rows.Level (extension D G) δ := by
  obtain ⟨big,lim⟩ := early.sup_bounds d w hg pos sup
  exact Rows.decision_level ⟨d,a.groundOrder d⟩ (groundTop A a top)
    (homogeneous_at_end A d w tokens early top tail) gen hs hd decision big lim
    (limit_dc A d w tokens gen hg early sup)

theorem advances (A : T.Presentation) (d : ModelsZF D) (w : Realized E a worlds)
    (tokens : Tokens a worlds) (early : Earlier a worlds γ G)
    (top : ∀ i < T.endPt, T.read t i = ∅)
    (tail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅)
    (cnt : (D : Set Z).Countable) (hg : Alphabet.fromWorld (C := C) G ∈ T.worlds)
    (choices : ∀ i, i+1 < T.endPt →
      Seed.Chosen D (a.earlier i) (prefixOrd a i) (C.code t) (γ i).toZFSet (γ (i+1)).toZFSet) :
    ∀ i, i+1 < T.endPt → γ i < γ (i+1) := by
  intro i hi
  exact (chosen_at_prefix A d w tokens early top tail cnt hg ((lt_succ i).trans hi)
    (early.inside _ hi) (choices i hi)).1

theorem direct_at (A : T.Presentation) (d : ModelsZF D) (w : Realized E a worlds)
    (tokens : Tokens a worlds) (early : Earlier a worlds γ G)
    (top : ∀ i < T.endPt, T.read t i = ∅)
    (tail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅)
    (cnt : (D : Set Z).Countable) (gen : GenericOver a D G)
    (hg : Alphabet.fromWorld (C := C) G ∈ T.worlds)
    (choices : ∀ i, i+1 < T.endPt →
      Seed.Chosen D (a.earlier i) (prefixOrd a i) (C.code t) (γ i).toZFSet (γ (i+1)).toZFSet)
    (rules : ColumnRules a γ G) (direct : T.endPt ∈ C.cuts) :
    Limit.Columns D G T.endPt ∧ Limit.LocalSubsets D G T.endPt :=
  direct_inputs A d w tokens gen hg early tail (advances A d w tokens early top tail cnt hg choices)
    rules direct

end
end UniversalDet.Iteration.Frame
