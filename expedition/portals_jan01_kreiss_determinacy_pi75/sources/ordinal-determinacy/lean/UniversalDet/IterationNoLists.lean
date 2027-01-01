import UniversalDet.IterationUniform
import UniversalDet.CollectNames
import UniversalDet.IterationValClosed
import UniversalDet.Approximation

/-! No short lists of ground objects and no subsets of an internally
short ground set. Separation builds a simultaneous decision table using
the forcing relation for individual entries. -/
namespace UniversalDet.Iteration
open ZFSet Forcing Search.Code
noncomputable section
variable {M P R B T G I t z X Y f F : Z} {τ : Ord}

def asks (subset : Bool) : Form (Fin 3) :=
  if subset then .mem 1 2 else .link 0 1 2

def Positive (M P R t z p i y : Z) (φ : Form (Fin 3)) : Prop :=
  ∃ a ∈ M, ∃ b ∈ M, Trace Collects M t i a ∧ Trace Collects M t y b ∧
    forces M P R p φ ![a,b,z]

theorem positive_code {α : Type} (p r t z q i y : α) (φ : Form (Fin 3)) :
    Expressible (fun W v => Positive W (v p) (v r) (v t) (v z) (v q) (v i) (v y) φ) := by
  unfold Positive
  apply Expressible.bound
  apply Expressible.bound
  apply Expressible.conj
  · apply trace_code collects_code
  apply Expressible.conj
  · apply trace_code collects_code
  let k := fun j : α => some (some j)
  have h := forces_code φ (k p) (k r) (k q) ![some none,none,k z]
  have eq (v : Option (Option α) → Z) :
      v ∘ ![some none,none,k z] = ![v (some none),v none,v (k z)] := by
    funext j
    fin_cases j <;> rfl
  simp only [eq] at h
  exact h

theorem positive_iff (m : ModelsZF M) (ht : t ∈ M) {i y q : Z}
    (hi : i ∈ M) (hy : y ∈ M) (φ : Form (Fin 3)) :
    Positive M P R t z q i y φ ↔ forces M P R q φ ![check t i,check t y,z] := by
  constructor
  · rintro ⟨a,ha,b,hb,f,g,h⟩
    rwa [(check_iff m ht hi ha).mp f,(check_iff m ht hy hb).mp g] at h
  · intro h
    have ha := check_mem m ht hi
    have hb := check_mem m ht hy
    exact ⟨_,ha,_,hb,(check_iff m ht hi ha).mpr rfl,(check_iff m ht hy hb).mpr rfl,h⟩

def Guard (subset : Bool) (f i y : Z) := subset = false ∨ pair i y ∈ f

def assertions (subset : Bool) (M P R I B t z f : Z) :=
  filterPairs (prod (prod I B) P) fun e q =>
    ∃ i ∈ I, ∃ y ∈ B, e = pair i y ∧ Guard subset f i y ∧ Positive M P R t z q i y (asks subset)

theorem assertions_mem (b : Base M P R) (hi : I ∈ M) (hb : B ∈ M)
    (ht : t ∈ M) (hz : z ∈ M) (hf : f ∈ M) (subset : Bool) :
    assertions subset M P R I B t z f ∈ M := by
  let v := ![P,R,I,B,t,z,f]
  have hv : InModel M v := by
    intro j
    fin_cases j
    · exact b.order.conditions
    · exact b.order.order
    · exact hi
    · exact hb
    · exact ht
    · exact hz
    · exact hf
  let k := fun j : Fin 7 => some (some (some j))
  have e : Expressible (fun W (u : Option (Option (Option (Fin 7))) → Z) =>
      ∃ i ∈ u (k 2), ∃ y ∈ u (k 3), u (some none) = pair i y ∧ Guard subset (u (k 6)) i y ∧
        Positive W (u (k 0)) (u (k 1)) (u (k 4)) (u (k 5)) (u none) i y (asks subset)) := by
    apply Expressible.bounded
    apply Expressible.bounded
    apply Expressible.conj
    · apply Expressible.ordered
    apply Expressible.conj
    · cases subset
      · have h := Expressible.eq (none : Option (Option (Option (Option (Option (Fin 7)))))) none
        obtain ⟨φ,hφ⟩ := h
        exact ⟨φ,fun W m S w hw => (hφ W m S w hw).trans
          ⟨fun _ => .inl rfl,fun _ => rfl⟩⟩
      · simp only [Guard,Bool.true_eq_false,false_or]
        apply Expressible.link
    · apply positive_code
  obtain ⟨φ,hφ⟩ := e
  have bound := b.model.product (b.model.product hi hb) b.order.conditions
  apply b.model.filter bound _ v hv φ
  intro s hs q hq u hu
  apply hφ M b.model.trans _ (bindVar q (bindVar s (bindVar u v)))
  rintro (_|_|_|j)
  · exact hq
  · exact hs
  · exact b.model.trans _ bound hu
  · exact hv j

theorem presents_iff (m : ModelsZF M) (ht : t ∈ M) (hi : I ∈ M) (hb : B ∈ M)
    {i y q : Z} (hI : i ∈ I) (hy : y ∈ B) (hq : q ∈ P) (subset : Bool) :
    Presents (assertions subset M P R I B t z f) i y q ↔
      Guard subset f i y ∧ forces M P R q (asks subset) ![check t i,check t y,z] := by
  rw [Presents,assertions,pair_filterPairs,← positive_iff m ht (m.trans _ hi hI) (m.trans _ hb hy)]
  constructor
  · rintro ⟨_,a,_,b,_,e,h⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact h
  · exact fun h => ⟨pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨hI,hy⟩,hq⟩,i,hI,y,hy,rfl,h⟩

theorem assertions_truth (b : Base M P R) (g : Generic M P R G) (ht : t ∈ G)
    (hi : I ∈ M) (hb : B ∈ M) (hz : z ∈ M) {i y : Z} (hI : i ∈ I) (hy : y ∈ B)
    (subset : Bool) :
    (∃ p ∈ G, Presents (assertions subset M P R I B t z f) i y p) ↔
      Guard subset f i y ∧ (if subset then y ∈ val G z else pair i y ∈ val G z) := by
  have hm := b.point (g.cond _ ht)
  let v := ![check t i,check t y,z]
  have hv : InModel M v := by
    intro j
    fin_cases j
    · exact check_mem b.model hm (b.model.trans _ hi hI)
    · exact check_mem b.model hm (b.model.trans _ hb hy)
    · exact hz
  have hz' := (eval_extension M G _).mpr ⟨_,hz,rfl⟩
  have test : Holds (extension M G) (asks subset) (val G ∘ v) ↔
      (if subset then y ∈ val G z else pair i y ∈ val G z) := by
    have he : val G ∘ v = ![i,y,val G z] := by
      funext j
      fin_cases j
      · exact val_check ht i
      · exact val_check ht y
      · rfl
    rw [he]
    cases subset
    · exact Form.sat_link (b.transitive G) _ _ 0 1 2 hz'
    · exact Iff.rfl
  rw [← test,b.truth g _ _ hv]
  constructor
  · rintro ⟨p,hp,h⟩
    obtain ⟨w,k⟩ := (presents_iff b.model hm hi hb hI hy (g.cond _ hp) subset).mp h
    exact ⟨w,p,hp,k⟩
  · rintro ⟨w,p,hp,k⟩
    exact ⟨p,hp,(presents_iff b.model hm hi hb hI hy (g.cond _ hp) subset).mpr ⟨w,k⟩⟩

theorem capture_graph (b : Base M P R) (hi : τ.toZFSet ∈ M) (hb : B ∈ M)
    (dc : HistoryDC M τ) (closed : OrdinalClosed M P R τ) (gen : Generic M P R G)
    (hz : z ∈ M) (hf : f ∈ M) (subset : Bool)
    (uniq : ∀ i ∈ τ.toZFSet, ∀ y ∈ B, ∀ u ∈ B,
      Guard subset f i y → Guard subset f i u →
      (if subset then y ∈ val G z else pair i y ∈ val G z) →
      (if subset then u ∈ val G z else pair i u ∈ val G z) → y = u) :
    ∃ L ∈ M, L ⊆ prod τ.toZFSet B ∧ ∀ i ∈ τ.toZFSet, ∀ y ∈ B,
      pair i y ∈ L ↔ Guard subset f i y ∧
        (if subset then y ∈ val G z else pair i y ∈ val G z) := by
  obtain ⟨t,ht⟩ := gen.nonempty
  have hm := b.point (gen.cond _ ht)
  have test := fun i h y hy => assertions_truth (f := f) b gen ht hi hb hz (i := i) (y := y) h hy subset
  have table := assertions_mem b hi hb hm hz hf subset
  have mono : ∀ i ∈ τ.toZFSet, ∀ y ∈ B, ∀ p q, relates R q p →
      Presents (assertions subset M P R τ.toZFSet B t z f) i y p →
      Presents (assertions subset M P R τ.toZFSet B t z f) i y q := by
    intro i hI y hy p q l h
    obtain ⟨h₁,h₂⟩ := (presents_iff b.model hm hi hb hI hy (b.right l) subset).mp h
    exact (presents_iff b.model hm hi hb hI hy (b.left l) subset).mpr ⟨h₁,b.monotone l h₂⟩
  obtain ⟨L,hL,sub,e⟩ := uniform b hi hb dc closed gen table mono (by
    intro i hI y hy u hu h h'
    obtain ⟨k,l⟩ := (test i hI y hy).mp h
    obtain ⟨k',l'⟩ := (test i hI u hu).mp h'
    exact uniq i hI y hy u hu k k' l l')
  exact ⟨L,hL,sub,fun i hI y hy => (e i hI y hy).trans (test i hI y hy)⟩

theorem no_lists_bounded (b : Base M P R) (hi : τ.toZFSet ∈ M) (hb : B ∈ M)
    (dc : HistoryDC M τ) (closed : OrdinalClosed M P R τ) (gen : Generic M P R G)
    (hF : F ∈ extension M G) (f : IsFunc τ.toZFSet B F) : F ∈ M := by
  obtain ⟨z,hz,rfl⟩ := (eval_extension _ _ _).mp hF
  obtain ⟨L,hL,sub,hit⟩ := capture_graph b hi hb dc closed gen hz b.model.empty false
    (fun _ _ _ _ _ _ _ _ h h' => isFunc_unique f h h')
  have eq : L = val G z := by
    ext r
    by_cases hr : r ∈ prod τ.toZFSet B
    · obtain ⟨i,hI,y,hy,rfl⟩ := mem_prod.mp hr
      exact (hit i hI y hy).trans ⟨And.right,fun h => ⟨.inl rfl,h⟩⟩
    · exact iff_of_false (fun h => hr (sub h)) (fun h => hr (f.1 h))
  rwa [← eq]

/-- The bound on the old values is recovered from the rank of a
name. The entries need not be ordinal values. -/
theorem no_lists (b : Base M P R) (hi : τ.toZFSet ∈ M)
    (dc : HistoryDC M τ) (closed : OrdinalClosed M P R τ) (gen : Generic M P R G)
    (hF : F ∈ extension M G) (f : IsFunc τ.toZFSet M F) : F ∈ M := by
  obtain ⟨z,hz,rfl⟩ := (eval_extension _ _ _).mp hF
  apply no_lists_bounded b hi (b.model.rank_mem (b.model.rankOrdinal hz)) dc closed gen hF
  refine ⟨?_,f.2⟩
  intro t ht
  obtain ⟨i,hI,y,hy,rfl⟩ := mem_prod.mp (f.1 ht)
  have h := rank_lt_of_mem (show y ∈ ({i,y} : Z) from mem_pair.mpr (.inr rfl))
  have h' := rank_lt_of_mem (show ({i,y} : Z) ∈ pair i y by simp [pair])
  exact pair_mem_prod.mpr ⟨hI,rankIn_iff.mpr
    ⟨hy,((h.trans h').trans (rank_lt_of_mem ht)).trans_le (val_rank G z)⟩⟩

theorem no_subsets (b : Base M P R) (hi : τ.toZFSet ∈ M) (hb : B ∈ M)
    (dc : HistoryDC M τ) (closed : OrdinalClosed M P R τ) (gen : Generic M P R G)
    (hf : f ∈ M) (surj : Approx.Surjects τ.toZFSet B f)
    (hX : X ∈ extension M G) (sub : X ⊆ B) : X ∈ M := by
  obtain ⟨z,hz,rfl⟩ := (eval_extension _ _ _).mp hX
  obtain ⟨L,hL,_,hit⟩ := capture_graph b hi hb dc closed gen hz hf true
    (fun _ _ _ _ _ _ h h' _ _ => isFunc_unique surj.1
      (h.resolve_left (by decide)) (h'.resolve_left (by decide)))
  have e : Expressible (fun _ (r : Option (Fin 2) → Z) =>
      ∃ i ∈ r (some 0), pair i (r none) ∈ r (some 1)) := by firstOrder
  let v := ![τ.toZFSet,L]
  have hv : InModel M v := by intro j; fin_cases j; exact hi; exact hL
  have eq : val G z = B.sep (fun x => ∃ i ∈ τ.toZFSet, pair i x ∈ L) := by
    ext y
    rw [mem_sep]
    constructor
    · intro hy
      obtain ⟨i,hI,hiy⟩ := surj.2 _ (sub hy)
      exact ⟨sub hy,i,hI,(hit i hI y (sub hy)).mpr ⟨.inr hiy,hy⟩⟩
    · rintro ⟨hy,i,hI,hiy⟩
      exact ((hit i hI y hy).mp hiy).2
  rw [eq]
  exact e.sep b.model hb v hv

end
end UniversalDet.Iteration
