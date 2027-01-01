import Boundary.Square
import Comparison.Uncollapsed

/-!
The actual quotient of internal unary functions. The equality and
membership tests are the original almost-everywhere relations.
Extensionality is proved here only under ChoiceIn W.
-/
namespace UniversalDet.Expanded.Collapse
noncomputable section
open ZFSet TA Boundary
variable {W I V A B f g K L : Z}

def classes (v : OrdNormal W I V) : Setoid (Unary W) where
  r a b := AE V (fun i => a i = b i)
  iseqv := ⟨fun _ => .of_all v.toIsMeasure (fun _ _ => rfl),
    fun t => t.mono v.toIsMeasure (fun _ _ h => h.symm),
    fun t u => (t.and v.toIsMeasure u).mono v.toIsMeasure (fun _ _ h => h.1.trans h.2)⟩

abbrev Point (v : OrdNormal W I V) := Quotient (classes v)

def pt (v : OrdNormal W I V) (a : Unary W) : Point v := Quotient.mk (classes v) a

def below (v : OrdNormal W I V) : Point v → Point v → Prop :=
  Quotient.lift₂ (fun a b : Unary W => AE V (fun i => a i ∈ b i)) (by
    intro a b c d h k
    change AE V (fun i => a i = c i) at h
    change AE V (fun i => b i = d i) at k
    apply propext
    apply AE.by_agreement v.toIsMeasure
    exact (h.and v.toIsMeasure k).mono v.toIsMeasure fun i _ e => by rw [e.1,e.2])

theorem point_eq (v : OrdNormal W I V) (a b : Unary W) :
    pt v a = pt v b ↔ AE V (fun i => a i = b i) :=
  ⟨Quotient.exact,fun h => @Quotient.sound _ (classes v) _ _ h⟩

theorem point_mem (v : OrdNormal W I V) (a b : Unary W) :
    below v (pt v a) (pt v b) ↔ AE V (fun i => a i ∈ b i) := Iff.rfl

/-- Internal choice provides a representative separating two points when
one fails to be included in the other almost everywhere. -/
theorem inclusion (w : ModelsZFC W) (v : OrdNormal W I V) (a b : Unary W)
    (h : ∀ p, below v p (pt v a) → below v p (pt v b)) :
    AE V (fun i => ∀ x ∈ a i, x ∈ b i) := by
  have m := w.1
  have u := v.toIsMeasure
  have ha := a.code
  have hb := b.code
  by_contra d
  obtain ⟨S,s,k⟩ := AE.other d m u (by model)
  let F := fun i => a i \ b i
  have f : Fn W F := by unfold F; model
  have hs := im_mem m (u.parts s).1 f
  have ne : ∀ X ∈ im S F, ZFSet.Nonempty X := by
    intro X t
    obtain ⟨i,hi,rfl⟩ := im_iff.mp t
    by_contra e
    apply k _ hi
    exact fun x r => Classical.byContradiction fun z => e ⟨x,mem_sdiff.mpr ⟨r,z⟩⟩
  obtain ⟨c,hc,fn,pick⟩ := w.2 _ hs ne
  let y : Unary W := ⟨fun i => ev c (F i),by model⟩
  have picks : AE V (fun i => y i ∈ a i ∧ y i ∉ b i) := by
    refine ⟨_,s,fun i hi => ?_⟩
    have q : F i ∈ im S F := im_iff.mpr ⟨_,hi,rfl⟩
    exact mem_sdiff.mp (pick _ q _ (entry fn q))
  have bad := h (pt v y) ((point_mem v y a).mpr (picks.mono u fun _ _ t => t.1))
  exact ((point_mem v y b).mp bad).not_both u (picks.mono u fun _ _ t => t.2)

theorem extensional (w : ModelsZFC W) (v : OrdNormal W I V) {p q : Point v}
    (h : ∀ r, below v r p ↔ below v r q) : p = q := by
  obtain ⟨a,rfl⟩ := Quotient.mk_surjective p
  obtain ⟨b,rfl⟩ := Quotient.mk_surjective q
  have e := inclusion w v a b (fun r => (h r).mp)
  have d := inclusion w v b a (fun r => (h r).mpr)
  apply (point_eq v a b).mpr
  exact (e.and v.toIsMeasure d).mono v.toIsMeasure fun _ _ t =>
    ZFSet.ext fun x => ⟨t.1 x,t.2 x⟩

/-- Every regressive internal representative agrees with a constant. -/
theorem pressing (m : ModelsZF W) (v : OrdNormal W I V)
    (a : Unary W) (h : AE V (fun i => a i ∈ i)) :
    ∃ x ∈ I, AE V (fun i => a i = x) := by
  have u := v.toIsMeasure
  have hi := dom u
  have ha := a.code
  by_contra! d
  let F := fun x => I.sep fun i => ¬ a i = x
  have f : Fn W F := by unfold F; model
  have hits (x) (hx : x ∈ I) : F x ∈ V := by
    have k := m.trans _ hi hx
    exact (AE.other (d x hx) m u (by model)).to_sep u (f.val k)
  have dg := v.diagonal _ (graph_mem m hi f) (graph_fn hits)
  obtain ⟨i,_,r,e⟩ := (h.and u (AE.of_sep dg)).get u
  obtain ⟨A,_,s,l⟩ := e _ r
  have eq : F (a i) = A := (pair_graphOn.mp s).2.symm
  rw [← eq] at l
  exact (mem_sep.mp l).2 rfl

end
end UniversalDet.Expanded.Collapse
