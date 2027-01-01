import UniversalDet.FixedMeet

/-!
# A ground answer for every ordinal-set test

Choose a bounded second prefix containing the second probe and then a
larger prefix containing a witness for joint agreement. A single name
over D computes the second test. The first probe is never pulled back
to a bounded name.
-/
namespace UniversalDet.Fixed
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration
variable {M D P R q t U V A B C E F L w z a X Y : Z}

variable {s : Presentation} {G H S : Z} {δ : Ord}

theorem bounded (c : Joint s U D P R G H) (i : Index s D P R)
    (ha : A ∈ i.stage H G) (hb : B ∈ extension D H) :
    ∃ j : Index s D P R, A ∈ j.stage G H ∧ B ∈ extension D (H ∩ j.A) := by
  obtain ⟨e,L',T,u,r,mem⟩ := bounded_name c.right c.swap.cuts hb
  let l : Index s D P R := ⟨e,L',T,u,r⟩
  obtain ⟨j,le,h⟩ := c.swap.cross i l ha
  refine ⟨j,h,?_⟩
  have d := c.left.union.model
  have b : Base D j.A j.S := ⟨d,j.cut.base⟩
  have gen := c.right.prefix_generic j.cut
  have m := b.zf gen
  have sub := b.ground gen
  have old : H ∩ l.A ∈ extension D (H ∩ j.A) := by
    rw [← c.prior l le]
    exact m.intersection (b.generic_mem gen) (sub r.base.conditions)
  obtain ⟨n,hn,rfl⟩ := (eval_extension _ _ _).mp mem
  exact val_mem m old (sub hn)

theorem extract (c : Joint s U D P R G H) (high : Companion.Abundant (extension D G))
    (i : Index s D P R) (hi : Companion.Abundant (i.stage H G))
    {f g : Probe D Y δ} (hy : Y ∈ D) (hs : S ∈ D)
    (hf : f.Visible (extension D G)) (hg : g.Visible (extension D H))
    (hfg : GH false (i.stage H G) f g) (hgf : GH false (i.stage H G) g f) :
    ∃ X ∈ D, f.support ⊆ X ∧ ∃ T ∈ D, T ⊆ CountableIn D X ∧
      OnClub (extension D G) X (agreement D f.support Y f.graph S X T) := by
  have d := c.left.union.model
  let W := f.support ∪ g.support
  have hw : W ∈ D := d.un f.inside g.inside
  obtain ⟨C,hc,same⟩ := agree_club (c.swap.lifted i) hi (c.swap.ground i hw) hfg hgf S
  obtain ⟨j,mc,mg⟩ := bounded c i hc.member hg
  have cl := same_club d (c.swap.ground i) (c.ground j) (c.swap.old i) (c.old j) hw hc mc
  let V := CountableIn D W
  have hv : V ∈ D := countable_in d hw
  obtain ⟨X,hx,wide⟩ := wide_exists d j.cut.base.conditions hw hv
  let L := CountableIn D X
  have hl : L ∈ D := countable_in d hx
  have b : Base D j.A j.S := ⟨d,j.cut.base⟩
  have gen := c.right.prefix_generic j.cut
  have ha := answers_in d c.model.1 c.left.sub f.inside hy hf hs hl
  have hb := answers_in d (b.zf gen) (b.ground gen) g.inside hy mg hs hl
  obtain ⟨n,hn,vn⟩ := (eval_extension _ _ _).mp hb
  obtain ⟨k,hk,vk⟩ := (eval_extension _ _ _).mp mc
  have left : f.support ⊆ W := fun _ h => mem_union.mpr (.inl h)
  have right : g.support ⊆ W := fun _ h => mem_union.mpr (.inr h)
  have rule := rule_of_agree (c.lifted j) (c.ground j hw) (c.same j hw).symm
    (c.same j hx).symm left right cl same
  rw [← vn,← vk] at rule
  obtain ⟨q,hq,promise⟩ := decide (c.base j) j.cut.top (c.generic j)
    (c.left.sub hw) (c.left.sub hv) (c.left.sub hl) ha (c.left.sub hn) hk rule
  have z : Control D (extension D G) j.A j.S j.t q W V X
      (answers D f.support Y f.graph S L) n k :=
    ⟨b,c.dc,j.cut.closed,c.small,c.model.1,c.left.sub,c.left.old c.dc c.cuts,
      j.cut.top,(c.generic j).cond _ hq,hv,hx,hn,hk,promise⟩
  obtain ⟨T,ht,inc,B,hB,eq⟩ := z.club high.towers hw rfl wide
  refine ⟨X,hx,fun _ l => wide.alphabet (left l),T,ht,inc,B,hB,?_⟩
  intro a h
  have cnt := hB.domain h
  rw [same_countable d c.left.sub (c.left.old c.dc c.cuts) hx] at cnt
  exact mem_sep.mpr ⟨cnt,(eq _ h).trans (mem_sep.trans (and_iff_right cnt))⟩

end
end UniversalDet.Fixed
