import Erdos1183.WorldFeed

/-! All opening bits decode the actual site field exactly, on a
fresh mixed source whose exterior record does not change. -/
namespace Erdos1183.World.Lid.Setup
open Finset Law Growth Growth.Time Word Near Near.Schedule Near.Remote Near.Remote.Plane
open scoped Classical
noncomputable section

variable {P : World} {S T L : Finset ℕ} {i j k l m n u A B D J x y : ℕ}
    {G Ω Ξ Y ι : Type*} [Fintype G] [DecidableEq G] (v : Setup P S L J n G)
variable (s : Finset G) (r : v.First Record)
    [Fintype Ξ] [Fintype Y] {R : Ω → Record}
    (w : Presentation P S A B D J J R Ξ Y ι)

theorem apply_add (p : World.Pins ι Y) (f : ι ⊕ v.Extra → Bool)
    (b : Y × v.History) (q : Record) (hx : x ∈ S) (hu : J ≤ u) (ht : u < nextEpoch J) :
    (v.write q (mix s b.2 (Bank.right f))).super (epoch P.B u) x =
      (v.add s p).admits b f u x := by
  apply Bool.eq_iff_iff.mpr
  rw [v.batch.at_epoch hu ht,v.at_site _ _ hx,World.Pins.admits,decide_eq_true_eq]
  simp only [add,ite_eq_left hu,dite_eq_left hx,Set.mem_preimage,pass_map]
  exact v.plane.mix_iff s (keyAt P J (⟨x,hx⟩ : S)) b.2 (Bank.right f)

theorem pay_add (p : World.Pins ι Y) (a : Bank ι) (hx : x ∈ S)
    (hu : J ≤ u) (ht : u < nextEpoch J) :
    (∏ k ∈ (v.add s p).bits u x, ((a.join v.plane.free) k).1) * (v.add s p).cost x u =
      Zrate (epoch P.B u) := by
  simp only [add,ite_eq_left hu,dite_eq_left hx,prod_map,v.batch.at_epoch hu ht]
  exact v.plane.fresh_price _ (keyAt P J (⟨x,hx⟩ : S))

def opening (hb : B ≤ J) (hl : P.B < B) :
    Presentation P S A B D J (nextEpoch J) (v.next R) Ξ (Y × v.History) (ι ⊕ v.Extra) where
  source := v.feed s r w
  pins := v.add s w.pins
  frozen := w.frozen
  valid := v.valid s _ w.valid
  reserved ξ := v.reserve s _ r _ (w.reserved ξ)
  decoded := by
    intro ξ b
    let h := w.decoded ξ b.1
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · intro f
      exact (v.write_before _ _ hb).trans (h.earlier (Bank.left f))
    · exact fun f i hi ht x hx => h.sign (Bank.left f) _ hi ht _ hx
    · exact fun i hi ht x hx => h.fair _ hi ht _ hx
    · exact fun f u hu ht l hl x hx => h.trial (Bank.left f) _ hu ht _ hl _ hx
    · exact fun u hu ht l hl x hx => h.rate _ hu ht _ hl _ hx
    · intro f u hu ht x hx
      rcases lt_or_ge u J with hj|hj
      · have he : epoch P.B u < J :=
          (epoch_le (hl.trans_le hu)).trans_lt hj
        let q := R (w.source.decode ξ b.1 (Bank.left f))
        refine (v.old q (mix s b.2 (Bank.right f)) he.ne).trans
          ((h.cover _ _ hu hj _ hx).trans ?_)
        simp only [World.Pins.admits,add,ite_eq_right hj.not_ge,Set.mem_preimage,pass_L]
      exact v.apply_add s _ f b _ hx hj ht
    intro u hu ht x hx
    rcases lt_or_ge u J with hj|hj
    · change (∏ k ∈ (v.add s w.pins).bits u x,
        (((w.source.bank ξ b.1).join v.plane.free) k).1) * (v.add s w.pins).cost x u = _
      simp only [add,ite_eq_right hj.not_ge,price_L]
      exact h.price _ hu hj _ hx
    exact v.pay_add s _ _ hx hj ht

end
end Erdos1183.World.Lid.Setup
