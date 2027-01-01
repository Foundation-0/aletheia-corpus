import Literature.Kernel
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Propagation
variable {S T E H' U' V' L' : Z}


variable {p q : Z → Z → Prop}

def Encodes (D L N B : Z) (p q : Z → Z → Prop) :=
  ∀ a ∈ L, ∀ f ∈ D, pair f a ∈ B → ∀ b ∈ L, ∀ g ∈ D, pair g b ∈ B →
    (p a b ↔ AE N fun i => q (node f i) (node g i))

theorem pin (e : Pred₂ D p) (a : x ∈ D) : Pred D (p x) :=
  (Tm.const a).subst (P := fun v i => p i (v ())) e.use


namespace Window
variable (h : Window D K L N B S)
include h

theorem at_rep (u : IsMeasure D L U) (w : Family D (prod K K) (prod K K) Q)
    (ha : a ∈ L) (hf : F ∈ D) (e : pair F a ∈ B)
    (good : AE N fun i => GoodAt S Q (node F i))
    (hp : Pred₂ D p) (hq : Pred₂ D q) (r : Encodes D L N B p q) :
    AE (ev (graphOn L (kernel D K L N B Q U)) a) (p a) ↔
    AE N fun i => AE (ev Q (node F i)) (q (node F i)) := by
  have m := h.zf
  have k := dom h.base
  let y := fun z => node F (left z)
  have g : Fn D y := by unfold y node left; model
  let C := (prod K K).sep fun z => q (y z) z
  have c : C ∈ powers D (prod K K) := by
    refine mem_powers.mpr ⟨Rel.sep m (m.product k k) ?_,sep_subset⟩
    exact g.subst (P := fun v x => q x (v ())) hq.use
  have l : L.sep (p a) ∈ powers D L :=
    mem_powers.mpr ⟨Rel.sep m h.domain (pin hp (m.trans _ h.domain ha)),sep_subset⟩
  have code : CodesSet D L N B (L.sep (p a)) C := by
    intro b hb t ht d
    rw [mem_sep,and_iff_right hb,r a ha F hf e b hb t ht d]
    refine AE.congr h.base fun i hi => ?_
    rw [show node t i ∈ C ↔ q (y (node t i)) (node t i) from
      mem_sep.trans (and_iff_right (h.node_mem hb ht d hi))]
    simp only [y,node,left_pair]
  have a' := (h.family w.1 u).atIndex ha
  let Z' := ev (graphOn L (kernel D K L N B Q U)) a
  have z : AE Z' (p a) ↔ L.sep (p a) ∈ Z' :=
    ⟨fun v => v.to_sep a' (mem_powers.mp l).1,AE.of_sep⟩
  unfold Z' at z
  rw [z,h.at_good w ha hf e good,h.down_iff (h.piece_measure w ha hf e)
    (h.piece_refines w ha hf e good) l c code,piece,mem_sep,and_iff_right c]
  refine AE.by_agreement h.base (good.mono h.base ?_)
  intro i hi j
  have v := w.atIndex (h.node_mem ha hf e hi)
  refine AE.by_agreement v (j.mono v ?_)
  intro b hb t
  rw [show b ∈ C ↔ q (y b) b from mem_sep.trans (and_iff_right hb)]
  simp only [y,t.2,node,left_pair]


theorem transfer (u : IsMeasure D L U) (u' : IsMeasure D (prod K K) U')
    (v : IsMeasure D L V)
    (w : Family D (prod K K) (prod K K) Q)
    (l : Tracks D L N B U U') (z : AE U' (GoodAt S Q))
    (hp : Pred₂ D p) (hq : Pred₂ D q) (r : Encodes D L N B p q) :
    (AE U fun a => AE (ev (graphOn L (kernel D K L N B Q V)) a) (p a)) ↔
      AE U' fun x => AE (ev Q x) (q x) := by
  have m := h.zf
  have ell : Fn D left := by unfold left; model
  have d := h.cut
  have x := w.1
  have t : Pred D (GoodAt S Q) := by unfold Pred GoodAt; model
  have k : Pred D fun y => AE (ev Q y) (q y) :=
    Rel.event (P := fun v y => q (v ()) y) m (by model) hq
  rw [← h.track_events u u' l k]
  refine AE.by_agreement u (((h.track_events u u' l t).mpr z).mono u ?_)
  rintro a ha ⟨f,hf,e,g⟩
  rw [h.at_rep v w ha hf e g hp hq r]
  refine ⟨fun j => ⟨_,hf,e,j⟩,?_⟩
  rintro ⟨b,hb,c,j⟩
  exact ((h.eqv a ha f hf e b hb c).and h.base j).mono h.base fun i _ t => by
    unfold node
    rw [t.1]
    exact t.2

end Window

end Propagation

end
end UniversalDet.Literature
