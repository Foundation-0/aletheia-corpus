import Descent.Rows

namespace VerificationMaster.Descent
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Propagation
variable {W D K L I J N U V T F G H A B C X Y S Q P R E M Z' i j a b x y z : Z}
set_option maxHeartbeats 1700000

/-- Correct rows on an entire fibre of K × K, at each represented point. -/
def Sections (D K L T R : Z) (p q : Z → Z → Prop) :=
  ∀ a ∈ L, ∃ C ∈ powers D (prod K K), pair C (L.sep (p a)) ∈ R ∧
    AE (ev T a) fun z => ∀ w ∈ prod K K, left w = left z → (w ∈ C ↔ q z w)

def Binary (D K L T R : Z) :=
  ∀ E ∈ powers D (prod L L), ∃ B ∈ D,
    Sections D K L T R (fun a b => pair a b ∈ E) (fun z w => pair z w ∈ B) ∧
    Sections D K L T R (fun b a => pair a b ∈ E) (fun w z => pair z w ∈ B)

namespace Charts
variable {p q : Z → Z → Prop}
variable (h : Charts D K L N T) (r : Table D K L N R)
include h r

theorem at_point (v : IsMeasure D L V) (f : Family D (prod K K) (prod K K) Q)
    (i : a ∈ L) (s : AE (ev T a) fun z => AE (ev Q z) fun w => left w = left z)
    (hp : Pred₂ D p) (e : Sections D K L T R p q) :
    (AE (ev (rows D K L T R Q V) a) (p a)) ↔ AE (ev T a) fun z => AE (ev Q z) (q z) := by
  have m := h.zf
  obtain ⟨C,c,d,t⟩ := e a i
  have y := (h.family r v f).atIndex i
  have x := h.list.atIndex i
  have k := Rel.sep m h.source (pin hp (m.trans _ h.source i))
  have l : L.sep (p a) ∈ powers D L := mem_powers.mpr ⟨k,sep_subset⟩
  refine Iff.trans ⟨fun z => z.to_sep y k,AE.of_sep⟩
    (Iff.trans (h.row_iff r f i s l c d) ?_)
  refine AE.by_agreement x ((s.and x t).mono x ?_)
  intro z b w
  have u := f.atIndex b
  refine Iff.trans ⟨AE.of_mem,fun a => a.to_mem u c⟩
    (AE.by_agreement u (w.1.mono u (fun _ j a => w.2 _ j a)))

theorem transfer (u : IsMeasure D L U) (v : IsMeasure D L V)
    (f : Family D (prod K K) (prod K K) Q)
    (s : AE (mix D (prod K K) U T) fun z => AE (ev Q z) fun w => left w = left z)
    (hp : Pred₂ D p) (hq : Pred₂ D q) (e : Sections D K L T R p q) :
    (AE U fun a => AE (ev (rows D K L T R Q V) a) (p a)) ↔
      AE (mix D (prod K K) U T) fun z => AE (ev Q z) (q z) := by
  have m := h.zf
  have b := f.1
  have l := left_fn m
  have a : Pred D fun z => AE (ev Q z) (q z) :=
    Rel.event (P := fun v y => q (v ()) y) m (by model) hq
  rw [mix_ae m u h.square h.list a]
  rw [mix_ae m u h.square h.list (by model)] at s
  exact AE.by_agreement u (s.mono u (fun _ i t => h.at_point r v f i t hp e))

end Charts

end
end VerificationMaster.Descent
