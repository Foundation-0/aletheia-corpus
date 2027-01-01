import Erdos1183.CleanLidTrace
import Erdos1183.WorldTicket

/-!
A repeated row through any current literal W anchor is counted
at every earlier disclosure satisfying the numerical height
conditions. The literal word includes the padding. Its main
projection determines the chosen witness.
-/
namespace Erdos1183.World.Lid
open Finset Filter Near Near.Schedule Growth Growth.Time Growth.Design
open Word Erdos1183.Row
open scoped Classical
noncomputable section

variable {P : World} {S : Finset ℕ} {T : Finset Ray} {J i e n a t : ℕ}
    {w : P.phase.Alphabet S J 0} {r q : Ray}

def raw (P : World) (e i : ℕ) (r : Ray) :=
  Layout.line (P.book.W P.top e) (pad i) (P.atPos r.x) r.d

theorem value (h : r.Fits P S) (j : ℕ) :
    (h.name J j).val.1 = raw P (P.phase.exacted J) r.i r j := by
  rw [raw,Layout.line,← Ray.at_eq]
  rfl

theorem main (he : raw P e i r = raw P e i q) :
    Ray.main P i r = Ray.main P i q :=
  funext fun j => Layout.plus_V (Layout.w_plus (congrFun he j) _ _)

theorem chosen (hr : r.i = i) (hq : q.i = i) (hn : r.n = q.n)
    (he : raw P e i r = raw P e i q) : r.witness P = q.witness P := by
  rw [Ray.witness,Ray.witness,hr,hq,hn,main he]

theorem pair (hr : r.Fits P S) (hd : r.Deficient P) :
    ∃ u ≤ pad r.i, ∃ v ≤ pad r.i, u ≠ v ∧
      Layout.Lines.hit P.book P.top (back r.i) r.i (pad r.i) (P.atPos r.x) r.d u v := by
  by_contra hf
  have hj : Set.InjOn (Ray.main P r.i r) ↑(range r.n) := by
    intro u hu v hv he
    exact of_not_not (fun hn => hf ⟨u,(mem_range.mp hu).le.trans hr.bound,
      v,(mem_range.mp hv).le.trans hr.bound,hn,he⟩)
  rw [Ray.Deficient,card_image_of_injOn hj,card_range] at hd
  have := stretch_pos r.i
  unfold Kit.defect at hd
  omega

structure Anchor (P : World) (S : Finset ℕ) (J i : ℕ) (w : P.phase.Alphabet S J 0)
    (T : Finset Ray) : Prop where
  band : ∀ r ∈ T, r.i = i
  fits : ∀ r ∈ T, r.Fits P S
  hit : ∀ r ∈ T, ∃ j ≤ pad i, raw P (P.phase.exacted J) i r j = w.val.1

def priced (P : World) (i : ℕ) :=
  ∀ K, i ≤ 2*K → K ≤ horizon i → Mark i →
    Bits (Layout.Lines.charge P.book (back i) (exacted K) i (border i) (pad i)) (10*stretch i)

theorem prices {H : ℕ} (v : Kit H) :
    ∀ᶠ B in atTop, ∀ P : World, P.B = B → P.book = v.book → ∀ i > B, priced P i := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp v.witness_price
  filter_upwards [eventually_ge_atTop a] with B h
  intro P hb hv i hi K hk hu hm
  rw [hv]
  exact ha i (h.trans hi.le) hm ((P.ready i (hb.symm ▸ hi)).heights _ hk hu)

namespace Anchor
variable (h : Anchor P S J i w T)
include h

theorem lines (hn : T.Nonempty) :
    P.book.Lines P.top (back i) i (border i) (pad i) T
      (fun r => P.atPos r.x) (fun r => r.d) := by
  obtain ⟨r,hr⟩ := hn
  have hi := h.band _ hr
  have hp : P.B < i := hi ▸ (h.fits _ hr).active
  refine (P.ready i hp).lines (hi ▸ (h.fits _ hr).top) ?_ ?_
  · intro q hq
    rw [← h.band _ hq]
    exact (h.fits _ hq).band
  intro q hq j hj
  rw [← h.band _ hq] at hj ⊢
  rw [← Ray.at_eq]
  exact (h.fits _ hq).localize j hj

theorem small {K : ℕ} (hp : priced P i) (hk : i ≤ 2*K) (hu : K ≤ horizon i)
    (hd : ∀ r ∈ T, r.Deficient P) :
    Few T (raw P (exacted K) i) (2^(10*stretch i)) := by
  rcases T.eq_empty_or_nonempty with he|hn
  · exact ⟨∅,by simp,by simp [he]⟩
  obtain ⟨r,hr⟩ := hn
  have hi := h.band _ hr
  have ha : Mark i := hi ▸ (hd r hr).mark (h.fits _ hr)
  have hc : P.B < i := hi ▸ (h.fits _ hr).active
  refine Few.mono ?_ (hp _ hk hu ha)
  apply (h.lines ⟨r,hr⟩).through_any ((P.ready i hc).exact _ hu)
    (K := w.val.1) (P.book.W P.top (P.phase.exacted J))
    (fun _ _ he => Layout.w_plus he _ _) h.hit
  intro q hq
  rw [← h.band _ hq]
  exact pair (h.fits _ hq) (hd _ hq)

end Anchor
end
end Erdos1183.World.Lid
