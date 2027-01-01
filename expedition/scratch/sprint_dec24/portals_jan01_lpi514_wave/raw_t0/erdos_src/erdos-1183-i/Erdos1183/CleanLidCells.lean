import Erdos1183.CleanLidItems
import Erdos1183.WorldHeader
import Erdos1183.WorldLetters

/-!
Group representatives by height, dyadic step range, cut, and a single
position of the anchor. The header does not depend on a history.
-/
namespace Erdos1183.World.Lid
open Finset Law Near Near.Schedule Growth Growth.Time
open scoped Classical
noncomputable section

variable {P : World} {S L : Finset ℕ} {J i d m k : ℕ} {c : Cut} {r : Role}
    {x y : Sample P S L J} {w : P.KeysAt S J 0} {D : Header}

def live (w : P.KeysAt S J 0) (x : Sample P S L J) :=
  w ∈ univ.image (x.row.good.path.key J 0)

theorem via (h : live w x) : ∃ j : Fin x.row.val.1.n, x.row.good.path.key J 0 j = w := by
  obtain ⟨j,_,hj⟩ := mem_image.mp h
  exact ⟨j,hj⟩

def pivot (w : P.KeysAt S J 0) (x : Sample P S L J) :=
  if h : live w x then (via h).choose.val else 0

theorem within (h : live w x) : pivot w x < x.row.val.1.n := by
  rw [pivot,dite_eq_left h]
  exact (via h).choose.isLt

theorem reading (h : live w x) :
    P.phase.name J 0 (x.row.val.1.point (pivot w x)) = w.val := by
  rw [pivot,dite_eq_left h]
  exact congrArg Subtype.val (via h).choose_spec

def header (w : P.KeysAt S J 0) (x : Sample P S L J) : Header :=
  (x.row.val.1.i,P.octave x.row.val.1,Ticket.tag x.row.val,pivot w x,.shortage)

def present (w : P.KeysAt S J 0) (L : Finset ℕ) :=
  (univ : Finset (Sample P S L J)).filter (live w)

def classes (w : P.KeysAt S J 0) (L : Finset ℕ) :=
  (present w L).image (header w)

def cell (w : P.KeysAt S J 0) (L : Finset ℕ) (D : Header) :=
  (present w L).filter (fun z => header w z = D)

theorem includes (h : live w x) : ∃ d ∈ classes w L, x ∈ cell w L d := by
  have hx : x ∈ present w L := mem_filter.mpr ⟨mem_univ _,h⟩
  exact ⟨_,mem_image_of_mem _ hx,mem_filter.mpr ⟨hx,rfl⟩⟩

theorem witness (h : D ∈ classes w L) : (cell w L D).Nonempty := by
  obtain ⟨z,hz,he⟩ := mem_image.mp h
  exact ⟨z,mem_filter.mpr ⟨hz,he⟩⟩

theorem active (h : x ∈ cell w L D) : live w x :=
  (mem_filter.mp (mem_filter.mp h).1).2

theorem describe (h : x ∈ cell w L (i,d,(m,c),k,r)) :
    x.row.val.1.i = i ∧ P.octave x.row.val.1 = d ∧
      (x.row.val.1.n = m ∧ x.row.val.2 = c) ∧ pivot w x = k ∧ Role.shortage = r := by
  have he := (mem_filter.mp h).2
  simp only [header,Ticket.tag,Prod.mk.injEq] at he
  exact he

theorem header_price (ht : 100 ≤ J) : Bits (headers (2*J)).card ((J+1)^6) := by
  let t := 2*J
  have h : Bits (range (pad t+1)).card (t+3) := by
    rw [card_range]
    exact (length_bits (le_refl _)).succ
  have h₁ : Bits (univ : Finset Bool).card 1 := by rw [card_univ,Fintype.card_bool]; exact Bits.refl 1
  have h₂ : Bits (range (t+1)).card (t+1) := by rw [card_range];exact Bits.nat _
  have hr : t+1+(t+3+(t+3+(t+3+(t+3+1))+(t+3+3))) ≤ (J+1)^6 := by
    have hp : (J+1)^2 ≤ (J+1)^6 := Nat.pow_le_pow_right (by omega) (by decide)
    unfold t
    nlinarith only [hp,ht]
  simpa only [headers,labels,cuts,card_product] using
    (h₂.mul (h.mul ((h.mul (h.mul (h.mul h₁))).mul (h.mul role_price)))).mono hr

theorem price (v : P.Batch J S L) (w : P.KeysAt S J 0) :
    (classes w L).card ≤ 2^((J+1)^6) := by
  apply le_trans _ (header_price v.high).le
  apply card_le_card
  intro d hd
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hd
  have ha := (mem_filter.mp hz).2
  have hi := (v.opened _ z.row.member).le.trans v.short
  have hn := z.row.good.bound.trans (pad_mono hi)
  have he := (octave_bound z.row.good).trans (pad_mono hi)
  have hp := (within ha).le.trans hn
  exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hi),
    mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le he),
      mem_product.mpr ⟨label_mem hn z.row.cut,mem_product.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le hp),mem_univ _⟩⟩⟩⟩

def ticket (x : Sample P S L J) := x.row.val

theorem slice (v : P.Batch J S L) (hd : (i,d,(m,c),k,r) ∈ classes w L) :
    Slice P S ticket (cell w L (i,d,(m,c),k,r)) i (exacted J) m (2^(d+1)) k (group i) := by
  obtain ⟨y,hy⟩ := witness hd
  refine ⟨⟨y,hy⟩,fun z _ => z.row.complete,fun _ hz => (describe hz).1,
    fun _ hz => (describe hz).2.2.1.1,?_,?_,?_,?_⟩
  · intro z hz
    exact (octave_eq P _).trans (congrArg (fun a => 2^(a+1)) (describe hz).2.1)
  · rw [← (describe hy).2.2.2.1,← (describe hy).2.2.1.1]
    exact within (active hy)
  · intro x hx z hz
    have he := (reading (active hx)).trans (reading (active hz)).symm
    rw [(describe hx).2.2.2.1,(describe hz).2.2.2.1] at he
    have hh := (Prod.mk.inj he).1
    change P.book.W _ (exacted (epoch P.B J)) _ = P.book.W _ (exacted (epoch P.B J)) _ at hh
    rw [v.fixed] at hh
    exact hh
  intro x hx z hz he
  obtain ⟨h₁,_,⟨h₂,h₃⟩,_⟩ := describe hx
  obtain ⟨g₁,_,⟨g₂,g₃⟩,_⟩ := describe hz
  refine x.unique z ⟨h₁.trans g₁.symm,h₂.trans g₂.symm,h₃.trans g₃.symm,?_⟩
  rw [h₁,h₂]
  exact he

end
end Erdos1183.World.Lid
