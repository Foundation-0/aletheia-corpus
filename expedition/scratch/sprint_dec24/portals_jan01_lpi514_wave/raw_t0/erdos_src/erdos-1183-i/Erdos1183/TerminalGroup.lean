import Erdos1183.TerminalLocal

/-! The GROUP and RUN reduction across arbitrarily many defining
weights with a common progression cap. -/

namespace Erdos1183.Terminal

open Finset Tree
open scoped Classical

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
variable {wt : α → ℕ} {S : Finset ℕ}
variable {d e Q h g A T b n m p r s t z : ℕ}
variable {I J G : Finset α} {F : Finset (Finset α)}

theorem Step.denominator (hs : Step d Q e) (hd : 0 < d) (hQ : 0 < Q) :
    ∃ q, q ∣ Q ∧ q ∣ d ∧ e = d / q := by
  obtain ⟨hp,_,he⟩ := hs.ratio hd hQ
  have hmul := hs.multiple
  have hdiv : d / e * e ∣ Q * e := by rw [← he]; exact hmul
  have hq : d/e ∣ Q := Nat.dvd_of_mul_dvd_mul_right hs.pos hdiv
  have hqd : d/e ∣ d := ⟨e,he⟩
  exact ⟨d/e,hq,hqd,(Nat.eq_div_of_mul_eq_right hp.ne' he.symm)⟩

theorem Step.above (hs : Step d Q e) (hQ : 0 < Q) (h : Q*m < d) : m < e :=
  Nat.lt_of_mul_lt_mul_left (h.trans_le (Nat.le_of_dvd (Nat.mul_pos hQ hs.pos) hs.multiple))

omit [PartialOrder α] [Fintype α] in
theorem powerset_injection (F : Finset (Finset α)) (hd : Disjoint I G)
    (h : ∀ X ⊆ G, I ∪ X ∈ F) : 2^G.card ≤ F.card := by
  rw [← card_powerset]
  refine card_le_card_of_injOn (fun X => I ∪ X) ?_ ?_
  · exact fun _ hx => h _ (mem_powerset.mp hx)
  · intro X hx Y hy he
    change I ∪ X = I ∪ Y at he
    have hrecover : ∀ Z ⊆ G, (I ∪ Z) \ I = Z := by
      intro Z hz
      ext x
      simp only [mem_sdiff,mem_union]
      exact ⟨fun h => h.1.resolve_left h.2,
        fun hx => ⟨Or.inr hx,fun hi => disjoint_left.mp hd hi (hz hx)⟩⟩
    rw [← hrecover X (mem_powerset.mp hx),he,hrecover Y (mem_powerset.mp hy)]

theorem Cube.one_source (hc : Cube wt e I G) (hh : Q*Q ≤ h) :
    ∃ Z, ∀ J, I ⊆ J → J ⊆ I ∪ G → J ∈ source wt e Q h Z := by
  let W := incompatible wt e Q h
  refine ⟨W ∩ I,?_⟩
  intro J hj hu
  refine mem_source.mpr ⟨hc.ideal hj hu,Subset.antisymm ?_ (inter_subset_inter (Subset.refl _) hj)⟩
  intro x hx
  obtain ⟨hxw,hxj⟩ := mem_inter.mp hx
  refine mem_inter.mpr ⟨hxw,?_⟩
  exact (mem_union.mp (hu hxj)).resolve_right
    (fun hxg => incompatible_ne hh hxw (hc.equal x hxg))

def Licensed (wt : α → ℕ) (e Q h r k : ℕ) (Z : Finset α) : Prop :=
  2^k ≤ (source wt e Q h Z).card ∧ ∃ J ∈ source wt e Q h Z, Rich wt e r J

/-- Every actual secondary cube is attached to a single large source
at its own weight e, including all its temporal sites. -/
theorem Attached.source_support (ha : Attached wt e r b n) (hh : Q*Q ≤ h) :
    ∃ Z, Licensed wt e Q h r n Z ∧
      row b e n ⊆ (source wt e Q h Z).image (weight wt) := by
  obtain ⟨I,G,hc,hr,rfl,rfl⟩ := ha
  obtain ⟨Z,hz⟩ := hc.one_source hh
  refine ⟨Z,⟨?_,I ∪ G,hz _ subset_union_left (Subset.refl _),G,hc.peaks,hr⟩,?_⟩
  · exact powerset_injection _ hc.disj
      (fun _ hx => hz _ subset_union_left (union_subset_union (Subset.refl _) hx))
  intro x hx
  obtain ⟨J,hl,hu,-,he⟩ := hc.site hx
  exact mem_image.mpr ⟨J,hz J hl hu,he⟩

theorem Long.source_support {ok : ℕ → Prop} (ha : Long wt ok r t) (hh : Q*Q ≤ h) :
    ∃ e b Z Z', ok e ∧ Licensed wt e Q h r r Z ∧ Licensed wt e Q h r r Z' ∧
      row b e (t+1) ⊆ ((source wt e Q h Z) ∪ source wt e Q h Z').image (weight wt) := by
  obtain ⟨e,b,n,c,m,he,hn,hm,hs⟩ := ha
  obtain ⟨Z,⟨hzn,hz⟩,hn'⟩ := hn.source_support hh
  obtain ⟨Z',⟨hzm,hz'⟩,hm'⟩ := hm.source_support hh
  have hnr : r ≤ n := by obtain ⟨_,_,_,hr,_,rfl⟩ := hn; exact hr
  have hmr : r ≤ m := by obtain ⟨_,_,_,hr,_,rfl⟩ := hm; exact hr
  refine ⟨e,b,Z,Z',he,⟨(Nat.pow_le_pow_right (by decide) hnr).trans hzn,hz⟩,
    ⟨(Nat.pow_le_pow_right (by decide) hmr).trans hzm,hz'⟩,?_⟩
  rw [image_union]
  exact hs.trans (union_subset_union hn' hm')


def CoveredAt (wt : α → ℕ) (ok : ℕ → Prop) (s : ℕ) (I : Finset α) : Prop :=
  ∃ e, ok e ∧ Covered wt e s I

omit [Fintype α] in
theorem Covered.mono (hc : Covered wt e s I) (hr : r ≤ s) : Covered wt e r I := by
  obtain ⟨J,G,hc,hs,hlo,hhi⟩ := hc
  exact ⟨J,G,hc,hr.trans hs,hlo,hhi⟩

variable {ι : Type*} {u v : ℕ}

omit [Fintype α] in
/-- Sum the local estimates over a list of defining weights or a list
of individual sources. No disjointness of the pieces is needed. -/
theorem aggregate (D : Finset ι) (d : ι → ℕ) (E : ι → Finset (Finset α))
    (ok : ℕ → Prop) (hc : ∀ I ∈ F, ∃ i ∈ D, I ∈ E i)
    (hd : D.card ≤ 2^p) (he : ∀ i ∈ D, Estimate wt (d i) Q A r (E i))
    (hok : ∀ i ∈ D, ∀ e, Step (d i) Q e → ok e)
    (hz : 10*(r+(z+p)) ≤ A) (hs : s ≤ A+1-10*(r+(z+p))) :
    F.card ≤ 2^(A+r+p) ∧ (F.filter fun I => ¬ CoveredAt wt ok s I).card ≤ 2^(A-z) := by
  constructor
  · have hu : F ⊆ D.biUnion E := fun I hi => mem_biUnion.mpr (hc I hi)
    calc
      F.card ≤ D.card * 2^(A+r) := union_cost hu (fun i hi => (he i hi).count)
      _ ≤ 2^p * 2^(A+r) := Nat.mul_le_mul_right _ hd
      _ = 2^(A+r+p) := by rw [Nat.mul_comm,← Nat.pow_add]
  · let B := fun i => (E i).filter (fun I =>
      ¬ ∃ e, Step (d i) Q e ∧ Covered wt e (A+1-10*(r+(z+p))) I)
    have hu : (F.filter fun I => ¬ CoveredAt wt ok s I) ⊆ D.biUnion B := by
      intro I hi
      obtain ⟨hi,hn⟩ := mem_filter.mp hi
      obtain ⟨i,hid,hie⟩ := hc I hi
      refine mem_biUnion.mpr ⟨i,hid,mem_filter.mpr ⟨hie,?_⟩⟩
      rintro ⟨e,hst,hcov⟩
      exact hn ⟨e,hok i hid e hst,hcov.mono hs⟩
    have hb : ∀ i ∈ D, (B i).card ≤ 2^(A-(z+p)) := fun i hi => (he i hi).2 (z+p) hz
    calc
      _ ≤ D.card*2^(A-(z+p)) := union_cost hu hb
      _ ≤ 2^p*2^(A-(z+p)) := Nat.mul_le_mul_right _ hd
      _ = 2^(A-z) := by rw [← Nat.pow_add,show p+(A-(z+p)) = A-z by omega]

/-- Deterministic GROUP/RUN alternative after LOCAL.
Here u is the secondary cube cutoff, v the grid-count clearance. -/
theorem group_alternative (D : Finset ι) (d : ι → ℕ) (E : ι → Finset (Finset α))
    (ok : ℕ → Prop) (hc : ∀ I ∈ F, ∃ i ∈ D, I ∈ E i)
    (hd : D.card ≤ 2^p) (he : ∀ i ∈ D, Estimate wt (d i) Q A r (E i))
    (hok : ∀ i ∈ D, ∀ e, Step (d i) Q e → ok e)
    (hz : 10*(r+(z+p)) ≤ A) (hs : s ≤ A+1-10*(r+(z+p)))
    (hw : ∀ x, 0 < wt x) (ho : ∀ e, ok e → 0 < e)
    (ht : 2^t + 2^(A-z) < F.card) (hg : t ≤ s + v) (hu : u + (v+1)*v ≤ s) :
    Separated wt ok u ∨ Long wt ok u t := by
  have hb := (aggregate D d E ok hc hd he hok hz hs).2
  let G := F.filter (CoveredAt wt ok s)
  have hm := card_filter_add_card_filter_not (s := F) (CoveredAt wt ok s)
  have hs' : 2^t < G.card := by dsimp [G]; omega
  exact rows_or_pair hw ok ho G (fun _ hi => (mem_filter.mp hi).2) hs' hg hu

end Erdos1183.Terminal
