import Erdos1183.CleanLidMerge
import Erdos1183.WorldStitch
import Erdos1183.WorldPaySign

/-!
Transport the deterministic sign guards across later sign
assignments, physical openings, ordinary trials and the product
of the preceding assignment slabs.
-/
namespace Erdos1183.World.Lid
open Finset Law Near Near.Schedule Near.Remote Growth Growth.Time
open scoped Classical
noncomputable section

variable {P : World} {S L : Finset ℕ} {J n D C b : ℕ}
    {q : Record} {r : Ray} {K : Type} {Ω G : Type*}
    {R : Ω → Record}

def Seals (P : World) (S : Finset ℕ) (D : ℕ) (q : Record) :=
  ∀ r : Ray, r.Fits P S → r.Deficient P → r.i < D → q.Seal P r

theorem Seals.initial (P : World) (S : Finset ℕ) (q : Record) : Seals P S (P.B+1) q :=
  fun _ hr _ hi => False.elim (hr.active.not_ge (Nat.le_of_lt_succ hi))

theorem Seals.step (h : Seals P S D q) (z : P.Signs S D → Bool)
    (hw : ∀ r : Ray, r.i = D → r.Fits P S → r.Deficient P → (P.addSign S D q z).Seal P r) :
    Seals P S (D+1) (P.addSign S D q z) := by
  intro r hr hd hi
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with he|ht
  · exact hw r he hr hd
  exact (h r hr hd ht).earlier ht le_rfl (fun _ _ =>
    congrArg (fun a : Record => a.site _) (addSign_before le_rfl))

theorem Seals.draw [Fintype Ω] {μ : Law Ω} {κ : Ω → Law (P.Signs S D → Bool)}
    (h : ∀ x, 0 < μ.mass x → Seals P S D (R x)) (hd : P.Draw S D R μ κ)
    (a) (ha : 0 < (μ.step κ).mass a) : Seals P S (D+1) (P.put S D R a) :=
  (h _ (step_support ha).1).step _ (hd.win _ ha)

theorem sign_cut (hj : epoch P.B J = J) {i : ℕ} (hi : i < assign J) :
    sign P.B i ≤ J := by
  have hh : i < assign (first P.B (indexAt P.B J)) := hi.trans_eq (congrArg assign hj.symm)
  exact ((first_strict P.B).monotone (reveal_iff.mpr hh)).trans_eq hj

theorem Seals.opening [Fintype G] (v : Setup P S L J n G)
    (h : Seals P S (assign J) q) (y : v.Draws) :
    Seals P S (assign J) (v.write q y) :=
  fun r hr hd hi => v.write_seal q y (sign_cut v.batch.fixed hi) (h r hr hd hi)

theorem Seals.ink [Fintype Ω] {w : (P.task J S L R).Space}
    (h : Seals P S (assign J) (R w.1)) (hj : epoch P.B J = J) :
    Seals P S (assign J) (P.ink J S L R w) := by
  intro r hr hd hi
  exact (h r hr hd hi).earlier hi (sign_cut hj hi) (fun j _ =>
    congrArg (fun a : Record => a.site (r.point j)) (ink_prior le_rfl))

theorem Seals.stitch (a : P.Partition S b K) (hc : P.CoversSigns b D)
    {f : K → Record} (h : ∀ k, Seals P (a.part k) D (f k)) : Seals P S D (a.stitch f) := by
  intro r hr hd hi
  have ht := a.ray hr (hc _ hr.active hi)
  exact (h _ _ ht hd hi).same (fun j hj =>
    a.site (ht.legal j ((mem_range.mp (hd.picked_sites.sub hj)).le.trans ht.bound)))

theorem Patrol.stitch (a : P.Partition S (slab J) K) (hj : epoch P.B J = J)
    {f : K → Record} (h : ∀ k, Patrol P (a.part k) C (nextEpoch J) (f k)) :
    Patrol P S C (nextEpoch J) (a.stitch f) := by
  refine Patrol.merge hj ?_
  intro x hx
  refine ⟨a.part (a.atSite x),?_,(h _).same (Record.view_iff.mpr fun _ hy => (a.site hy).symm)⟩
  intro y hy
  obtain ⟨hy,z,hz,he⟩ := mem_filter.mp hy
  rw [mem_singleton.mp hz] at he
  exact mem_filter.mpr ⟨hy,(a.eq _ hy _ hx).mpr he⟩

end
end Erdos1183.World.Lid
