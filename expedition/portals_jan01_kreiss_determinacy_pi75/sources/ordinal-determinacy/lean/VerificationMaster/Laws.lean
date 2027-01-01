import VerificationMaster.Image

namespace VerificationMaster.GH
noncomputable section
open ZFSet UniversalDet SieveTransport Search.Code Search.Code.Small Successor Foundations
variable {M I U J W F A B X Y R x y H T D S C L G : Z} {δ κ η α β : Ord} {f g : Probe M Y δ}

variable (b : Board M Y δ M) (d : δ.toZFSet ∈ M)
include b d

theorem gh (r : Kind) (hf : Good f) (hg : Good g) :
    Sieve.gh (Sieve.inside M) δ.toZFSet Y f.graph g.graph r.test ↔
      ∀ k, r.test (b.score f k).toZFSet (b.score g k).toZFSet := by
  have m := b.ground
  have e (L) (h : L ∈ δ.toZFSet) (l : Sieve.leOrd f.support L) (u : Sieve.leOrd g.support L) :=
    laws b r (m.trans _ d h) ((rank_lt_of_mem h).trans_eq (Ordinal.rank_toZFSet _))
      (f := f) (g := g)
      (l.elim (fun w => by rw [w]) (((isOrdinal_toZFSet _).mem h).isTransitive _))
      (u.elim (fun w => by rw [w]) (((isOrdinal_toZFSet _).mem h).isTransitive _)) hf.1 hg.1
  constructor
  · rintro ⟨I,J,L,p,q,h,l,u,v⟩
    obtain ⟨f',_,x,rfl⟩ := parse m d p
    obtain ⟨g',_,y,rfl⟩ := parse m d q
    obtain rfl := same m x
    obtain rfl := same m y
    exact (e L h l u).mp v
  intro a
  obtain ⟨L,h,l,u⟩ := common hf hg
  exact ⟨_,_,L,given m hf,given m hg,h,l,u,(e L h l u).mpr a⟩

theorem below (hf : Good f) (hg : Good g) :
    Sieve.gh (Sieve.inside M) δ.toZFSet Y f.graph g.graph (· ∈ ·) ↔
      ∀ k, b.score f k < b.score g k :=
  (gh b d .lt hf hg).trans (forall_congr' (fun _ => Ordinal.toZFSet_mem_toZFSet_iff))

theorem possible (hf : Good f) (hg : Good g) :
    ¬Sieve.gh (Sieve.inside M) δ.toZFSet Y f.graph g.graph (· ∉ ·) ↔
      ∃ k, b.score f k < b.score g k := by
  rw [show (fun x y : Z => x ∉ y) = Kind.ge.test from rfl,gh b d .ge hf hg]
  simp only [Kind.test,Ordinal.toZFSet_mem_toZFSet_iff,not_forall,not_not]

theorem agree (hf : Good f) (hg : Good g) :
    ¬Sieve.gh (Sieve.inside M) δ.toZFSet Y f.graph g.graph (· ≠ ·) ↔
      ∃ k, b.score f k = b.score g k := by
  rw [show (fun x y : Z => x ≠ y) = Kind.diff.test from rfl,gh b d .diff hf hg]
  simp only [Kind.test,ne_eq,Ordinal.toZFSet_injective.eq_iff,not_forall,not_not]

end
end VerificationMaster.GH
