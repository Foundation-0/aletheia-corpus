import VerificationMaster.Arbitrary
import VerificationMaster.Identity
import TransportExterior

namespace VerificationMaster
noncomputable section
open ZFSet UniversalDet SieveTransport Foundations ExteriorHigh
variable {M D X A : Z}

theorem complementing (m : ModelsZF M) (hx : X ∈ M)
    (b : Absolute M X A) {d : Z} (o : Sieve.ordinal (Sieve.inside M) d) :
    Sieve.complementing (Sieve.inside M) X A d := by
  obtain ⟨hd,od⟩ := ord_iff.mp o
  obtain ⟨δ,rfl⟩ := isOrdinal_iff_mem_range_toZFSet.mp od
  obtain ⟨Y,Z',T,H,hy,hz,ht,hh,e,f⟩ := tree_pair m hx (b _ hd)
  exact ⟨_,_,_,_,hy,hz,ht,hh,e,fun _ _ => Nice.partition m hd hx hy.1 hz.1 ht.1 hh.1 f⟩

/-- The arbitrary-background first two parts of external in the frozen
notation. This includes partition tests on every internal name. -/
theorem first_two (m : Sieve.ZFC (Sieve.inside M))
    (u : Sieve.properClass (Sieve.inside M) (Sieve.supercompact (Sieve.inside M)))
    (x : Sieve.N (Sieve.inside M) X) (a : Sieve.N (Sieve.inside M) A)
    (g : Sieve.game (Sieve.inside M) X A) :
    (∀ d, Sieve.ordinal (Sieve.inside M) d → Sieve.complementing (Sieve.inside M) X A d) ∧
    Sieve.determined (Sieve.inside M) X A := by
  have k := zfc_iff.mp m
  have h := (GH.many k).mp u
  rw [identity k h] at x a
  obtain ⟨b,w⟩ := SieveTransport.exterior k h x a g
  exact ⟨fun _ => complementing k.1 g.1 b,w⟩

end
end VerificationMaster
