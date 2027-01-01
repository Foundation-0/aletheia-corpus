import RealTest.Local

namespace VerificationMaster.RealTest
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Literature.Propagation Search.Code.Listing Classical
variable {W D T X Y I J H K L F G A B C E M R U s i j k x y z d a b u r w v g : Z}
variable {test : Z → Z → Prop} {size : Z → Z}
set_option maxHeartbeats 1400000

/-- No choice principle beyond the stated AD is needed. One bound
works for every object of X and every larger initial segment K below T. -/
theorem approximate_ad (lr : IsLR W D) (ad : AD D) (t : Theta D T)
    (a : X ∈ D) (b : Y ∈ D) (y : ImageOf D (Cantor D) Y)
    (p : Pred₂ D test) (s : Fn D size) (h : ∀ x ∈ X, size x ∈ T) :
    ∃ b ∈ T, ∀ K ∈ T, Initial D K → b ∈ K → Approximates D K X Y test size := by
  let m := lr.1.1
  obtain ⟨F,f,_,onto⟩ := y
  obtain ⟨H,v,o,G,g,present⟩ := Support.covers lr _ a
  obtain ⟨R,q,_,c⟩ := Pullback.coded m a b p
  have rel : ∀ x ∈ X, ∀ y ∈ Y, pair x y ∈ R ↔ test x y :=
    fun x hx y hy => (c _ _).trans ((and_iff_right hx).trans (and_iff_right hy))
  obtain ⟨j,l,⟨E,r,z,w⟩,B⟩ := bounds lr t a v o f g q s h
  refine ⟨_,l,?_⟩
  intro K k n u
  exact at_K m ad (m.trans _ t.1 k) (t.2.1.mem k) n a f onto v o g present q rel s u B
    ⟨_,r,fun _ e => (t.2.1.mem k).mem_trans (z _ e) u,w⟩

/-- Interface for the comparison application. -/
theorem approximate (lr : IsLR W D) (ad : AD D) (_dc : DC D) (t : Theta D T)
    (a : X ∈ D) (b : Y ∈ D) (y : ImageOf D (Cantor D) Y)
    (p : Pred₂ D test) (s : Fn D size) (h : ∀ x ∈ X, size x ∈ T) :
    ∃ b ∈ T, ∀ K ∈ T, Initial D K → b ∈ K →
      ∀ x ∈ X, ∃ M, IsMeasure D K M ∧ ∃ F ∈ D,
        (AE M fun i => ev F i ∈ X ∧ size (ev F i) ∈ i) ∧
        (∀ y ∈ Y, AE M fun i => test (ev F i) y ↔ test x y) :=
  approximate_ad lr ad t a b y p s h

end
end VerificationMaster.RealTest
