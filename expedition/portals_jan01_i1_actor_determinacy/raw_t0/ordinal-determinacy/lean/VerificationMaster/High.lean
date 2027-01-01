import VerificationMaster.Paired
import ExteriorHigh.Result

namespace VerificationMaster.Selection
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small ExteriorHigh Foundations SieveTransport
variable {M X K A B D : Z} {χ : Ord} {Ω : Cardinal.{0}}

/-- The two assignments represent complementary payoffs in M. Each
assignment supports both the strong and the weak reading. -/
theorem paired (m : ModelsZFC M) (u : UnboundedSupercompacts M)
    (h : X ∈ M) (n : X.Nonempty) (a : IsPayoff M X A) (f : Absolute M X A)
    (k : χ.toZFSet ∈ M) :
    Both M X A χ ∧ Both M X (opposite M X A) χ :=
  ⟨from_rich m.1 h (rich m u h n a f k),
    from_rich m.1 h (rich m u h n (payoff m.1 h a) (swap m.1 h f) k)⟩

theorem every (m : ModelsZFC M) (u : UnboundedSupercompacts M)
    (h : X ∈ M) (n : X.Nonempty) (a : IsPayoff M X A) (f : Absolute M X A) :
    ∀ χ : Ord, CardinalIn M χ → Ordinal.omega0 ≤ χ →
      Homogeneous M X A χ ∧ Homogeneous M X (opposite M X A) χ ∧
      Both M X A χ ∧ Both M X (opposite M X A) χ := by
  intro χ c _
  have t := paired m u h n a f c.1
  exact ⟨strong t.1,strong t.2,t⟩

local notation "S" => Sieve.inside M

/-- All internal ordinals are allowed, including each infinite cardinal.
The premise here uses names and the literal blind fine-measure definition. -/
theorem high (m : Sieve.ZFC S) (u : Sieve.properClass S (Sieve.supercompact S))
    (g : Sieve.game S X A) (f : ∀ d, Sieve.ordinal S d → Sieve.complementing S X A d) :
    ∀ k, Sieve.ordinal S k → Sieve.homogeneous S X A k ∧
      Sieve.homogeneous S X (opposite M X A) k := by
  have w := zfc_iff.mp m
  obtain ⟨h,n,a⟩ := (game_iff w.1).mp g
  intro k c
  obtain ⟨i,t⟩ := ord_iff.mp c
  obtain ⟨χ,rfl⟩ := isOrdinal_iff_mem_range_toZFSet.mp t
  have d := paired w ((GH.many w).mp u) h n a ((Nice.absolute w.1 h).mp f) i
  exact ⟨homogeneous w.1 h i (strong d.1),homogeneous w.1 h i (strong d.2)⟩

theorem external (M : Z) : Sieve.F (Sieve.inside M) := by
  intro m u X A x a g
  obtain ⟨t,v⟩ := first_two m u x a g
  refine ⟨t,v,?_⟩
  have k := zfc_iff.mp m
  have p := (GH.many k).mp u
  obtain ⟨h,n,q⟩ := (game_iff k.1).mp g
  exact SieveTransport.high k.1 h (ExteriorHigh.high k p h n q ((Nice.absolute k.1 h).mp t))

/-- All payoffs of the inner model, with complements taken in W,
on the witnesses obtained by the joint construction. -/
def Application (D W : Z) :=
  ∀ X ∈ D, X.Nonempty → ∀ A, IsPayoff D X A →
    Absolute W X A ∧ WinnerIn W X A ∧ ArbitrarilyHigh W X A ∧
    ∀ χ : Ord, χ.toZFSet ∈ W → Both W X A χ ∧ Both W X (opposite W X A) χ

theorem application (j : Integration.Joint Ω D K M) : Application D M := by
  intro X h n A a
  rw [j.identity] at h a
  have u := unbounded_supercompacts j.zfc.1 j.exteriorLarge
  obtain ⟨t,v,c⟩ := ExteriorHigh.external j.zfc u h n a
  exact ⟨t,v,c,fun _ k => paired j.zfc u (Berkeley.sub _ h) n ⟨Berkeley.sub _ a.1,a.2⟩ t k⟩

end
end VerificationMaster.Selection
