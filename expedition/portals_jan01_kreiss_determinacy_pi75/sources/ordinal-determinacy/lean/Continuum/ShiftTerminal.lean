import Continuum.ShiftResult
import Continuum.TerminalPair
namespace CanonicalContinuum.Flat.Shift
noncomputable section
open CanonicalContinuum.Reuse
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Search.Code
open UniversalDet.Search.Code.Small UniversalDet.Successor UniversalDet.Companion
open UniversalDet.Foundations UniversalDet.Limit.Packing
open CanonicalContinuum.Definition CanonicalContinuum.Referee CanonicalContinuum.Algebras
local notation "Ord" => UniversalDet.Ord
variable {Ω : Cardinal.{0}} {α β γ : Ord} {V W U D K A B C G P R H Q T : Z}
variable {high : Bool} {f g : Form (Fin 1)} {χ : Form (Fin 2)}
local notation "J₁" => Expanded.carrier (Berkeley.N V)


def Both (χ : Form (Fin 2)) (V : Z) (α : Ord) :=
  ∃ β γ, Next V α β ∧ Next V β γ ∧
    ∀ high, ∃ A B C, Result96 χ high V (Long.listModel V (Long.targetWidth high α β))
      A B C α β γ

theorem both : ∃ χ, ∀ V, ModelsZFC V → (V : Set Z).Countable →
    Supply V → Weak.Universal (Berkeley.N V).carrier →
    ∀ α, Reflection.MMPlusPlus V α → Both χ V α := by
  obtain ⟨χ,y⟩ := Shift.note92
  refine ⟨χ,?_⟩
  intro V m c s d α w
  obtain ⟨β,b⟩ := next_exists m.1 w.1.mem
  obtain ⟨γ,o⟩ := next_exists m.1 b.mem
  refine ⟨β,γ,b,o,?_⟩
  intro high
  obtain ⟨U,f,g,G,P,R,H,Q,T,u,p⟩ := second_pair m c s w.1 b o high
  obtain ⟨r,t⟩ := y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p w
  obtain ⟨C,z⟩ := assemble96 w d p u r t
  exact ⟨_,_,C,z⟩

/-- Choose the terminal presentation before any MM forcing. The assertion
about a set generic applies only to a filter actually supplied. -/
theorem note96 (v : Vopenka Ω) :
    ∃ χ D K W, Integration.Joint Ω D K W ∧ Supply W ∧
      ∀ P R G, Base W P R → Generic W P R G →
        ModelsZFC (extension W G) ∧ (extension W G : Set Z).Countable ∧
        UnboundedExtendibles (extension W G) ∧ DC (Berkeley.N (extension W G)).carrier ∧
        Weak.Universal (Berkeley.N (extension W G)).carrier ∧
        (∀ α, Reflection.MMPlusPlus (extension W G) α → Both χ (extension W G) α) := by
  obtain ⟨χ,w⟩ := both
  obtain ⟨D,K,W,h,_,s⟩ := jointWithSupply v
  refine ⟨χ,D,K,W,h,s,?_⟩
  intro P R G b g
  obtain ⟨m,c,l,d,t,u⟩ := exterior h s b g
  exact ⟨m,c,l,d,t,w _ m c u t⟩

theorem Result96.target (r : Result96 χ true V K A B C α β γ)
    (y : CanonicalContinuum.Canonical.ContinuumTwo V) :
    (CanonicalContinuum.Canonical.Long (fun M => Reflection.AtContinuum M α β) B ↔ Psi K) ∧
      (Psi K ↔ CanonicalContinuum.Canonical.MatchPair B C) := by
  obtain ⟨s,n,a⟩ := r.size rfl y
  have b := r.comparison.right
  refine ⟨⟨fun t => r.recovered.test.mp t.2.2.2.2.2,
    fun t => ⟨b.zfc,b.count,b.large,s,a,r.recovered.test.mpr t⟩⟩,?_,fun t => r.test.mp t.determined⟩
  intro h
  have t := r.two
  have m := r.recovered.test.mpr h
  refine ⟨t,r.identity,r.test.mpr h,⟨n,t.ch⟩,
    fun _ x _ p => ⟨(t.outcomes x p).2.1,(t.outcomes x p).2.2.2.1⟩,
    fun _ x _ _ => t.payoffs x,?_⟩
  intro ν x p A f o
  obtain ⟨y,z⟩ := (t.payoffs x).mp ⟨f,o⟩
  rcases m ν x p A y z with j|j
  · exact ⟨.first,((t.outcomes x y).2.1 .first).mpr j,j⟩
  exact ⟨.second,((t.outcomes x y).2.1 .second).mpr j,j⟩

end
end CanonicalContinuum.Flat.Shift

