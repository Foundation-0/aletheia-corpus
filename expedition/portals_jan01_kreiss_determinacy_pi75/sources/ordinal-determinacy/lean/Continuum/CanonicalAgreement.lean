import Continuum.Conditional
import Foundations.ProperSealing
import Foundations.OneInput
namespace CanonicalContinuum.Canonical
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Foundations UniversalDet.Foundations.Sealing UniversalDet.Foundations.Persist
open UniversalDet.Foundations.Berkeley UniversalDet.Successor
open CanonicalContinuum.Collapse CanonicalContinuum.Definition CanonicalContinuum.Geology
noncomputable section
variable {M V B C A X Y K G P R I x y z t p q H D E S J : Z}
variable {α β κ ι δ η : UniversalDet.Ord}
local notation "A₁" => extension B G
local notation "C₁" => extension A₁ H

/-- Compare at a supercompact above each requested bound, using the
closed case of total masters. No tower or representation hypothesis. -/
theorem closed (m : ModelsZFC B) (c : (B : Set Z).Countable)
    (u : UnboundedExtendibles B) (b : Forcing.Base B P R) (h : IsTop P R t)
    (w : LiteralClosed B P R) (g : Generic B P R G) :
    Agreement B A₁ := by
  have s := Concrete.structural.cores
  have v := b.zfc g m.2
  have cnt := extension_countable c G
  have l := Total.closed m b w
  have old := l.old b g
  have d := unbounded_supercompacts m.1 u
  have a := unbounded_supercompacts v.1 (High.unbounded b g u)
  refine ⟨m.1,v.1,b.ground g,fun _ => old_ordinal b,old,?_,?_⟩
  · intro X i
    obtain ⟨δ,j,k,_,e⟩ := High.above_order b u (m.1.rankOrdinal i)
    have z := supercompact_of_extendible m.1 e
    obtain ⟨r,_⟩ := s B m c d δ z
    exact total_correct m c (z.2.1.limit m.1 z.1.le) r b h l k g X i j
  intro η i
  obtain ⟨δ,j,k,f,e⟩ := High.above_order b u i
  have z := supercompact_of_extendible m.1 e
  have z' := supercompact_of_extendible v.1 (High.preserved b g u e k f)
  obtain ⟨r,t₁⟩ := s B m c d δ z
  obtain ⟨r',t₂⟩ := s A₁ v cnt a δ z'
  have cor := total_correct m c (z.2.1.limit m.1 z.1.le) r b h l k g
  have bridge := total_bridge m c z t₁.1.reps t₁.2 b h l k g r' t₂.1.reps
  have loc : Local r A₁ :=
    fun _ j' _ => ⟨_,fun _ y => y,fun _ _ _ y => y,fun _ _ _ _ _ _ y => y,j',r',bridge⟩
  exact alphabet m v cnt (b.ground g) old cor d a (s.functions _ m c d)
    (s.functions _ v cnt a) z z' t₁.1.reps t₂.1.reps t₁.2 loc j

theorem first (u : StageOne B ι δ G) (l : UnboundedExtendibles B) :
    Agreement B A₁ :=
  closed u.ground u.count l u.first.base u.first.greatest u.first.closed u.generic

theorem second (u : Pairing B ι δ G β κ H) : Agreement A₁ C₁ :=
  closed u.first.shared.model u.first.shared.count u.first_large u.base
    u.setting.greatest u.setting.countably_closed u.second

theorem trans (a : Agreement B A) (b : Agreement A C) : Agreement B C := by
  refine ⟨a.small,b.big,fun _ x => b.sub (a.sub x),fun _ h => a.ords _ (b.ords _ h),
    old_trans a.sub a.old b.old,?_,fun _ h => (a.letters _ h).trans (b.letters _ (a.sub h))⟩
  intro X i Y j s w
  have e := same_countable a.small a.sub a.old i
  exact a.correct _ i _ j s (b.correct _ (a.sub i) _ (a.sub j) (by rwa [e]) w)

theorem double (u : Pairing B ι δ G β κ H) : Agreement B C₁ :=
  trans (first u.toStageOne u.large) (second u)
end
end CanonicalContinuum.Canonical
