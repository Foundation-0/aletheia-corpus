import V3Main.Mutual
import Continuum.Crossing
import Continuum.OwnLegal
import Continuum.Acquires
import V3Invariant.Positive
namespace V3Main
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
open UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Intermediate CanonicalContinuum.Gap
open CanonicalContinuum.Width CanonicalContinuum.Stationary CanonicalContinuum.Definition
open UniversalDet.Companion UniversalDet.Search.Code.Small CanonicalContinuum.Obstruction
open UniversalDet.ClubGame
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {κ η θ α β δ μ σ γ ρ ν : UniversalDet.Ord} {ι : Type} {φ : Form (Fin 2)}
local notation "V₁" => extension M G
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "Π₀" => ρ.toZFSet
local notation "Σ₀" => σ.toZFSet
local notation "Ω₀" => Ordinal.omega0
local notation "w₀" => omegaZ

namespace Across
local notation "Υ" => μ.toZFSet

variable {f₁ f₂ : Z → Z}
def transportRows (D T K C g : Z) :=
  ZFSet.range fun r : Letter D => compose T K C r.val g
def transportSeq (D T K C g F : Z) :=
  compose w₀ D (transportRows D T K C g) F (graphOn D (fun R => compose T K C R g))
def Composed (M T K C g R Y : Z) :=
   ∀ v ∈ M, v ∈ Y ↔ ∃ i ∈ T, ∃ y ∈ C, v = pair i y ∧ ∃ z ∈ K, pair i z ∈ R ∧ pair z y ∈ g

theorem composed (m : ModelsZF M) (t : T ∈ M) (k : K ∈ M) (c : C ∈ M)
    (g : G ∈ M) (r : R ∈ M) (y : Y ∈ M) :
    Composed M T K C G R Y ↔ compose T K C R G = Y := by
  have a := m.compose_mem t k c r g
  have u (v : Z) : v ∈ compose T K C R G ↔
      ∃ i ∈ T, ∃ y ∈ C, v = pair i y ∧ ∃ z ∈ K, pair i z ∈ R ∧ pair z y ∈ G := by
    exact mem_pairSep
  constructor
  · intro d
    exact ZFSet.ext fun v =>
      ⟨fun i => (d _ (m.trans _ a i)).mpr ((u v).mp i),
      fun i => (u v).mpr ((d _ (m.trans _ y i)).mp i)⟩
  rintro rfl
  exact fun _ _ => u _

theorem transported (m : ModelsZF M) (t : T ∈ M) (k : K ∈ M) (c : C ∈ M)
    (g : G ∈ M) (h : D ∈ M) :
    transportRows D T K C G ∈ M ∧ graphOn D (fun R => compose T K C R G) ∈ M := by
  have a : InModel M ![T,K,C,G] := by intro i; fin_cases i; exact t; exact k; exact c; exact g
  let z := fun i : Fin 4 => some (some i)
  have e : Expressible fun M (v : Option (Option (Fin 4)) → Z) =>
      Composed M (v (z 0)) (v (z 1)) (v (z 2)) (v (z 3)) (v (some none)) (v none) := by
    unfold Composed; firstOrder
  have f (i) (l : i ∈ D) := m.compose_mem t k c (m.trans _ h l) g
  constructor
  · exact image_in m h _ a e (fun R => compose T K C R G) f
      (fun _ b _ y => composed m t k c g (m.trans _ h b) y)
  have d : Expressible fun M (v : Option (Option (Fin 4)) → Z) =>
      ∃ y ∈ M, v none = pair (v (some none)) y ∧
      Composed M (v (z 0)) (v (z 1)) (v (z 2)) (v (z 3)) (v (some none)) y := by
    unfold Composed; firstOrder
  apply image_in m h _ a d (fun R => pair R (compose T K C R G))
    (fun i l => m.ordered (m.trans _ h l) (f i l))
  intro i l y _
  exact ⟨fun ⟨_,j,p,u⟩ => (congrArg (pair i) ((composed m t k c g (m.trans _ h l) j).mp u)).trans p.symm,
    fun q => ⟨_,f i l,q.symm,(composed m t k c g (m.trans _ h l) (f i l)).mpr rfl⟩⟩

theorem liftRows (m : ModelsZF M) (t : T ∈ M) (l : Cone.Listing M K C f₁)
    (r : Stack M K T K D F) : Stack M K T C (transportRows D T K C (graphOn K f₁))
      (transportSeq D T K C (graphOn K f₁) F) := by
  let g := graphOn K f₁
  let Z₁ := transportRows D T K C g
  let G₁ := graphOn D (fun R => compose T K C R g)
  obtain ⟨u,w⟩ := transported m t l.dom l.cod l.graph r.inside
  have h : IsFunc D Z₁ G₁ := by
    constructor
    · intro a b
      obtain ⟨i,j,rfl⟩ := mem_graphOn.mp b
      exact pair_mem_prod.mpr ⟨j,mem_range.mpr ⟨⟨i,j⟩,rfl⟩⟩
    exact fun x i => ⟨_,pair_graphOn.mpr ⟨i,rfl⟩,fun _ b => (pair_graphOn.mp b).2⟩
  have a : IsFunc K C g := by
    constructor
    · intro x i
      obtain ⟨y,j,rfl⟩ := mem_graphOn.mp i
      exact pair_mem_prod.mpr ⟨j,l.maps _ j⟩
    exact fun x i => ⟨_,pair_graphOn.mpr ⟨i,rfl⟩,fun _ b => (pair_graphOn.mp b).2⟩
  refine ⟨u,m.compose_mem m.omega_mem r.inside u r.graph w,fun _ i => l.club.1 _ i,?_,
    compose_function r.fn h,?_⟩
  · intro R v
    obtain ⟨⟨S,b⟩,rfl⟩ := mem_range.mp v
    refine ⟨compose_function (r.rows _ b).1 a,?_⟩
    intro i v j w x _ y _ o t₁ t₂
    obtain ⟨_,_,x',c,p,e⟩ := pair_mem_compose.mp t₁
    obtain ⟨_,_,y',d,q,f⟩ := pair_mem_compose.mp t₂
    rw [(pair_graphOn.mp e).2,(pair_graphOn.mp f).2]
    exact l.inc _ c _ d ((r.rows _ b).2 _ v _ w _ c _ d o p q)
  intro n m' o R _ S _ v z
  obtain ⟨_,_,_,b,p,e⟩ := pair_mem_compose.mp v
  obtain ⟨_,_,_,d,q,f⟩ := pair_mem_compose.mp z
  obtain rfl := (pair_graphOn.mp e).2
  obtain rfl := (pair_graphOn.mp f).2
  intro i v y _ t₁ j w x _ t₂
  obtain ⟨_,_,y',c,p',e'⟩ := pair_mem_compose.mp t₁
  obtain ⟨_,_,x',d',q',f'⟩ := pair_mem_compose.mp t₂
  rw [(pair_graphOn.mp f').2,(pair_graphOn.mp e').2]
  exact l.inc _ d' _ c (r.lt n m' o _ b _ d p q _ v _ c p' _ w _ d' q')

local notation "T₀" => Ordinal.toZFSet (Order.succ σ)

theorem liftTable (m : ModelsZFC M) (i : I ⊆ M) (l : Cone.Listing M Λ C f₁)
    (r : Table I Λ D E F κ η σ) :
    Table M C (transportRows D T₀ Λ C (graphOn Λ f₁)) E
      (transportSeq D T₀ Λ C (graphOn Λ f₁) F) κ η σ := by
  have w := r.stack
  have z : Stack M Λ T₀ Λ D F := ⟨i w.inside,i w.graph,w.sub,w.rows,w.fn,w.lt⟩
  refine ⟨m,(Omega.closed_iff l.cod).mp l.club,i r.alphabet,i r.length,i r.enum,
    ?_,r.inj,liftRows m.1 (i (up r.model.1 r.length)) l z⟩
  rw [positions_eq m.1 r.model.1 r.alphabet (i r.alphabet)]
  exact r.covers

theorem both (m : ModelsZFC M) (n : ModelsZFC N) (i : ModelsZFC I)
    (a : I ⊆ M) (b : I ⊆ N) (h : Λ ∈ I) (x : Δ ∈ I)
    (z : Omega.Big M κ) (y : Omega.Big N κ) (s : Collapse.Size I (Positions I Δ) σ)
    (o : σ < κ) (c : Omega.Club M κ C) (k : C ∈ N) :
    ∃ D E F, Table M C D E F κ η σ ∧ Table N C D E F κ η σ := by
  have j := big_down a h z
  have q : Omega.Club I κ Λ := by
    refine ⟨h,fun _ i => i,?_,fun _ t _ _ => Ordinal.toZFSet_mem_toZFSet_iff.mpr t⟩
    intro δ t
    have w := (j.limit i.1).succ_lt t
    exact ⟨_,w,Order.lt_succ _,Ordinal.toZFSet_mem_toZFSet_iff.mpr w⟩
  obtain ⟨D,E,F,p⟩ := table_exists i x j q s o
  obtain ⟨f,r⟩ := Cone.listing m z c
  obtain ⟨g,d⟩ := Cone.listing n y ((Omega.closed_iff k).mp ((Omega.closed_iff c.mem).mpr c))
  have e : graphOn Λ f = graphOn Λ g := by
    ext i
    constructor
    · intro u
      obtain ⟨x,v,rfl⟩ := mem_graphOn.mp u
      exact pair_graphOn.mpr ⟨v,rigid r d v⟩
    intro u
    obtain ⟨x,v,rfl⟩ := mem_graphOn.mp u
    exact pair_graphOn.mpr ⟨v,rigid d r v⟩
  exact ⟨_,_,_,liftTable m a r p,by rw [e]; exact liftTable n b d p⟩

end Across
end
end V3Main
