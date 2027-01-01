import V3Reflection.Reflection
import V3Main.Ambient
namespace V3Reflection
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open UniversalDet.OrdinalDefinition CanonicalContinuum.Definition
open CanonicalContinuum CanonicalContinuum.Labels
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u v : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "W₀" => omegaZ
local notation "Ω₀" => Ordinal.omega0
local notation "T₀" => Fixed M x

open UniversalDet.Boundary (numTable num num_eq)
open CanonicalContinuum.Arithmetic CanonicalContinuum.OwnMoves CanonicalContinuum.Obstruction
local notation "V₀" => localWorld M L x
local notation "Z₀" => observed M L x

def Weave (M w T u v r : Z) :=
  ∀ i ∈ w, ∃ a ∈ w, ∃ b ∈ w, ∃ c ∈ w, pair i a ∈ u ∧ pair i b ∈ v ∧
    pair i c ∈ r ∧ Triple M T a b c

theorem weave (m : ModelsZF M) (p q z : Stream) :
    Weave M W₀ (numTable M) (playZ p) (playZ q) (playZ z) ↔ zipped p q = z := by
  constructor
  · intro h
    funext n
    obtain ⟨_,a,_,b,_,_,t,u,v,s⟩ := h _ (natZ_in_omega n)
    obtain rfl := (at_nat _ _).mp t
    obtain rfl := (at_nat _ _).mp u
    obtain rfl := (at_nat _ _).mp v
    have r := (triple m a b).mp s
    rw [← Stronger.Cone.val_spec (p n),← Stronger.Cone.val_spec (q n),num_eq m] at r
    exact Subtype.ext r
  rintro rfl i a
  obtain ⟨n,rfl⟩ := omegaZ_cases a
  refine ⟨_,(p n).property,_,(q n).property,_,(zipped p q n).property,(at_nat _ _).mpr rfl,
    (at_nat _ _).mpr rfl,(at_nat _ _).mpr rfl,(triple m (p n).property (q n).property).mpr ?_⟩
  rw [← Stronger.Cone.val_spec (p n),← Stronger.Cone.val_spec (q n),num_eq m]
  rfl

theorem zipped_inj {p q u v : Stream} (e : zipped p q = zipped u v) : p = u ∧ q = v := by
  have d (n) := Nat.pair_eq_pair.mp (natZ_inj.mp (show natZ _ = natZ _ from
    congrArg Subtype.val (congrFun e n)))
  exact ⟨funext fun n => Stronger.Cone.val_inj (d n).1,funext fun n => Stronger.Cone.val_inj (d n).2⟩

def PacksSection (M w T Y x A D : Z) :=
  ∀ v ∈ Y, v ∈ D ↔ ∃ z ∈ Y, Weave M w T x v z ∧ z ∈ A

theorem packs_iff (m : ModelsZF M) (h : Ideal M Y) {p : Stream} (a : playZ p ∈ Y) :
    PacksSection M W₀ (numTable M) Y (playZ p) A D ↔
      ∀ q : Stream, playZ q ∈ Y → (playZ q ∈ D ↔ playZ (zipped p q) ∈ A) := by
  have eq (q : Stream) (k : playZ q ∈ Y) :
      (∃ z ∈ Y, Weave M W₀ (numTable M) (playZ p) (playZ q) z ∧ z ∈ A) ↔
      playZ (zipped p q) ∈ A := by
    constructor
    · rintro ⟨z,j,u,t⟩
      obtain ⟨z,_,rfl⟩ := as_play (h.sub j)
      rwa [(weave m _ _ _).mp u]
    exact fun i => ⟨_,h.zip a k,(weave m _ _ _).mpr rfl,i⟩
  constructor
  · exact fun u q k => (u _ k).trans (eq q k)
  intro d v k
  obtain ⟨q,_,rfl⟩ := as_play (h.sub k)
  exact (d q k).trans (eq q k).symm

def diagonal (M L Y F : Z) := Y.sep fun z =>
  ∃ u ∈ Y, ∃ v ∈ Y, Weave M W₀ (numTable M) u v z ∧
    ∃ a ∈ M, a = pair L u ∧ ∃ D ∈ M, pair a D ∈ F ∧ v ∈ D

theorem diagonal_pool (m : ModelsZF M) (l : L ∈ M) (b : Y ∈ M) (f : OD M F) :
    diagonal M L Y F ∈ pool M L Y := by
  let P := fun M (v : Option (Fin 5) → Z) => v none ∈ v (some 0) ∧
    ∃ u ∈ v (some 0), ∃ y ∈ v (some 0), Weave M (v (some 1)) (v (some 2)) u y (v none) ∧
    ∃ a ∈ M, a = pair (v (some 3)) u ∧ ∃ D ∈ M, pair a D ∈ v (some 4) ∧ y ∈ D
  have c : Expressible P := by unfold P Weave Triple;firstOrder
  have d := right_def m l b
  refine pool_iff.mpr ⟨sep_subset,Def.subsets m d sep_subset c ![Y,W₀,numTable M,L,F] ?_
    (by intro y _;rw [diagonal,mem_sep];rfl)⟩
  intro j; fin_cases j;exact d;exact omega_def m;exact plain (table_def m)
  exact left_def m l b;exact plain f

theorem od_table (m : ModelsZF M) (i : x ∈ M) (h : Def M (Params {x}) D) :
    ∃ F, OD M F ∧ ∀ E ∈ M, pair x E ∈ F ↔ E = D := by
  obtain ⟨S,d,r⟩ := single_rule m h
  have k := m.pair _ i _ h.1
  have a := rank_def m (m.rankOrdinal k)
  have f := Parameters.pairs m a a d
  have g : x ∈ rankIn M ({x,D} : Z).rank := rankIn_iff.mpr
    ⟨i,rank_lt_of_mem (show x ∈ ({x,D} : Z) by simp)⟩
  have w : D ∈ rankIn M ({x,D} : Z).rank := rankIn_iff.mpr
    ⟨h.1,rank_lt_of_mem (show D ∈ ({x,D} : Z) by simp)⟩
  refine ⟨_,od_iff.mpr f,fun E e => ?_⟩
  rw [pair_filterPairs,r E e]
  exact ⟨And.right,by rintro rfl;exact ⟨pair_mem_prod.mpr ⟨g,w⟩,rfl⟩⟩

theorem diagonal_at (m : ModelsZF M) (l : L ∈ M) (h : Ideal M Y) {p q : Stream}
    (a : playZ p ∈ Y) (b : playZ q ∈ Y) (e : D ∈ M)
    (f : ∀ E ∈ M, pair (pair L (playZ p)) E ∈ F ↔ E = D) :
    playZ (zipped p q) ∈ diagonal M L Y F ↔ playZ q ∈ D := by
  constructor
  · intro j
    obtain ⟨_,u,y,v,k,g,_,_,rfl,T,t,r,w⟩ := mem_sep.mp j
    obtain ⟨u,_,rfl⟩ := as_play (h.sub y)
    obtain ⟨v,_,rfl⟩ := as_play (h.sub k)
    obtain ⟨rfl,rfl⟩ := zipped_inj ((weave m _ _ _).mp g)
    rwa [← (f _ t).mp r]
  intro j
  exact mem_sep.mpr ⟨h.zip a b,_,a,_,b,(weave m _ _ _).mpr rfl,_,
    m.ordered l (word.mp (h.sub a)).1,rfl,_,e,(f _ e).mpr rfl,j⟩

theorem sections_mem (m : ModelsZF T) (h : Y ∈ T) (i : x ∈ T) (a : A ∈ T) :
    filterPairs (prod A (space T Y)) (PacksSection T W₀ (numTable T) Y x) ∈ T := by
  let w := fun j : Fin 4 => some (some (some j))
  let P := fun M (v : Forcing.Three (Fin 4) → Z) =>
    PacksSection M (v (w 0)) (v (w 1)) (v (w 2)) (v (w 3)) (v (some none)) (v none)
  have d : Expressible P := by unfold P PacksSection Weave Triple; firstOrder
  have e : InModel T ![W₀,numTable T,Y,x] := by
    intro j;fin_cases j;exact m.omega_mem;exact Boundary.table_mem m;exact h;exact i
  exact Long.filter_in m (m.product a (m.power _ h)) d e (fun _ _ _ => Iff.rfl)

theorem section_onto (m : ModelsZF M) (l : L ∈ M) (i : x ∈ reals M)
    (a : Ideal V₀ Y) (b : x ∈ Y) : Lists V₀ (pool M L Y) (space V₀ Y) := by
  have v := (word.mp i).1
  have t := (local_zfc m l v).1
  have u := pool_mem m l v a.mem
  have k : Ideal M Y := ⟨Parameters.sub a.mem,(fun _ h =>
    (observed_ideal m l v).sub (a.sub h)),a.nonempty,a.down,a.direct⟩
  refine ⟨_,sections_mem t a.mem (t.trans _ a.mem b) u,?_,?_⟩
  · intro A D E d e
    obtain ⟨p,g⟩ := pair_filterPairs.mp d
    obtain ⟨q,f⟩ := pair_filterPairs.mp e
    ext z
    exact ⟨fun j => (f _ ((in_space.mp (pair_mem_prod.mp p).2).1 j)).mpr
      ((g _ ((in_space.mp (pair_mem_prod.mp p).2).1 j)).mp j),
      fun j => (g _ ((in_space.mp (pair_mem_prod.mp q).2).1 j)).mpr
      ((f _ ((in_space.mp (pair_mem_prod.mp q).2).1 j)).mp j)⟩
  intro D d
  have z := (in_space.mp d).2
  obtain ⟨F,f,r⟩ := od_table m (m.ordered l v) (Parameters.definable m z)
  have y := diagonal_pool m l k.mem f
  refine ⟨_,y,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨y,d⟩,?_⟩⟩
  obtain ⟨p,_,rfl⟩ := as_play i
  exact (packs_iff t a b).mpr fun q j => (diagonal_at m l k b j (Parameters.sub z) r).symm

theorem counting (m : ModelsZF M) (l : L ∈ M) (i : x ∈ reals M)
    (a : Ideal V₀ Y) (b : x ∈ Y) (ia : α.toZFSet ∈ V₀) (g : Ω₀ ≤ α)
    (s : EqualSize V₀ α.toZFSet Y) (n : Next V₀ α β) (d : FamilyWins M L Y) :
    EqualSize V₀ β.toZFSet (space V₀ α.toZFSet) := by
  have v := (word.mp i).1
  have t := local_zfc m l v
  have u := pool_mem m l v a.mem
  apply V3Main.power_transport t ia n u a.mem s _ (section_onto m l i a b)
  obtain ⟨_,f,⟨h,k⟩,_⟩ := s
  exact compare_bound t a u (fun _ j => (pool_iff.mp j).1) ia g n ⟨_,f,isFunc_unique h,k⟩
    (fun _ j _ k => d _ (pool_duel m l (Parameters.sub a.mem) j k))

end
end V3Reflection
