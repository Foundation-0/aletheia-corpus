import V3Main.ClubFind
import V3Transfer.Narrow
import Foundations.HullRules
namespace V3Main
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Limit.Packing UniversalDet.MitchellChoice UniversalDet.Companion
open CanonicalContinuum CanonicalContinuum.Collapse CanonicalContinuum.Definition
variable {D W G M P R B C X A I J F S H K p q r x y z i j t k a b : Z}
variable {α β γ δ κ ε η : UniversalDet.Ord} {Ω : Cardinal.{0}}
local notation "Ω₀" => Ordinal.omega0

open CanonicalContinuum.Arithmetic CanonicalContinuum.Matrix CanonicalContinuum.Labels
open V3Reflection UniversalDet.OrdinalDefinition
variable {T Y c : Z}
open UniversalDet.Search.Code.Small CanonicalContinuum.Long
variable {L E U V q₀ : Z}
local notation "w₀" => omegaZ

open Tracks

open CanonicalContinuum.Gap CanonicalContinuum.Coding UniversalDet.Foundations.Levy

variable {P₁ P₂ : Z → Prop}


open UniversalDet.Foundations UniversalDet.Foundations.Tower
variable {O : Z}

open V3Transfer

def ClubRow (M w K R i F : Z) : Prop := ∀ L ∈ M, (∀ x ∈ L, x ∈ K) → (∀ x ∈ w, x ∈ L) →
    (∃ E ∈ M, IsFunc w L E ∧ ∀ x ∈ L, ∃ i ∈ w, pair i x ∈ E) →
    (∀ n ∈ w, ∀ p ∈ M, (∃ i ∈ w, IsFunc i L p) → ∀ a ∈ K,
       (∃ t ∈ M, t = pair n p ∧ pair t a ∈ F) → a ∈ L) → pair i L ∈ R

def ClubTest (M w K R i : Z) : Prop :=
    ∃ X ∈ M, (∀ p ∈ M, p ∈ X ↔ ∃ n ∈ w, IsFunc n K p) ∧
    ∃ Y ∈ M, (∀ x ∈ M, x ∈ Y ↔ ∃ n ∈ w, ∃ p ∈ X, x = pair n p) ∧
    ∃ F ∈ M, IsFunc Y K F ∧ ClubRow M w K R i F

theorem club_code {ι : Type} (w k r i : ι) :
    Expressible (fun M v => ClubTest M (v w) (v k) (v r) (v i)) := by
  unfold ClubTest ClubRow
  firstOrder

theorem pos_iff (m : ModelsZF M) (k : K ∈ M) :
    p ∈ Positions M K ↔ ∃ n ∈ w₀, IsFunc n K p := by
  refine ⟨fun t => (mem_sep.mp t).2,?_⟩
  rintro ⟨n,h,b⟩
  obtain ⟨n,rfl⟩ := omegaZ_cases h
  exact (mem_sep.mp (Referee.fixed_of m k b)).1

theorem row_iff (m : ModelsZF M) : ClubRow M w₀ K R i F ↔
    ∀ L, Small M K L → Closed M K F L → pair i L ∈ R := by
  constructor
  · intro h L l c
    apply h L l.mem (fun _ x => l.sub x) (fun _ x => l.omega x) (l.onto m)
    rintro n b p _ e x a ⟨_,_,rfl,t⟩
    exact c n b p ((pos_iff m l.mem).mpr e) x a t
  rintro d L l s o ⟨E,e,u,w⟩ c
  apply d L ⟨l,fun _ x => s _ x,fun _ x => o _ x,_,e,isFunc_unique u,w⟩
  intro n b p h x a t
  have q := m.trans _ (positions_in m l) h
  exact c n b p q ((pos_iff m l).mp h) x a ⟨_,m.ordered (m.trans _ m.omega_mem b) q,rfl,t⟩

theorem club_iff (m : ModelsZF M) (k : K ∈ M) :
    ClubTest M w₀ K R i ↔ Club M K (fun L => pair i L ∈ R) := by
  have u := positions_in m k
  have v := m.product m.omega_mem u
  constructor
  · rintro ⟨X,x,d,Y,y,e,F,f,t,c⟩
    have hx : X = Positions M K := by
      ext p
      exact ⟨fun b => (pos_iff m k).mpr ((d p (m.trans _ x b)).mp b),
        fun b => (d _ (m.trans _ u b)).mpr ((pos_iff m k).mp b)⟩
    subst X
    have hy : Y = prod w₀ (Positions M K) := by
      ext p
      exact ⟨fun b => mem_prod.mpr ((e p (m.trans _ y b)).mp b),
        fun b => (e _ (m.trans _ v b)).mpr (mem_prod.mp b)⟩
    subst Y
    exact ⟨_,f,t,(row_iff m).mp c⟩
  rintro ⟨F,f,t,c⟩
  exact ⟨_,u,fun _ _ => pos_iff m k,_,v,fun _ _ => mem_prod,_,f,t,(row_iff m).mpr c⟩

theorem snoc_cancel (h : snoc w₀ K p a q) (g : snoc w₀ K r b q) :
    p = r ∧ a = b := by
  obtain ⟨i,f,rfl⟩ := snoc_iff.mp h
  obtain ⟨j,t,e⟩ := snoc_iff.mp g
  have aux {i j : ℕ} {a b p r : Z} (g : IsFunc (natZ j) K r)
      (v : insert (pair (natZ i) a) p = insert (pair (natZ j) b) r) : i ≤ j := by
    have u : pair (natZ i) a ∈ insert (pair (natZ j) b) r := v ▸ mem_insert _ _
    rcases mem_insert_iff.mp u with u|u
    · have eq := (pair_inj.mp u).1
      simpa [natZ] using le_of_eq eq
    exact Nat.le_of_lt (natZ_lt.mp (pair_mem_prod.mp (g.1 u)).1)
  have l := Nat.le_antisymm (aux t e) (aux f e.symm)
  subst j
  have ab : a = b := by
    have u : pair (natZ i) a ∈ insert (pair (natZ i) b) r := e ▸ mem_insert _ _
    rcases mem_insert_iff.mp u with u|u
    · exact (pair_inj.mp u).2
    exact (Nat.lt_irrefl i (natZ_lt.mp (pair_mem_prod.mp (t.1 u)).1)).elim
  subst b
  have sub {p r : Z} (f : IsFunc (natZ i) K p)
      (h : insert (pair (natZ i) a) p = insert (pair (natZ i) a) r) : p ⊆ r := by
    intro z k
    have w := mem_insert_of_mem (pair (natZ i) a) k
    rw [h] at w
    rcases mem_insert_iff.mp w with rfl|w
    · exact (Nat.lt_irrefl i (natZ_lt.mp (pair_mem_prod.mp (f.1 k)).1)).elim
    exact w
  exact ⟨ZFSet.ext fun _ => ⟨fun l => sub f e l,fun l => sub t e.symm l⟩,rfl⟩

def ops (M K : Z) := book M (prod w₀ (Positions M K)) K

theorem ops_mem (m : ModelsZF M) (k : K ∈ M) : ops M K ∈ M :=
  book_mem m (m.product m.omega_mem (positions_in m k)) k

def Read (M w K T O A d y : Z) := ∀ n ∈ w, ∀ q ∈ T, d = pair n q →
   ∀ x ∈ K, ∀ F ∈ O, pair x F ∈ A → ∀ p ∈ T, snoc w K p x q →
      ∀ u ∈ M, u = pair n p → pair u y ∈ F

open UniversalDet.Boundary
theorem pickRead (m : ModelsZFC M) (k : K ∈ M) (s : w₀ ⊆ K) (a : A ∈ M) (u : UniqueValues A) :
    ∃ G ∈ M, IsFunc (prod w₀ (Positions M K)) K G ∧
       ∀ d y, pair d y ∈ G → Read M w₀ K (Positions M K) (ops M K) A d y := by
  have w := m.1.omega_mem
  have t := positions_in m.1 k
  have o := ops_mem m.1 k
  apply V3Transfer.choose m (m.1.product w t) k
  · have j : InModel M ![w₀,K,Positions M K,ops M K,A] := by
      intro i; fin_cases i <;> first | exact w | exact k | exact t | exact o | exact a
    have d : Expressible fun N (v : Option Unit ⊕ Fin 5 → Z) =>
        Read N (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3)) (v (.inr 4))
          (v (.inl (some ()))) (v (.inl none)) := by unfold Read snoc; firstOrder
    obtain ⟨p,b⟩ := d
    refine ⟨Fin 5,inferInstance,_,j,p,?_⟩
    intro v g
    exact b M m.1.trans _ (Sum.elim v _) (by rintro (i|i); exact g i; exact j i)
  intro d h
  obtain ⟨n,b,q,_,rfl⟩ := mem_prod.mp h
  by_cases l : ∃ x ∈ K, ∃ F ∈ ops M K, pair x F ∈ A ∧
      ∃ p ∈ Positions M K, snoc w₀ K p x q
  · obtain ⟨x,_,F,i,g,p,z,e⟩ := l
    have f := (book_iff.mp i).2
    obtain ⟨y,v,_⟩ := f.2 _ (pair_mem_prod.mpr ⟨b,z⟩)
    refine ⟨y,(pair_mem_prod.mp (f.1 v)).2,?_⟩
    rintro n' _ q' _ j x' _ F' _ g' p' _ e' _ _ rfl
    obtain ⟨rfl,rfl⟩ := pair_inj.mp j
    obtain ⟨rfl,rfl⟩ := snoc_cancel e e'
    exact u g g' ▸ v
  refine ⟨_,s (natZ_in_omega 0),?_⟩
  rintro n' _ q' _ j x i F e g p z v
  obtain ⟨rfl,rfl⟩ := pair_inj.mp j
  exact (l ⟨_,i,_,e,g,_,z,v⟩).elim

theorem combine (m : ModelsZFC M) (k : K ∈ M) (s : w₀ ⊆ K) (a : A ∈ M) (u : UniqueValues A) :
    Club M K (fun L => ∀ x ∈ L, ∀ F ∈ ops M K, pair x F ∈ A → Closed M K F L) := by
  obtain ⟨G,g,t,d⟩ := pickRead m k s a u
  refine ⟨G,g,t,?_⟩
  intro L l c x b F i v n w p z y _ h
  obtain ⟨j,r,e⟩ := (pos_iff m.1 l.mem).mp z
  obtain ⟨j,rfl⟩ := omegaZ_cases r
  let q := insert (pair (natZ j) x) p
  have f := OrdinalDefinition.extend e b
  have f' := changeTarget l.sub f
  have z' : q ∈ Positions M K := (pos_iff m.1 k).mpr ⟨_,natZ_in_omega _,f'⟩
  have z'' : q ∈ Positions M L := (pos_iff m.1 l.mem).mpr ⟨_,natZ_in_omega _,f⟩
  obtain ⟨r,hq,_⟩ := t.2 _ (pair_mem_prod.mpr ⟨w,z'⟩)
  have r₀ := c n w q z'' r (pair_mem_prod.mp (t.1 hq)).2 hq
  have p₀ := changeTarget l.sub e
  have v₀ := m.1.ordered (m.1.trans _ m.1.omega_mem w) (m.1.trans _ (positions_in m.1 l.mem) z)
  have eq := d _ _ hq n w q z' rfl x (l.sub b) F i v p
    ((pos_iff m.1 k).mpr ⟨_,natZ_in_omega _,p₀⟩) (snoc_iff.mpr ⟨j,p₀,rfl⟩) _ v₀ rfl
  exact isFunc_unique (book_iff.mp i).2 eq h ▸ r₀

theorem Club.meet (c : Club M K P₁) (d : Club M K P₂) (m : ModelsZFC M)
    (k : K ∈ M) (s : w₀ ⊆ K) : Club M K (fun L => P₁ L ∧ P₂ L) := by
  obtain ⟨F,f,u,h⟩ := c
  obtain ⟨G,g,v,e⟩ := d
  let A : Z := {pair (natZ 0) F,pair (natZ 1) G}
  have a : A ∈ M := m.1.pair _ (m.1.ordered (m.1.trans _ m.1.omega_mem (natZ_in_omega _)) f)
    _ (m.1.ordered (m.1.trans _ m.1.omega_mem (natZ_in_omega _)) g)
  have q : UniqueValues A := by
    intro x y z i j
    rcases mem_pair.mp i with hi|hi <;> rcases mem_pair.mp j with hj|hj <;>
      obtain ⟨li,vi⟩ := pair_inj.mp hi <;> obtain ⟨lj,vj⟩ := pair_inj.mp hj
    · exact vi.trans vj.symm
    · exact (Nat.zero_ne_one (natZ_inj.mp (li.symm.trans lj))).elim
    · exact (Nat.zero_ne_one (natZ_inj.mp (lj.symm.trans li))).elim
    exact vi.trans vj.symm
  apply (combine m k s a q).mono
  intro L l p
  exact ⟨h L l (p _ (l.omega (natZ_in_omega 0)) F (book_iff.mpr ⟨f,u⟩) (mem_pair.mpr (.inl rfl))),
    e L l (p _ (l.omega (natZ_in_omega 1)) G (book_iff.mpr ⟨g,v⟩) (mem_pair.mpr (.inr rfl)))⟩

theorem Club.constant (m : ModelsZFC M) (k : K ∈ M) (_s : w₀ ⊆ K) (a : x ∈ K) :
    Club M K (fun L => x ∈ L) := by
  have i := m.1.trans _ k a
  obtain ⟨F,f,u,b⟩ := V3Transfer.choose m (m.1.product m.1.omega_mem (positions_in m.1 k))
    k (f := fun _ y => y = x) (by unfold Pred₂; zf) (fun _ _ => ⟨_,a,rfl⟩)
  have e (Y : Z) : IsFunc (natZ 0) Y ∅ := by
    constructor
    · exact fun _ t => (notMem_empty _ t).elim
    intro j h
    obtain ⟨n,v,_⟩ := natZ_cases h
    omega
  have q (Y : Z) (h : Y ∈ M) := (pos_iff m.1 h).mpr ⟨_,natZ_in_omega _,e Y⟩
  refine ⟨_,f,u,?_⟩
  intro L l c
  obtain ⟨y,v,_⟩ := u.2 _ (pair_mem_prod.mpr ⟨natZ_in_omega 0,q _ k⟩)
  exact b _ _ v ▸ c _ (natZ_in_omega 0) _ (q _ l.mem) _ (pair_mem_prod.mp (u.1 v)).2 v

theorem rows (m : ModelsZFC M) (k : K ∈ M) (r : R ∈ M) (j : J ∈ M)
    (v : ∀ i ∈ J, Club M K (fun L => pair i L ∈ R)) :
    ∃ A ∈ M, IsFunc J (ops M K) A ∧ ∀ i F, pair i F ∈ A → ClubRow M w₀ K R i F := by
  apply V3Transfer.choose m j (ops_mem m.1 k)
  · have a : InModel M ![w₀,K,R] := by
      intro i; fin_cases i <;> first | exact m.1.omega_mem | exact k | exact r
    have d : Expressible fun N (v : Option Unit ⊕ Fin 3 → Z) =>
        ClubRow N (v (.inr 0)) (v (.inr 1)) (v (.inr 2))
          (v (.inl (some ()))) (v (.inl none)) := by unfold ClubRow; firstOrder
    obtain ⟨p,b⟩ := d
    refine ⟨Fin 3,inferInstance,_,a,p,?_⟩
    intro v g
    exact b M m.1.trans _ (Sum.elim v _) (by rintro (i|i); exact g i; exact a i)
  intro i b
  obtain ⟨F,f,g,h⟩ := v i b
  exact ⟨F,book_iff.mpr ⟨f,g⟩,(row_iff m.1).mpr h⟩

theorem Club.countable (m : ModelsZFC M) (k : K ∈ M) (s : w₀ ⊆ K) (r : R ∈ M)
    (j : J ∈ M) (a : Lists M w₀ J) (v : ∀ i ∈ J, Club M K (fun L => pair i L ∈ R)) :
    Club M K (fun L => ∀ i ∈ J, pair i L ∈ R) := by
  obtain ⟨A,h,u,e⟩ := rows m k r j v
  obtain ⟨E,z,b,w⟩ := a
  have t := m.1.compose_mem m.1.omega_mem j (ops_mem m.1 k) z h
  have q : UniqueValues (compose w₀ J (ops M K) E A) := by
    intro x y z i j
    obtain ⟨_,_,_,_,f,g⟩ := pair_mem_compose.mp i
    obtain ⟨_,_,_,_,f',g'⟩ := pair_mem_compose.mp j
    exact isFunc_unique u g (b f f' ▸ g' : pair _ z ∈ A)
  apply (combine m k s t q).mono
  intro L l p i d
  obtain ⟨x,o,y⟩ := w _ d
  obtain ⟨F,c,_⟩ := u.2 _ d
  have g := (pair_mem_prod.mp (u.1 c)).2
  exact (row_iff m.1).mp (e _ _ c) L l
    (p x (l.omega o) F g (pair_mem_compose.mpr ⟨o,g,_,d,y,c⟩))

theorem Club.diagonal (m : ModelsZFC M) (k : K ∈ M) (s : w₀ ⊆ K) (r : R ∈ M)
    (j : J ∈ M) (_a : J ⊆ K) (v : ∀ i ∈ J, Club M K (fun L => pair i L ∈ R)) :
    Club M K (fun L => ∀ i ∈ J, i ∈ L → pair i L ∈ R) := by
  obtain ⟨A,h,u,e⟩ := rows m k r j v
  apply (combine m k s h (isFunc_unique u)).mono
  intro L l p i d o
  obtain ⟨F,c,_⟩ := u.2 _ d
  exact (row_iff m.1).mp (e _ _ c) L l (p i o F (pair_mem_prod.mp (u.1 c)).2 c)

end
end V3Main
