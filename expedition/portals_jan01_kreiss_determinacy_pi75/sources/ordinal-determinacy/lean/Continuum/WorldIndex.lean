import Continuum.ListWorldTests
namespace CanonicalContinuum.Long
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Matrix CanonicalContinuum.Referee
noncomputable section
variable {M N V D K B X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ρ μ : UniversalDet.Ord} {ι : Type}
local notation "Λ" => κ.toZFSet
local notation "Κ" => ρ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
variable {E₀ : Expanded} {L₀ : Language}
local notation "J₀" => E₀.carrier
local notation "K₀" => world V J₀ I

def Index (L₀ : Language) : Forcing.Binary (Fin 1) := fun M v x d =>
  Listing.OrdinalTest d ∧ ∃ X ∈ M, RankTest L₀ M d X ∧ ∃ Y ∈ M, ListsTest M (v 0) X Y ∧
    ∃ B ∈ M, BaseTest M X Y B ∧ ∃ o ∈ M, (∀ z ∈ o, ¬ z = z) ∧ Construct.RelL M B o x

theorem index_code (L₀ : Language) : Forcing.Definable (Index L₀) := by
  intro ι v x d
  unfold Index
  apply Expressible.conj
  · unfold Listing.OrdinalTest; firstOrder
  apply Expressible.bound
  apply Expressible.conj (rank_code _ _ _)
  apply Expressible.bound
  apply Expressible.conj (lists_code _ _ _)
  apply Expressible.bound
  apply Expressible.conj (base_code _ _ _)
  apply Expressible.bound
  apply Expressible.conj
  · firstOrder
  apply Construct.rel_code

theorem index_iff (c : Setup V J₀ I) (h : Search.Code.Describes L₀ V E₀)
    (k : A₀ ∈ V) (l : x ∈ V) :
    Index L₀ V (fun _ => I) x A₀ ↔ x ∈ part V J₀ I α := by
  have m := c.model
  constructor
  · rintro ⟨_,X,a,b,Y,u,t,B,p,r,o,_,e,j⟩
    obtain rfl := (rank_test m h k a).mp b
    obtain rfl := (lists_test m u).mp t
    obtain rfl := (base_test m a u p).mp r
    have eq : o = ∅ := by ext z; exact ⟨fun s => (e _ s rfl).elim,by simp⟩
    subst o
    exact mem_sep.mpr ⟨l,j⟩
  intro j
  have y := c.ranks _ k
  have w := lists_mem m c.width y
  exact ⟨Listing.ordinal_iff.mpr (isOrdinal_toZFSet _),_,y,(rank_test m h k y).mpr rfl,
    _,w,(lists_test m w).mpr rfl,_,c.seed_mem k,(base_test m y w (c.seed_mem k)).mpr rfl,
    _,m.empty,by simp,(mem_sep.mp j).2⟩

def Inner (L₀ : Language) (M I x : Z) := ∃ d ∈ M, Index L₀ M (fun _ => I) x d

theorem inner_code (L₀ : Language) (i x : ι) :
    Expressible (fun M v => Inner L₀ M (v i) (v x)) := by
  unfold Inner
  apply Expressible.bound
  exact index_code L₀ (fun _ => some i) (some x) none

theorem inner_iff (c : Setup V J₀ I) (h : Search.Code.Describes L₀ V E₀)
    (l : x ∈ V) : Inner L₀ V I x ↔ x ∈ K₀ := by
  rw [in_world]
  constructor
  · rintro ⟨d,k,t⟩
    have o := Listing.ordinal_iff.mp t.1
    have g := o.toZFSet_rank_eq
    exact ⟨_,g.symm ▸ k,(index_iff c h (g.symm ▸ k) l).mp (g.symm ▸ t)⟩
  rintro ⟨_,k,u⟩
  exact ⟨_,k,(index_iff c h k l).mpr u⟩

theorem capture (c : Setup V J₀ I) (h : Search.Code.Describes L₀ V E₀)
    (a : A ∈ V) : ∃ α : UniversalDet.Ord, α.toZFSet ∈ V ∧
    ∀ x ∈ A, x ∈ K₀ → x ∈ part V J₀ I α := by
  have m := c.model
  obtain ⟨T,t,s⟩ := Forcing.collection m a (index_code L₀)
    (show InModel V (fun _ : Fin 1 => I) from fun _ => c.width)
  refine ⟨_,m.rankOrdinal t,?_⟩
  intro x i u
  have v := m.trans _ a i
  obtain ⟨d,k,p⟩ := s x i ((inner_iff c h v).mpr u)
  have e := (Listing.ordinal_iff.mp p.1).toZFSet_rank_eq
  have r : d.rank.toZFSet ∈ V := e.symm ▸ m.trans _ t k
  have g := (index_iff c h r v).mp (by rwa [e])
  exact c.monotone r (m.rankOrdinal t) (rank_lt_of_mem k).le g

end
end CanonicalContinuum.Long
