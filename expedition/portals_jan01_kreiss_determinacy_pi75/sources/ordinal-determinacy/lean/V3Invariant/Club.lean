import V3Invariant.Project
namespace V3Invariant
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Search.Code.Small UniversalDet.Foundations
open UniversalDet.Foundations.Berkeley UniversalDet.Successor UniversalDet.Search.Code.Collapse
open CanonicalContinuum
noncomputable section
variable {M V X Y D A P R G H K W B C t p a x : Z} {κ δ η α β : UniversalDet.Ord}

open Foundation Descriptive
variable {T U Ω Θ α₀ : Z}

open CanonicalContinuum.Labels CanonicalContinuum.Definition
variable {ι τ : Type} {L S F Z₀ : Z} {φ : Form ι} {n : ℕ} {j : Z → Z}
open Boundary
variable {γ : UniversalDet.Ord} {Y₀ : Z}
variable {q u y z b i l : Z}

open Measure
variable {E R₀ F₀ : Z}
local notation "Λ" => κ.toZFSet
open TA
open CanonicalContinuum.Coding
variable {Z' : Z}
local notation "Δ" => δ.toZFSet

open Limit.Packing CanonicalContinuum.ChainCondition
open CanonicalContinuum.Referee CanonicalContinuum.Low
variable {r g Q E₀ : Z}
local notation "P₀" => levy κ
local notation "R₁" => reverse P₀
local notation "Ω₀" => Ordinal.omega0
open FiniteSupport OwnMoves OwnMoves.CofIndex
namespace Clubs
variable {ν : UniversalDet.Ord}
local notation "Ν" => ν.toZFSet


def sample (D K S : Z) := (CountableIn D K).sep fun b=>⋃₀ b ∈ S

theorem sample_test (m : ModelsZF D) (h : S ∈ D) (t : b ∈ D) :
    (∃ y ∈ S, ∀ z ∈ D, z ∈ y ↔ ∃ x ∈ b, z ∈ x) ↔ ⋃₀ b ∈ S := by
  refine ⟨?_,fun e=>⟨_,e,fun _ _=>mem_sUnion⟩⟩
  rintro ⟨y,i,l⟩
  have e : y = ⋃₀ b := by
    ext z
    exact ⟨fun j=>mem_sUnion.mpr ((l _ (m.trans _ (m.trans _ h i) j)).mp j),
      fun j=>(l _ (m.trans _ (m.union _ t) j)).mpr (mem_sUnion.mp j)⟩
  rwa [← e]

theorem sample_mem (m : ModelsZF D) (k : K ∈ D) (s : S ∈ D) :
    sample D K S ∈ TA.powers D (CountableIn D K) := by
  have e : Expressible (fun D (v : Option (Fin 1) → Z) =>
      ∃ y ∈ v (some 0), ∀ z ∈ D, z ∈ y ↔ ∃ x ∈ v none, z ∈ x) := by firstOrder
  have l := countable_in m k
  have t := e.sep m l (fun _=>S) (fun _=>s)
  have b : sample D K S = (CountableIn D K).sep (fun b=>
      ∃ y ∈ S, ∀ z ∈ D, z ∈ y ↔ ∃ x ∈ b, z ∈ x) := by
    ext x
    rw [sample,mem_sep,mem_sep]
    exact and_congr_right fun a=>(sample_test m s (m.trans _ l a)).symm
  exact TA.mem_powers.mpr ⟨b.symm ▸ t,sep_subset⟩

theorem dichotomy (d : Situation M) (w : Weak.Universal (J M)) (k : K ∈ J M)
    (s : S ∈ J M) :
    ∃ C, ClosedUnbounded M K C ∧ ((∀ b ∈ C, ⋃₀ b ∈ S) ∨ ∀ b ∈ C, ⋃₀ b ∉ S) := by
  have m := d.inner.zf
  have r := sample_mem m k s
  have u := TA.quasi_ultra m (dc d.m d.cnt d.u) w k
  rcases u.measure.decides _ r with h|h
  · obtain ⟨C,c,b⟩ := (d.quasi w k r).mp h
    exact ⟨C,c,Or.inl (fun _ i=>(mem_sep.mp (b i)).2)⟩
  have q := TA.mem_powers.mpr ⟨m.difference (countable_in m k) (TA.mem_powers.mp r).1,
    fun _ i=>(mem_sdiff.mp i).1⟩
  obtain ⟨C,c,b⟩ := (d.quasi w k q).mp h
  exact ⟨C,c,Or.inr (fun _ i j=>(mem_sdiff.mp (b i)).2
    (mem_sep.mpr ⟨(mem_sdiff.mp (b i)).1,j⟩))⟩

end Clubs
variable {ν : UniversalDet.Ord}
local notation "Ν" => ν.toZFSet

theorem I.ordinal_club (d : Situation M) (w : Weak.Universal (J M))
    (a : IsPayoff (J M) Two A) (h : S ∈ I M A)
    (u : Ν ∈ M) (l : Order.IsSuccLimit ν) (o : ¬ Omega.CofOmega M ν) :
    ∃ C, Omega.Club M ν C ∧ (C ⊆ S ∨ ∀ α ∈ C, α ∉ S) := by
  obtain ⟨K,r⟩ := OwnMoves.index_exists d.m.1 u (isOrdinal_toZFSet ν) ((Limit.noLast_iff _).mpr l)
  obtain ⟨κ,e⟩ : ∃ κ : UniversalDet.Ord, κ.toZFSet = K :=
    ⟨_,r.ordinal.toZFSet_rank_eq⟩
  rw [← e] at r
  have k := Clubs.big r o
  have c := control d.m d.cnt k
  obtain ⟨G,g,_⟩ := c.base.through d.cnt (UniversalDet.Search.Code.Collapse.top κ).1
  let v : Geology.Ground M (extension M G) := ⟨d.m,_,_,_,c.base,g,rfl⟩
  have p := d.up v
  obtain ⟨B,i⟩ := d.interpret a v
  have t : S ∈ J (extension M G) := Parameters.sub ((mem_sep.mp h).2 v i)
  obtain ⟨C,y,z⟩ := Clubs.dichotomy p (ta d.m d.cnt d.u w v)
    (p.inner.ordinals _ (v.sub u) (isOrdinal_toZFSet _)) t
  obtain ⟨F,f⟩ := r.cofinal
  obtain ⟨D,b,s⟩ := Clubs.project r f p.m v.sub (collapsed d.m d.cnt k g) y
  obtain ⟨E,v',q⟩ := pull d.m k c g b
  refine ⟨_,Clubs.images r f v',?_⟩
  have e' (x : Z) (x' : x ∈ Clubs.Images Ν F E) : ∃ b ∈ C, ⋃₀ b = x := by
    obtain ⟨u,i,j,p⟩ := mem_sep.mp x'
    exact s _ (q j) _ u p
  rcases z with j|j
  · left
    intro x x'
    obtain ⟨b,t,rfl⟩ := e' _ x'
    exact j _ t
  right
  intro x x'
  obtain ⟨b,t,rfl⟩ := e' _ x'
  exact j _ t

theorem I.every_club (d : Situation M) (w : Weak.Universal (J M))
    (a : IsPayoff (J M) Two A) (h : S ∈ I M A)
    (v : Geology.Ground M V) (u : Ν ∈ V) (l : Order.IsSuccLimit ν)
    (o : ¬ Omega.CofOmega V ν) :
    ∃ C, Omega.Club V ν C ∧ (C ⊆ S ∨ ∀ α ∈ C, α ∉ S) := by
  obtain ⟨_,⟨i,y⟩,_⟩ := d.parameter a v
  exact ordinal_club (d.up v) (ta d.m d.cnt d.u w v) y (down d a v i h) u l o

theorem I.club (d : Situation M) (w : Weak.Universal (J M))
    (a : IsPayoff (J M) Two A) (k : Omega.Big M κ) (h : S ∈ I M A) (_s : S ⊆ Λ) :
    ∃ C, Omega.Club M κ C ∧ (C ⊆ S ∨ ∀ α ∈ C, α ∉ S) := by
  apply ordinal_club d w a h k.card.1 (k.limit d.m.1)
  rintro ⟨_,F,f,r,u⟩
  obtain ⟨β,l,b⟩ := k.reg _ k.uncountable _ f r
  obtain ⟨i,j,y,_,v,z⟩ := u _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)
  exact mem_irrefl _ (b _ j _ v z)

end
end V3Invariant
