import Continuum.ParameterLabels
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
open CanonicalContinuum.Definition
variable {π : Z → Prop} {n : ℕ} {C : Z}
open UniversalDet.OrdinalDefinition
variable {c d e f g h w : Z}

theorem label_nat (m : ModelsZF M) (n : ℕ) : Encodable M T (natZ n) :=
  encodable_generated m (OrdinalDefinition.nat m n)

theorem label_add (m : ModelsZF M) (a : Encodable M T i) (b : Encodable M T y)
    (r : Encodable M T p) : Encodable M T (insert (pair i y) p) := by
  have k := m.adjoin (m.ordered a.1 b.1) r.1
  refine combine_rules m a b r r k (.inl (.inl (.inr ⟨fun _ _ => mem_insert_iff,?_⟩)))
  intro z h g
  ext u
  exact ⟨fun e => mem_insert_iff.mpr ((g _ (m.trans _ h e)).mp e),
    fun e => (g _ (m.trans _ k e)).mpr (mem_insert_iff.mp e)⟩

theorem label_tuple (m : ModelsZF M) (v : Fin n → Z) (l : InModel X v)
    (a : X ⊆ M) (q : ∀ i, Params T (v i)) :
    ∃ p, Encodable M T p ∧ IsFunc (natZ n) X p ∧ Fits Fin.val v p := by
  induction n with
  | zero =>
    have e : natZ 0 = ∅ := by simp [natZ]
    refine ⟨_,label_nat m 0,?_,fun i => i.elim0⟩
    rw [e]
    exact ⟨fun _ j => (notMem_empty _ j).elim,fun _ j => (notMem_empty _ j).elim⟩
  | succ n ih =>
    obtain ⟨p,b,d,g⟩ := ih (v ∘ Fin.castSucc) (fun _ => l _) (fun _ => q _)
    have w := l (Fin.last n)
    refine ⟨_,label_add m (label_nat m n) (atom m (a w) (q _)) b,OrdinalDefinition.extend d w,?_⟩
    intro i
    induction i using Fin.lastCases with
    | last => exact mem_insert _ _
    | cast j => exact mem_insert_of_mem _ (g j)

theorem label_read (m : ModelsZF M) (hx : Generated M X) (v : Fin n → Z)
    (l : InModel X v) (p : ∀ i, Params T (v i)) (u : x ∈ X) (φ : Form (Option (Fin n)))
    (k : ∀ y ∈ X, Holds X φ (bindVar y v) ↔ y = x) : Encodable M T x := by
  have a := m.trans _ (hx.mem m)
  obtain ⟨t,b,d,g⟩ := label_tuple m v l a p
  let j := fun i => Option.elim i n (Fin.val : Fin n → ℕ)
  obtain ⟨A,e,r,y⟩ := interpret m hx φ j (n+1) (by
    rintro (_|i)
    · exact Nat.lt_succ_self _
    exact Nat.lt_succ_of_lt i.isLt)
  have h := m.adjoin (m.ordered (natZ_mem m n) (a u)) b.1
  have i : Fits j (bindVar x v) (insert (pair (natZ n) x) t) := by
    rintro (_|s)
    · exact mem_insert _ _
    exact mem_insert_of_mem _ (g s)
  have hit := (y _ h (OrdinalDefinition.extend d u) _ i).mpr ((k x u).mpr rfl)
  refine combine_rules m (encodable_generated m e) b (label_nat m n) b (a u)
    (.inr (.inr (.inr ⟨⟨_,hit,fun _ s => mem_insert_of_mem _ s,mem_insert _ _⟩,?_⟩)))
  rintro z _ ⟨w,t₀,q,c⟩
  have f := (pair_mem_prod.mp ((r _ t₀).1 c)).2
  have fit : Fits j (bindVar z v) w := by
    rintro (_|s)
    · exact c
    exact q _ (g s)
  exact (k _ f).mp ((y _ (m.trans _ (e.mem m) t₀) (r _ t₀) _ fit).mp t₀)

theorem label_def (m : ModelsZF M) (u : Def M (Params T) x) : Encodable M T x := by
  obtain ⟨k,n,φ,v,t,p,r⟩ := def_iff.mp u
  have h := m.pair _ k _ (tuple_mem m t)
  obtain ⟨α,l,a,_,w⟩ := (Levy.reflects m φ).above m (m.rankOrdinal h)
  have d := rankIn_iff.mpr ⟨h,l⟩
  have z := rankIn_trans m.trans α
  have b := z _ d (show x ∈ ({x,ZFSet.range v} : Z) by simp)
  have c := z _ d (show ZFSet.range v ∈ ({x,ZFSet.range v} : Z) by simp)
  have i : InModel (rankIn M α) v := fun j => z _ c (mem_range.mpr ⟨j,rfl⟩)
  exact label_read m (OrdinalDefinition.rank m a) v i p b φ
    (fun y s => (w _ (i.cons s)).trans (r _ (rankIn_iff.mp s).1))

end
end CanonicalContinuum.Long
