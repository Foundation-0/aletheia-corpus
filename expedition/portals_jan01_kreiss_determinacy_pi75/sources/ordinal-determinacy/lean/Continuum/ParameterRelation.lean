import Continuum.ParameterTuple
namespace CanonicalContinuum.Parameters
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.OrdinalDefinition UniversalDet.Search.Code.Small
open CanonicalContinuum.Definition CanonicalContinuum.Matrix CanonicalContinuum.Long
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Ω₀" => Ordinal.omega0

/-- Represent definitions by an ordinal-definable relation evaluated at a
finite assignment. No enumeration of the parameter set is assumed. -/
def Rep (M T x : Z) :=
  ∃ w ∈ M, Seed.Omega w ∧ ∃ n ∈ w, ∃ Y ∈ M, ∃ p ∈ M, Allowed T n Y p ∧
    ∃ A ∈ M, Generated M A ∧ only readOp M A p n p x

theorem rep_code (t x : ι) : Expressible (fun M v => Rep M (v t) (v x)) := by
  unfold Rep
  apply Expressible.bound
  apply Expressible.conj (Seed.omega_code _)
  apply Expressible.bounded
  iterate 2 apply Expressible.bound
  apply Expressible.conj
  · unfold Allowed Listing.OrdinalTest
    firstOrder
  apply Expressible.bound
  apply Expressible.conj (generated_code _)
  apply only_code code_read

theorem represents (m : ModelsZF M) (hx : Generated M X) (v : Fin n → Z)
    (l : InModel X v) (p : ∀ i, Params T (v i)) (u : x ∈ X) (φ : Form (Option (Fin n)))
    (k : ∀ y ∈ X, Holds X φ (bindVar y v) ↔ y = x) : Rep M T x := by
  have a := m.trans _ (hx.mem m)
  obtain ⟨t,b,d,g⟩ := label_tuple m v l a p
  let j := fun i => Option.elim i n (Fin.val : Fin n → ℕ)
  obtain ⟨A,e,r,y⟩ := interpret m hx φ j (n+1) (by
    rintro (_|i)
    · exact Nat.lt_succ_self _
    exact Nat.lt_succ_of_lt i.isLt)
  have w : Allowed T (natZ n) X t := by
    refine ⟨d,?_⟩
    intro i _ z _ h
    obtain ⟨l,r⟩ := known_arg d g h
    rw [(pair_inj.mp r).2]
    exact (p l).imp Listing.ordinal_iff.mpr id
  have h := m.adjoin (m.ordered (natZ_mem m n) (a u)) b.1
  have i : Fits j (bindVar x v) (insert (pair (natZ n) x) t) := by
    rintro (_|s)
    · exact mem_insert _ _
    exact mem_insert_of_mem _ (g s)
  have hit := (y _ h (OrdinalDefinition.extend d u) _ i).mpr ((k x u).mpr rfl)
  refine ⟨_,m.omega_mem,Seed.omega_iff.mpr rfl,_,natZ_in_omega n,_,hx.mem m,_,b.1,w,
    _,e.mem m,e,⟨_,hit,fun _ s => mem_insert_of_mem _ s,mem_insert _ _⟩,?_⟩
  rintro z _ ⟨w,t₀,q,c⟩
  have f := (pair_mem_prod.mp ((r _ t₀).1 c)).2
  have fit : Fits j (bindVar z v) w := by
    rintro (_|s)
    · exact c
    exact q _ (g s)
  exact (k _ f).mp ((y _ (m.trans _ (e.mem m) t₀) (r _ t₀) _ fit).mp t₀)

theorem complete (m : ModelsZF M) (u : Def M (Params T) x) : Rep M T x := by
  obtain ⟨k,n,φ,v,t,p,r⟩ := def_iff.mp u
  have h := m.pair _ k _ (tuple_mem m t)
  obtain ⟨α,l,a,_,w⟩ := (Levy.reflects m φ).above m (m.rankOrdinal h)
  have d := rankIn_iff.mpr ⟨h,l⟩
  have z := rankIn_trans m.trans α
  have b := z _ d (show x ∈ ({x,ZFSet.range v} : Z) by simp)
  have c := z _ d (show ZFSet.range v ∈ ({x,ZFSet.range v} : Z) by simp)
  have i : InModel (rankIn M α) v := fun j => z _ c (mem_range.mpr ⟨j,rfl⟩)
  exact represents m (OrdinalDefinition.rank m a) v i p b φ
    (fun y s => (w _ (i.cons s)).trans (r _ (rankIn_iff.mp s).1))



theorem sound (m : ModelsZF M) (i : x ∈ M) (u : Rep M T x) :
    Def M (Params T) x := by
  obtain ⟨_,_,k,n,l,Y,y,p,_,a,A,_,g,h⟩ := u
  obtain rfl := Seed.omega_iff.mp k
  obtain ⟨n,rfl⟩ := omegaZ_cases l
  have r := arg_def m y a
  have e := (od_iff.mp (OrdinalDefinition.sound m g)).enlarge (U := Params T)
    (fun _ t => .inl t)
  apply Def.by_unique m i (only_code code_read (some (0 : Fin 3)) (some 1) (some 2)
    (some 1) none) ![A,p,natZ n]
  · intro j; fin_cases j; exact e; exact r; exact number m n
  intro z k
  change only readOp M A p (natZ n) p z ↔ z = x
  exact ⟨fun t => h.2 _ k t.1,fun v => v.symm ▸ h⟩

end
end CanonicalContinuum.Parameters
