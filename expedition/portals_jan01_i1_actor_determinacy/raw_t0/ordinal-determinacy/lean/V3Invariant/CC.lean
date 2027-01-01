import V3Invariant.Finite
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
namespace FiniteSupport

def rise (K P T : Z) := filterPairs (prod K K) fun x y =>
  x ∈ y ∧ ∀ p ∈ P, Below x p → ∀ z ∈ K, pair p z ∈ T → z ∈ y

theorem rise_mem (m : ModelsZF M) (k : K ∈ M) (b : P ∈ M) (t : T ∈ M) :
    rise K P T ∈ M := by
  let h := fun i : Fin 4 => some (some (some i))
  let D := fun w K P T x y : Z => x ∈ y ∧ ∀ p ∈ P,
    (∀ a ∈ p, ∃ n ∈ w, ∃ i ∈ x, ∃ t ∈ i, a = pair (pair n i) t) →
    ∀ z ∈ K, pair p z ∈ T → z ∈ y
  have r : Expressible (fun _ (v : Forcing.Three (Fin 4) → Z) =>
    D (v (h 0)) (v (h 1)) (v (h 2)) (v (h 3)) (v (some none)) (v none)) := by
    unfold D; firstOrder; apply triple
  exact Long.filter_in m (m.product k k) r (i:=![omegaZ,K,P,T])
    (by intro i; fin_cases i; exact m.omega_mem; exact k; exact b; exact t) (fun _ _ _=>Iff.rfl)

theorem total (m : ModelsZFC M) (k : Omega.Big M κ) (t : T ∈ M) (u : UniqueValues T)
    (x : Z) (a : x ∈ Λ) : ∃ y ∈ Λ, pair x y ∈ rise Λ P₀ T := by
  obtain ⟨δ,l,rfl⟩ := Ordinal.mem_toZFSet_iff.mp a
  have e := max_lt k.uncountable l
  have z := k.low m.1 e
  have s : SmallDomain M κ (levy (max Ω₀ δ) : Set Z) :=
    ⟨_,e,lists_levy m (le_max_left _ _) z⟩
  obtain ⟨β,j,b⟩ := Low.image_bound m.1 k (levy_in m.1 z) s t u
  have y := Ordinal.toZFSet_mem_toZFSet_iff.mpr (max_lt ((k.limit m.1).succ_lt l) j)
  refine ⟨_,y,pair_filterPairs.mpr ⟨pair_mem_prod.mpr
    ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr l,y⟩,Ordinal.toZFSet_mem_toZFSet_iff.mpr
    ((Order.lt_succ _).trans_le (le_max_left _ _)),?_⟩⟩
  intro p h v i o f
  exact Limit.Packing.sub (le_max_right _ _) (b _
    (levy_mono (le_max_right _ _) (shrink h v)) _ o f)

def root (p L : Z) := p.sep fun z=>∃ n ∈ omegaZ, ∃ i ∈ L, ∃ t ∈ i, z = pair (pair n i) t

theorem root_mem (a : p ∈ P₀) : root p Δ ∈ levy δ := by
  obtain ⟨h,u,_⟩ := levy_mem.mp a
  exact levy_mem.mpr ⟨finite_sub sep_subset h,
    fun _ _ _ y z=>u (mem_sep.mp y).1 (mem_sep.mp z).1,fun _ e=>(mem_sep.mp e).2⟩

theorem compat (a : p ∈ P₀) (b : q ∈ levy δ) (o : δ ≤ κ)
    (s : root p Δ ⊆ q) :
    ∃ r ∈ P₀, relates R₁ r p ∧ relates R₁ r q := by
  have c := levy_mono o b
  have e (i x y : Z) (g : pair i x ∈ p) (h : pair i y ∈ q) : x = y := by
    obtain ⟨n,v,l,u,t,_,f⟩ := below b _ h
    obtain ⟨rfl,rfl⟩ := pair_inj.mp f
    obtain ⟨n',_,l',_,x',m,d⟩ := below a _ g
    obtain ⟨eq,rfl⟩ := pair_inj.mp d
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    exact (levy_mem.mp b).2.1 (s (mem_sep.mpr ⟨g,_,v,_,u,_,m,rfl⟩)) h
  have z : p ∪ q ∈ P₀ := by
    obtain ⟨v,g,t⟩ := levy_mem.mp a
    obtain ⟨u,h,l⟩ := levy_mem.mp c
    refine levy_mem.mpr ⟨finite_union v u,?_,fun _ j=>(mem_union.mp j).elim (t _) (l _)⟩
    intro i x y m n
    rcases mem_union.mp m with r|r <;> rcases mem_union.mp n with d|d
    · exact g r d
    · exact e _ _ _ r d
    · exact (e _ _ _ d r).symm
    exact h r d
  exact ⟨_,z,reverse_mem.mpr ⟨z,a,fun _ j=>mem_union.mpr (.inl j)⟩,
    reverse_mem.mpr ⟨z,c,fun _ j=>mem_union.mpr (.inr j)⟩⟩

/-- A closure point for the first witnesses of finite roots suffices.
    Its own condition then meets a strictly earlier condition. -/
theorem chain (m : ModelsZFC M) (k : Omega.Big M κ) : Binary.Chain M P₀ R₁ κ := by
  intro F f r
  have t := picks_mem m.1 k.card.1 (levy_in m.1 k.card.1) f
  obtain ⟨δ,l,o,b,e⟩ := Omega.walk m k (rise_mem m.1 k.card.1 (levy_in m.1 k.card.1) t)
    (total m k t (picks_unique (isOrdinal_toZFSet _)))
    (fun _ _ _ _ i=>(pair_filterPairs.mp i).2.1) k.uncountable
  have i := Ordinal.toZFSet_mem_toZFSet_iff.mpr l
  obtain ⟨p,z,_⟩ := r.2 _ i
  have v := (pair_mem_prod.mp (r.1 z)).2
  have y := root_mem (δ:=δ) v
  have a := levy_mono l.le y
  obtain ⟨x,h,q⟩ := picks_hit m.1 k a ⟨_,i,_,v,z,fun _ j=>(mem_sep.mp j).1,below v⟩
  have j := condition_rank b.1 o y
  obtain ⟨u,g,d,dd,w,c⟩ := e _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr j)
  obtain ⟨η,n,rfl⟩ := Ordinal.mem_toZFSet_iff.mp g
  obtain ⟨γ,gd,rfl⟩ := Ordinal.mem_toZFSet_iff.mp dd
  have s := (pair_filterPairs.mp c).2.2 _ a (below (restrict_rank y
    (Ordinal.toZFSet_mem_toZFSet_iff.mp w))) _ h q
  obtain ⟨β,d',rfl⟩ := Ordinal.mem_toZFSet_iff.mp s
  obtain ⟨_,⟨j,t,q,o,u,g,c⟩,_⟩ := pair_filterPairs.mp q
  have ord : β < δ := d'.trans gd
  have jj := Limit.Packing.sub ord.le t
  exact ⟨_,i,j,Limit.Packing.sub l.le jj,fun eq=>mem_irrefl _ (eq ▸ jj),
    p,z,q,u,compat v (levy_mono ord.le (shrink o c)) l.le (fun _ h=>g _ h)⟩

end FiniteSupport
end
end V3Invariant
