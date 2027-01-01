import V3Reflection.Letters
import V3Invariant.Definition
namespace V3Reflection
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open UniversalDet.OrdinalDefinition CanonicalContinuum.Definition
open CanonicalContinuum CanonicalContinuum.Labels
noncomputable section
variable {M N V D K B W X A S P R G H L F T U Y E C Q x y z p q r s t a b i j k u v : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "W₀" => omegaZ
local notation "Ω₀" => Ordinal.omega0
local notation "T₀" => Fixed M x

open V3Invariant UniversalDet.Boundary UniversalDet.Measure UniversalDet.TA
open Classical

/-- A reflexive order on a subset of ω. The diagonal codes the domain. -/
def Displays (M w T a z : Z) :=
  ∃ F ∈ M, (∀ x ∈ a, ∃ i ∈ w, Entry M F x i) ∧
    (∀ x ∈ a, ∀ y ∈ a, ∀ i ∈ w, Entry M F x i → Entry M F y i → x = y) ∧
    ∀ i ∈ w, ∀ j ∈ w, ∀ k ∈ w, Triple M T i j k →
      (k ∈ z ↔ ∃ x ∈ a, ∃ y ∈ a, Entry M F x i ∧ Entry M F y j ∧ (x ∈ y ∨ x = y))

set_option maxHeartbeats 1200000 in
theorem displays_code (w t a z : ι) :
    Expressible (fun M v => Displays M (v w) (v t) (v a) (v z)) := by
  unfold Displays Entry Triple
  firstOrder

theorem displays (m : ModelsZF M) (o : a.IsOrdinal) :
    Displays M W₀ (numTable M) a z ↔ Boundary.Codes M z a := by
  have n (i) (h : i ∈ W₀) := m.trans _ m.omega_mem h
  constructor
  · rintro ⟨F,f,r,t,e⟩
    have s (x) (h : x ∈ a) : ev F x ∈ W₀ := by
      obtain ⟨i,j,k⟩ := r _ h
      rwa [(entry m f (n _ j)).mp k]
    refine ⟨o,_,f,⟨s,?_⟩,?_⟩
    · intro x p y q k
      exact t _ p _ q _ (s _ p) ((entry m f (n _ (s _ p))).mpr rfl)
        ((entry m f (n _ (s _ p))).mpr k.symm)
    intro i p j q
    rw [e _ p _ q _ (num_mem m p q) ((triple m p q).mpr rfl)]
    simp only [entry m f (n _ p),entry m f (n _ q)]
  rintro ⟨_,F,f,⟨b,u⟩,e⟩
  refine ⟨_,f,fun x h => ⟨_,b x h,(entry m f (n _ (b x h))).mpr rfl⟩,?_,?_⟩
  · intro x i y j k p g h
    exact u _ i _ j (((entry m f (n _ p)).mp g).trans ((entry m f (n _ p)).mp h).symm)
  intro i p j q k _ t
  obtain rfl := (triple m p q).mp t
  rw [e _ p _ q]
  simp only [entry m f (n _ p),entry m f (n _ q)]

def IsBitCode (M w T one p a : Z) :=
  ∃ z ∈ M, (∀ i ∈ z, i ∈ w) ∧ (∀ i ∈ w, i ∈ z ↔ pair i one ∈ p) ∧ Displays M w T a z

theorem bit_code_formula (w t o p a : ι) :
    Expressible (fun M v => IsBitCode M (v w) (v t) (v o) (v p) (v a)) := by
  unfold IsBitCode
  apply Expressible.bound
  apply Expressible.conj (by firstOrder)
  apply Expressible.conj (by firstOrder)
  apply displays_code

def CodesOrdinal (M p a : Z) := IsBitCode M W₀ (numTable M) (natZ 1) p a

theorem bit_code_at (m : ModelsZF M) (o : a.IsOrdinal) :
    CodesOrdinal M p a ↔
      ∃ z ∈ Cantor M, Boundary.Codes M z a ∧ (∀ i ∈ W₀, i ∈ z ↔ pair i (natZ 1) ∈ p) := by
  constructor
  · rintro ⟨z,j,l,k,u⟩
    exact ⟨_,mem_powers.mpr ⟨j,fun _ t => l _ t⟩,(displays m o).mp u,k⟩
  rintro ⟨z,g,d,e⟩
  obtain ⟨a,b⟩ := mem_powers.mp g
  exact ⟨_,a,fun _ i => b i,e,(displays m o).mpr d⟩

theorem bit_code_unique (m : ModelsZF M) (o : a.IsOrdinal) (r : b.IsOrdinal)
    (h : CodesOrdinal M p a) (g : CodesOrdinal M p b) : a = b := by
  obtain ⟨z,j,c,v⟩ := (bit_code_at m o).mp h
  obtain ⟨y,i,d,t⟩ := (bit_code_at m r).mp g
  have e : z = y := by
    ext q
    exact ⟨fun h => (t _ ((mem_powers.mp j).2 h)).mpr ((v _ ((mem_powers.mp j).2 h)).mp h),
      fun h => (v _ ((mem_powers.mp i).2 h)).mpr ((t _ ((mem_powers.mp i).2 h)).mp h)⟩
  subst z
  exact c.unique d

theorem bit_code_exists (m : ModelsZF M) (l : OmegaOne M K) (a' : a ∈ K) :
    ∃ p ∈ sequences M V3Invariant.Two, CodesOrdinal M p a := by
  obtain ⟨z,i,c⟩ := Boundary.has_code m (l.ord.mem a') (l.small _ a')
  let g := fun j => if j ∈ z then natZ 1 else natZ 0
  have h := (mem_powers.mp i).1
  have o := natZ_mem m 0
  have r := natZ_mem m 1
  have d : Fn M g := by unfold g; model
  let p := graphOn W₀ g
  refine ⟨p,word.mpr ⟨graph_mem m m.omega_mem d,?_⟩,(bit_code_at m (l.ord.mem a')).mpr
    ⟨_,i,c,?_⟩⟩
  · have s (j) : g j ∈ V3Invariant.Two := by unfold g; split <;> exact natZ_lt.mpr (by decide)
    refine isFunc_iff.mpr ⟨?_,?_,?_⟩
    · intro u q
      obtain ⟨j,t,rfl⟩ := mem_graphOn.mp q
      exact pair_mem_prod.mpr ⟨t,s _⟩
    · exact fun _ _ _ b e => (pair_graphOn.mp b).2.trans (pair_graphOn.mp e).2.symm
    exact fun _ v => ⟨_,s _,pair_graphOn.mpr ⟨v,rfl⟩⟩
  intro j t
  rw [pair_graphOn,and_iff_right t]
  by_cases e : j ∈ z <;> simp [g,e,natZ_inj]

def orderCodes (M S : Z) := (sequences M V3Invariant.Two).sep fun p => ∃ a ∈ S, CodesOrdinal M p a

theorem orderCodes_payoff (m : ModelsZF M) (j : S ∈ M) :
    IsPayoff M V3Invariant.Two (orderCodes M S) := by
  let P := fun M (v : Option (Fin 4) → Z) => ∃ a ∈ v (some 0),
    IsBitCode M (v (some 1)) (v (some 2)) (v (some 3)) (v none) a
  have e : Expressible P := by unfold P; apply Expressible.bounded;apply bit_code_formula
  have h : InModel M ![S,W₀,numTable M,natZ 1] := by
    intro i;fin_cases i;exact j;exact m.omega_mem;exact Boundary.table_mem m;exact natZ_mem m _
  exact payoff_of_sub m (e.sep m (sequences_in m (natZ_mem m 2)) _ h) sep_subset

theorem orderCodes_exact (m : ModelsZF M) (l : OmegaOne M K) (s : S ⊆ K) (i : a ∈ K) :
    a ∈ S ↔ ∃ p ∈ orderCodes M S, CodesOrdinal M p a := by
  constructor
  · intro j
    obtain ⟨p,b,d⟩ := bit_code_exists m l i
    exact ⟨_,mem_sep.mpr ⟨b,_,j,d⟩,d⟩
  rintro ⟨p,b,d⟩
  obtain ⟨q,h,f⟩ := (mem_sep.mp b).2
  rwa [bit_code_unique m (l.ord.mem i) (l.ord.mem (s h)) d f]

theorem orderCodes_hod (m : ModelsZF M) (l : OmegaOne M K) (j : S ∈ M) (s : S ⊆ K) :
    S ∈ Fixed M (orderCodes M S) := by
  have v := (orderCodes_payoff m j).1
  apply (ord_subset m v l.ord s).mpr
  have d : Def M (Params {orderCodes M S}) K := parameter l.old (.inl l.ord)
  let P := fun M (v : Option (Fin 5) → Z) => v none ∈ v (some 0) ∧ ∃ p ∈ v (some 1),
    IsBitCode M (v (some 2)) (v (some 3)) (v (some 4)) p (v none)
  have e : Expressible P := by
    unfold P
    apply Expressible.conj (by firstOrder)
    apply Expressible.bounded
    apply bit_code_formula
  apply Def.subsets m d s e ![K,orderCodes M S,W₀,numTable M,natZ 1]
  · intro i;fin_cases i;exact d;exact own v;exact omega_def m;exact plain (table_def m)
    exact parameter (natZ_mem m _) (.inl (isOrdinal_toZFSet _))
  intro a _
  exact ⟨fun h => (orderCodes_exact m l s h.1).mpr h.2,
    fun h => ⟨s h,(orderCodes_exact m l s (s h)).mp h⟩⟩

theorem capture_first (d : Situation M) (w : Weak.Universal (J M))
    (l : OmegaOne M δ.toZFSet) (s : S ∈ J M) (u : S ⊆ δ.toZFSet) :
    ∃ A, IsPayoff (J M) V3Invariant.Two A ∧ S ∈ Hod M A ∧ S ∈ I M A ∧
      ∀ ⦃V⦄, Geology.Ground M V → S ∈ J V := by
  have a := orderCodes_payoff d.inner.zf s
  have h := orderCodes_hod d.inner.zf (d.first.mp l) s u
  have q := I.subset d w a l h u
  refine ⟨_,a,h,q,?_⟩
  intro V v
  obtain ⟨B,⟨i,_⟩,_⟩ := d.parameter a v
  exact Parameters.sub ((mem_sep.mp q).2 v i)

end
end V3Reflection
