import V3Invariant.Segments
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

def Query (D R x y a : Z) := ∃ i ∈ D, ∃ l ∈ D,
  Segment D a x i ∧ Segment D a y l ∧ pair i l ∈ R

theorem query_code (R x y a : ι) :
    Expressible (fun M v=> Query M (v R) (v x) (v y) (v a)) := by
  unfold Query
  apply Expressible.bound
  apply Expressible.bound
  apply Expressible.conj (segment_code _ _ _)
  apply Expressible.conj (segment_code _ _ _)
  firstOrder

def samples (D R x y b : Z) := (CountableIn D b).sep (Query D R x y)

def Positive (D R x y b : Z) := ∃ w ∈ D, Seed.Omega w ∧ ∃ S ∈ D, TA.Large D w b S ∧
  ∀ a ∈ D, a ∈ S ↔ TA.SmallSet D w b a ∧ Query D R x y a

theorem positive_code (R x y b : ι) :
    Expressible (fun M v=> Positive M (v R) (v x) (v y) (v b)) := by
  unfold Positive
  apply Expressible.bound
  apply Expressible.conj (Seed.omega_code _)
  apply Expressible.bound
  apply Expressible.conj (TA.large_code _ _ _)
  apply Expressible.univ
  apply Expressible.iff
  · firstOrder
  apply Expressible.conj
  · unfold TA.SmallSet
    firstOrder
  apply query_code

theorem positive_iff (m : ModelsZF D) :
    Positive D R x y b ↔ samples D R x y b ∈ TA.quasi D b := by
  constructor
  · rintro ⟨_,_,e,S,i,h,q⟩
    obtain rfl := Seed.omega_iff.mp e
    have r : samples D R x y b = S := by
      ext z
      rw [samples,mem_sep,TA.small_iff,and_assoc]
      exact ⟨fun b=>(q _ b.1).mpr b.2,fun b=>⟨m.trans _ i b,(q _ (m.trans _ i b)).mp b⟩⟩
    exact mem_sep.mpr ⟨TA.mem_powers.mpr ⟨r.symm ▸ i,sep_subset⟩,r.symm ▸ h⟩
  intro i
  obtain ⟨h,p⟩ := mem_sep.mp i
  exact ⟨_,m.omega_mem,Seed.omega_iff.mpr rfl,_,(TA.mem_powers.mp h).1,p,
    fun _ a=>by rw [samples,mem_sep,TA.small_iff,and_iff_right a]⟩

def Reads (D K R z : Z) := ∃ x ∈ K, ∃ y ∈ K, z = pair x y ∧
  ∃ b ∈ K, x ∈ b ∧ y ∈ b ∧ Positive D R x y b

theorem reads_code (K R z : ι) : Expressible (fun D v=> Reads D (v K) (v R) (v z)) := by
  unfold Reads
  apply Expressible.bounded
  apply Expressible.bounded
  apply Expressible.conj (by firstOrder)
  apply Expressible.bounded
  apply Expressible.conj (by firstOrder)
  apply Expressible.conj (by firstOrder)
  apply positive_code

def lifted (D K R : Z) := (prod K K).sep (Reads D K R)

theorem lifted_in (d : ModelsZF D) (a : A ∈ D) (k : K ∈ Fixed D A) (t : R ∈ Fixed D A) :
    lifted D K R ∈ Fixed D A := by
  have m := (V3Reflection.fixedZFC d a).1
  have v : InModel (Fixed D A) (![K,R] : Fin 2 → Z) := by intro i; fin_cases i; exact k; exact t
  have c := reads_code (some (0 : Fin 2)) (some 1) none
  have h : lifted D K R ∈ D :=
    c.sep d (Parameters.sub (m.product k k)) _ (fun i=>Parameters.sub (v i))
  have p : Def D (Long.Params {A}) (lifted D K R) := by
    apply Def.by_members d h c _ (fun i=>Parameters.definable d (v i))
    intro z _
    rw [lifted,mem_sep]
    refine ⟨fun l=>⟨?_,l⟩,And.right⟩
    obtain ⟨x,i,y,j,e,_⟩ := l
    exact mem_prod.mpr ⟨_,i,_,j,e⟩
  exact Parameters.introduce d (d.sing a) p (fun _ i=>m.trans _ (m.product k k) (mem_sep.mp i).1)

variable (r : Step M V A B L κ j)
include r

theorem Step.positive (t : R ∈ J M) (h : b ∈ J M) (o : b.IsOrdinal) (w : b.rank < κ)
    (p : x ∈ b) (q : y ∈ b) :
    Positive (J M) R x y b ↔ pair x y ∈ j R := by
  have m := r.d.inner.zf
  have v := r.v.inner.zf
  have i := m.trans _ h p
  have l := m.trans _ h q
  have k := countable_in m h
  have a : samples (J M) R x y b ∈ J M :=
    (query_code (some 0) (some 1) (some 2) none).sep m k (![R,x,y] : Fin 3 → Z)
      (by intro z; fin_cases z; exact t; exact i; exact l)
  rw [positive_iff m,r.seed _ h w _ (TA.mem_powers.mpr ⟨a,sep_subset⟩)]
  have c : Expressible (fun D (v : Fin 5 → Z)=> ∀ z ∈ v 0, z ∈ v 1 ↔ Query D (v 2) (v 3) (v 4) z) := by
    apply Expressible.boundedAll
    apply Expressible.iff (by firstOrder)
    apply query_code
  have e : ∀ z ∈ j (CountableIn (J M) b), z ∈ j (samples (J M) R x y b) ↔
      Query (J V) (j R) (j x) (j y) z :=
    (c.transfer r.jJ m.trans v.trans ![CountableIn (J M) b,samples (J M) R x y b,R,x,y]
      (by intro z; fin_cases z; exact k; exact a; exact t; exact i; exact l)).mp
      (fun _ z=>mem_sep.trans (and_iff_right z))
  rw [e _ (r.domain _ h w)]
  constructor
  · rintro ⟨u,f,g,d,a,c,t⟩
    obtain rfl := (r.segment h o w p f).mp a
    obtain rfl := (r.segment h o w q d).mp c
    exact t
  intro z
  have ix := r.v.inner.ordinals _ (r.f.1 (Berkeley.sub _ i)) (o.mem p)
  have iy := r.v.inner.ordinals _ (r.f.1 (Berkeley.sub _ l)) (o.mem q)
  exact ⟨_,ix,_,iy,(r.segment h o w p ix).mpr rfl,(r.segment h o w q iy).mpr rfl,z⟩

theorem Step.reads (t : R ∈ J M) (s : R ⊆ prod L L) :
    lifted (J M) Λ R = j R := by
  have lim := r.k.2.1.limit r.d.m.1 r.k.1.le
  have m := r.d.inner.zf
  have v := r.v.inner.zf
  have u := (r.d.first.mp r.l).old
  have c : Expressible (fun _ (v : Fin 2 → Z) =>
      ∀ x ∈ v 0, ∃ i ∈ v 1, ∃ l ∈ v 1, x = pair i l) := by firstOrder
  have y : ∀ z ∈ j R, ∃ x ∈ j L, ∃ y ∈ j L, z = pair x y :=
    (c.transfer r.jJ m.trans v.trans ![R,L]
      (by intro i; fin_cases i; exact t; exact u)).mp (fun _ h=>mem_prod.mp (s h))
  rw [r.top] at y
  have d (b : Z) (g : b ∈ Λ) (x : Z) (p : x ∈ b) (y : Z) (q : y ∈ b) :
      Positive (J M) R x y b ↔ pair x y ∈ j R := by
    obtain ⟨α,l,rfl⟩ := Ordinal.mem_toZFSet_iff.mp g
    have h := r.d.inner.ordinals _ (r.d.m.1.trans _ r.k.2.1.1 g) (isOrdinal_toZFSet _)
    exact r.positive t h (isOrdinal_toZFSet _) (by rwa [Ordinal.rank_toZFSet]) p q
  ext z
  rw [lifted,mem_sep]
  constructor
  · rintro ⟨_,x,_,y,_,rfl,b,g,p,q,a⟩
    exact (d _ g _ p _ q).mp a
  intro i
  obtain ⟨x,h,y,k,rfl⟩ := y _ i
  refine ⟨pair_mem_prod.mpr ⟨h,k⟩,_,h,_,k,rfl,?_⟩
  obtain ⟨α,l,rfl⟩ := Ordinal.mem_toZFSet_iff.mp h
  obtain ⟨β,e,rfl⟩ := Ordinal.mem_toZFSet_iff.mp k
  have g := Ordinal.toZFSet_mem_toZFSet_iff.mpr (lim.succ_lt (max_lt l e))
  have p := Ordinal.toZFSet_mem_toZFSet_iff.mpr ((le_max_left α β).trans_lt (Order.lt_succ _))
  have q := Ordinal.toZFSet_mem_toZFSet_iff.mpr ((le_max_right α β).trans_lt (Order.lt_succ _))
  exact ⟨_,g,p,q,(d _ g _ p _ q).mpr i⟩

theorem Step.moved_relation (t : R ∈ Hod M A) (s : R ⊆ prod L L) : j R ∈ Hod M A := by
  rw [← r.reads (Parameters.sub t) s]
  exact lifted_in r.d.inner.zf r.a (r.d.ord r.k.2.1.1 (isOrdinal_toZFSet _)) t

end
end V3Invariant
