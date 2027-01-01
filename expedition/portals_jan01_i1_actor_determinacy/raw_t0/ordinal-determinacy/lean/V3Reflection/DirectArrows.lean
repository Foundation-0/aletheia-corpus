import V3Reflection.DirectTest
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

namespace Direct
open UniversalDet.Stronger.Cone UniversalDet.Boundary
variable {f g h : ℕ → ℕ}

open CanonicalContinuum.Arithmetic CanonicalContinuum.Collapse
variable {x y : Play (Letter K)} (s : W₀ ⊆ K)

open Classical
local notation "O" => natZ 0
local notation "E₂" => rounds Seat.first
local notation "O₂" => rounds Seat.second
variable {F₁ : Strategy (Letter K)}

local notation "I₀" => programs M
local notation "P₀" => Positions M W₀
local notation "B₀" => Book M

def palette (M Y : Z) := prod Y (prod (programs M) W₀)

theorem palette_in (m : ModelsZF M) (a : Y ∈ M) : palette M Y ∈ M :=
  m.product a (m.product (programs_in m) m.omega_mem)

theorem palette_size (m : ModelsZF M) (k : K ∈ M) (a : playZ x ∈ M) :
    Lists M W₀ (palette M (words s x)) := by
  have h := list_upper s m k a
  have b := words_in s m k a
  have w := m.omega_mem
  have c := programs_in m
  exact Referee.list_product m w le_rfl b (m.product c w) h
    (Referee.list_product m w le_rfl c w (list_lower m (zero_in m))
      (h.chain (list_down s m k a) m w b w))

def Arrow (w K R S I P H T Y X A q : Z) :=
  ∃ y ∈ Y, ∃ p ∈ I, ∃ j ∈ w, ∃ b ∈ T, b = pair p j ∧ q = pair y b ∧
    Generates w K R S I y Y ∧
    ((j = natZ 0 ∧ Test w K R S I P H Y y p X A .second) ∨
     (j ≠ natZ 0 ∧ Test w K R S I P H Y y p A X .first))

theorem arrow_code (w k r t i p h t₁ y x a q : ι) :
    Expressible (fun _ v => Arrow (v w) (v k) (v r) (v t) (v i) (v p)
      (v h) (v t₁) (v y) (v x) (v a) (v q)) := by
  unfold Arrow
  iterate 4 apply Expressible.bounded
  iterate 2 apply Expressible.conj (by firstOrder)
  apply Expressible.conj (generates_code _ _ _ _ _ _ _)
  apply Expressible.disj
  · apply Expressible.conj (Referee.number_code _ _)
    apply test_code
  apply Expressible.conj
  · apply Expressible.neg
    apply Referee.number_code
  apply test_code

def arrows (M K Y H : Z) := filterPairs (prod H (prod (palette M Y) H)) fun X t =>
  ∃ A ∈ H, ∃ q ∈ palette M Y, t = pair q A ∧
    Arrow W₀ K E₂ O₂ (programs M) (Positions M W₀) (Book M) (prod (programs M) W₀) Y X A q

theorem arrows_in (m : ModelsZF M) (k : K ∈ M) (b : Y ∈ M) (a : H ∈ M) :
    arrows M K Y H ∈ M := by
  have u := palette_in m b
  let w := fun j : Fin 11 => some (some (some j))
  let f := fun (_ : Z) (v : Forcing.Three (Fin 11) → Z) =>
    ∃ A ∈ v (w 0), ∃ q ∈ v (w 1), v none = pair q A ∧
      Arrow (v (w 2)) (v (w 3)) (v (w 4)) (v (w 5)) (v (w 6)) (v (w 7))
      (v (w 8)) (v (w 10)) (v (w 9)) (v (some none)) A q
  have c : Expressible f := by
    unfold f
    iterate 2 apply Expressible.bounded
    apply Expressible.conj (by firstOrder)
    apply arrow_code
  have e : InModel M ![H,palette M Y,W₀,K,E₂,O₂,I₀,P₀,B₀,Y,prod I₀ W₀] := by
    intro j;fin_cases j;exact a;exact u;exact m.omega_mem;exact k;exact rounds_mem m _
    exact rounds_mem m _;exact programs_in m;exact positions_in m m.omega_mem
    exact book_mem m;exact b;exact m.product (programs_in m) m.omega_mem
  exact Long.filter_in m (m.product a (m.product u a)) c e (fun _ _ _ => Iff.rfl)

theorem arrow_at (j : X ∈ H) (l : A ∈ H) (u : q ∈ palette M Y) :
    pair X (pair q A) ∈ arrows M K Y H ↔ Arrow W₀ K E₂ O₂ I₀ P₀ B₀ (prod I₀ W₀) Y X A q := by
  unfold arrows
  rw [pair_filterPairs,and_iff_right (pair_mem_prod.mpr ⟨j,pair_mem_prod.mpr ⟨u,l⟩⟩)]
  constructor
  · rintro ⟨_,_,_,_,h,a⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp h
    exact a
  exact fun a => ⟨_,l,_,u,rfl,a⟩

def Comparable (w K R S I P H Y B C : Z) :=
  ∃ y ∈ Y, Generates w K R S I y Y ∧ ∃ p ∈ I,
    (Test w K R S I P H Y y p B C .first ∨ Test w K R S I P H Y y p B C .second)

theorem comparable_code (w k r t i p h y b c : ι) :
    Expressible (fun _ v => Comparable (v w) (v k) (v r) (v t) (v i) (v p)
      (v h) (v y) (v b) (v c)) := by
  unfold Comparable
  apply Expressible.bounded
  apply Expressible.conj (generates_code _ _ _ _ _ _ _)
  apply Expressible.bounded
  apply Expressible.disj <;> apply test_code

def Comp (M K Y B C : Z) := Comparable W₀ K E₂ O₂ (programs M) (Positions M W₀) (Book M) Y B C

theorem comp_same (m : ModelsZF M) (d : ModelsZF D) :
    Comp M K Y B C ↔ Comp D K Y B C := by
  rw [Comp,Comp,abstracted m d,positions_eq m d d.omega_mem m.omega_mem,book_eq m d]

theorem comp_iff (m : ModelsZF M) :
    Comp M K (words s x) B C ↔
      ∃ y : Play (Letter K), words s y = words s x ∧
        ∃ p : List ℕ → ℕ, Computable p ∧ ∃ i, Signed s y i p B C := by
  constructor
  · rintro ⟨y,b,h,p,j,v⟩
    obtain ⟨f,_,rfl⟩ := (word_eq s).mp b
    obtain ⟨p,c,rfl⟩ := (recursive m).mp j
    have e := (generates_iff s m).mp h
    refine ⟨_,e.symm,_,c.comp d_prim.to_comp,?_⟩
    rw [e] at v
    exact v.elim (fun q => ⟨.first,(acts_iff s m c _).mp q⟩)
      (fun q => ⟨.second,(acts_iff s m c _).mp q⟩)
  rintro ⟨y,h,p,e,i,v⟩
  obtain ⟨p,c,rfl⟩ := total_iff.mp e
  rw [← h]
  refine ⟨_,includes s y,(generates_iff s m).mpr rfl,_,(recursive m).mpr ⟨p,c,rfl⟩,?_⟩
  cases i
  · exact .inl ((acts_iff s m c _).mpr v)
  exact .inr ((acts_iff s m c _).mpr v)


theorem arrow_unique (m : ModelsZF M) (b : B ⊆ words s x) (c : C ⊆ words s x)
    (z : D ⊆ words s x)
    (u : Arrow W₀ K E₂ O₂ I₀ P₀ B₀ (prod I₀ W₀) (words s x) B D q)
    (v : Arrow W₀ K E₂ O₂ I₀ P₀ B₀ (prod I₀ W₀) (words s x) C D q) : B = C := by
  obtain ⟨y,j,p,k,n,_,_,_,rfl,rfl,g,h⟩ := u
  obtain ⟨_,_,_,_,_,_,_,_,rfl,e,_,l⟩ := v
  obtain ⟨rfl,e'⟩ := pair_inj.mp e
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e'
  obtain ⟨f,_,rfl⟩ := (word_eq s).mp j
  obtain ⟨p,a,rfl⟩ := (recursive m).mp k
  have eq := (generates_iff s m).mp g
  rw [eq] at b c z h l
  by_cases i : n = O
  · simp [i] at h l
    exact (signed_unique s ((acts_iff s m a _).mp h) ((acts_iff s m a _).mp l)
      b z c z).2 ⟨rfl,rfl⟩
  simp [i] at h l
  exact (signed_unique s ((acts_iff s m a _).mp h) ((acts_iff s m a _).mp l)
    z b z c).1 ⟨rfl,rfl⟩

theorem direct_bound (m : ModelsZFC M) (k : K ∈ M) (i : playZ x ∈ M)
    (a : A ∈ M) (b : ∀ B ∈ A, B ⊆ words s x) (n : Next M Ω₀ α)
    (c : ∀ B ∈ A, ∀ C ∈ A, Comp M K (words s x) B C) :
    Lists M α.toZFSet A := by
  have l := words_in s m.1 k i
  refine V3Main.arrows m a (palette_in m.1 l) m.1.omega_mem le_rfl n
    (palette_size s m.1 k i) (arrows_in m.1 k l a) ?_ ?_
  · intro D d q qr X x Y y u v
    exact arrow_unique s m.1 (b _ x) (b _ y) (b _ d)
      ((arrow_at x d qr).mp u) ((arrow_at y d qr).mp v)
  intro B h C j
  obtain ⟨y,r,e,p,t,v⟩ := c B h C j
  have u (n : ℕ) : pair p (natZ n) ∈ prod I₀ W₀ := pair_mem_prod.mpr ⟨t,natZ_in_omega _⟩
  have f (n : ℕ) : pair y (pair p (natZ n)) ∈ palette M (words s x) :=
    pair_mem_prod.mpr ⟨r,u _⟩
  rcases v with v|v
  · exact .inr ⟨_,f 1,(arrow_at j h (f 1)).mpr
      ⟨_,r,_,t,_,natZ_in_omega _,_,u 1,rfl,rfl,e,.inr ⟨by simp [natZ_inj],v⟩⟩⟩
  exact .inl ⟨_,f 0,(arrow_at h j (f 0)).mpr
    ⟨_,r,_,t,_,natZ_in_omega _,_,u 0,rfl,rfl,e,.inl ⟨rfl,v⟩⟩⟩

theorem direct_arithmetic (m : ModelsZF M) (k : K ∈ M) (o : K.IsOrdinal)
    (i : playZ x ∈ M)
    (c : ∀ B ∈ family M (words s x), ∀ C ∈ family M (words s x), Comp M K (words s x) B C) :
    ∃ α, Next (Fixed M (playZ x)) Ω₀ α ∧
      EqualSize (Fixed M (playZ x)) α.toZFSet (space (Fixed M (playZ x)) W₀) := by
  have t := fixedZFC m i
  have kk := Parameters.ord_mem (T := {playZ x}) m k o
  have j := (graph_iff m i k o (play_isFunc x)).mpr (own i)
  obtain ⟨y,a,d⟩ := in_fixed s m k o i
  obtain ⟨α,n⟩ := next_exists t.1 t.1.omega_mem
  refine ⟨α,n,arbitrary_counting m i y (includes s x) (K := K) ?_ d t.1.omega_mem a n
    (direct_bound s t kk j (family_mem m i y) (fun _ b => (family_iff.mp b).1) n
      fun B b C h => (comp_same m t.1).mp (c B b C h))⟩
  intro A b
  obtain ⟨_,_,rfl⟩ := (word_eq s).mp b
  exact play_isFunc _
end Direct

end
end V3Reflection
