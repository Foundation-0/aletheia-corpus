import V3Reflection.Param
namespace V3Reflection
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Search.Code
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

open UniversalDet.Stronger.Cone UniversalDet.Boundary UniversalDet.Boundary.Machine
open UniversalDet.Measure


def DeterminedFrom (M L K : Z) :=
  ∀ A, IsPayoff M K A → Def M (Params {L}) A → WinnerIn M K A

theorem determined_empty (m : ModelsZF M) (h : DeterminedOD M K) :
    DeterminedFrom M ∅ K := fun A a d => h A a (unparam m d)

def Primary (M w T z u : Z) :=
  ∀ i ∈ w, ∃ a ∈ w, ∃ b ∈ w, ∃ k ∈ w,
    pair i a ∈ u ∧ pair i k ∈ z ∧ Triple M T a b k

theorem primary (m : ModelsZF M) (z u : Stream) :
    Primary M W₀ (numTable M) (playZ z) (playZ u) ↔ ordinary ∘ z = u := by
  constructor
  · intro h
    funext n
    obtain ⟨a,w,b,s,k,_,i,j,t⟩ := h _ (natZ_in_omega n)
    obtain rfl := (at_nat _ _).mp i
    obtain rfl := (at_nat _ _).mp j
    obtain ⟨r,rfl⟩ := omegaZ_cases s
    have q := (triple m w (natZ_in_omega _)).mp t
    rw [← val_spec (u n),num_eq m,← val_spec (z n),natZ_inj] at q
    apply val_inj
    simp [ordinary,← q]
  rintro rfl _ h
  obtain ⟨n,rfl⟩ := omegaZ_cases h
  refine ⟨_,(ordinary (z n)).property,_,natZ_in_omega (val (z n)).unpair.2,_,(z n).property,
    (at_nat _ _).mpr rfl,(at_nat _ _).mpr rfl,
    (triple m (ordinary (z n)).property (natZ_in_omega _)).mpr ?_⟩
  change num M (natZ _) _ = _
  rw [num_eq m,Nat.pair_unpair,val_spec]

def Score (A : Z) (i : Seat) (x : Z) := x ∈ A ↔ i = .first

theorem score (A : Z) (i : Seat) (x : Z) : Score A i x ↔ Companion.Outcome i A x := by
  cases i <;> simp [Score,Companion.Outcome]

theorem coded_winner (m : ModelsZF M) (a : WinnerIn M W₀ A) :
    ∃ i, ∃ p : Stream, playZ p ∈ reals M ∧ ∀ z : Stream, playZ z ∈ reals M →
      Follows i (policy p) z → Score A i (playZ z) := by
  obtain ⟨i,p,b,h⟩ := (settled_iff m).mpr a
  exact ⟨_,_,b,fun z c t => (score _ _ _).mpr
    (h z ((real_ideal m).down c (track_le _ _)) t)⟩

theorem simulate_ideal {i : Seat} {p q : Stream} (h : Ideal M I)
    (a : playZ p ∈ I) (b : playZ q ∈ I)
    (k : ∀ z : Stream, playZ z ∈ I → Computes (playZ z) (playZ q) →
      Follows i (policy p) z → Score A i (playZ (ordinary ∘ z))) :
    Settled I A := by
  refine ⟨i,_,h.enacted i a b,?_⟩
  intro x u t
  obtain ⟨z,g⟩ := external_run i p (sendPair q) (track (other i) x)
  have v := k z (h.record a b u g) (record_base g) g.1
  rw [ordinary_run g t rfl] at v
  exact (score _ _ _).mp v

def Saturated (M w T R I : Z) :=
  (∀ x ∈ I, x ∈ R) ∧ (∃ x ∈ I, x = x) ∧
  (∀ x ∈ I, ∀ y ∈ R, Reduction M w T x y → y ∈ I) ∧
    ∀ x ∈ I, ∀ y ∈ I, ∃ z ∈ I, Reduction M w T z x ∧ Reduction M w T z y

theorem saturated_code (w t r i : ι) :
    Expressible (fun M v => Saturated M (v w) (v t) (v r) (v i)) := by
  unfold Saturated
  apply Expressible.conj (by firstOrder)
  apply Expressible.conj (by firstOrder)
  apply Expressible.conj
  · iterate 2 apply Expressible.boundedAll
    exact (reduction_code _ _ _ _).impl (by firstOrder)
  iterate 2 apply Expressible.boundedAll
  apply Expressible.bounded
  exact (reduction_code _ _ _ _).conj (reduction_code _ _ _ _)

theorem saturated (m : ModelsZF M) (v : I ∈ M) :
    Saturated M W₀ (numTable M) (reals M) I ↔ Ideal M I := by
  constructor
  · rintro ⟨s,⟨x,i,_⟩,d,c⟩
    refine ⟨v,fun _ j => s _ j,⟨_,i⟩,?_,?_⟩
    · intro a b j t
      have z := (real_ideal m).down (s _ j) t
      exact d _ j _ z ((reduced m (s _ j) z).mpr t)
    intro a b j k
    obtain ⟨z,l,h,r⟩ := c _ j _ k
    exact ⟨z,l,(reduced m (s _ l) (s _ j)).mp h,(reduced m (s _ l) (s _ k)).mp r⟩
  intro h
  obtain ⟨z,v⟩ := h.nonempty
  refine ⟨fun _ i => h.sub i,⟨_,v,rfl⟩,fun _ i _ j a =>
    h.down i ((reduced m (h.sub i) j).mp a),?_⟩
  intro x i y j
  obtain ⟨z,l,a,b⟩ := h.direct i j
  exact ⟨z,l,(reduced m (h.sub l) (h.sub i)).mpr a,(reduced m (h.sub l) (h.sub j)).mpr b⟩

def Problem (M w T R P B F S L t A : Z) :=
  (∀ u ∈ A, u ∈ R) ∧ From M L A ∧
  ∃ I ∈ M, t ∈ I ∧ Saturated M w T R I ∧ ¬ Decided w P B F S I A

theorem problem_code (w t r p b f s l x a : ι) :
    Expressible (fun M v => Problem M (v w) (v t) (v r) (v p) (v b) (v f) (v s) (v l) (v x) (v a)) := by
  unfold Problem
  apply Expressible.conj (by firstOrder)
  apply Expressible.conj (from_code _ _)
  apply Expressible.bound
  apply Expressible.conj (by firstOrder)
  exact (saturated_code _ _ _ _).conj (decided_code _ _ _ _ _ _ _).neg

def failures (M L t : Z) :=
  (space M (reals M)).sep fun A => Def M (Params {L}) A ∧
    ∃ I, t ∈ I ∧ Ideal M I ∧ ¬ Settled I A

local notation "P₀" => Positions M W₀
local notation "B₀" => Book M
local notation "F₀" => rounds Seat.first
local notation "S₀" => rounds Seat.second
local notation "R₀" => reals M

theorem problem (m : ModelsZF M) (l : L ∈ M) (a : A ∈ M) :
    Problem M W₀ (numTable M) R₀ P₀ B₀ F₀ S₀ L t A ↔ A ∈ failures M L t := by
  rw [failures,mem_sep,in_space,Problem,from_iff m l a]
  constructor
  · rintro ⟨u,d,I,v,e,k,h⟩
    have p := (saturated m v).mp k
    exact ⟨⟨fun _ j => u _ j,a⟩,d,I,e,p,fun t => h ((decided m p).mpr t)⟩
  rintro ⟨⟨u,_⟩,d,I,e,p,h⟩
  exact ⟨fun _ j => u j,d,I,p.mem,e,(saturated m p.mem).mpr p,fun t => h ((decided m p).mp t)⟩

theorem failures_mem (m : ModelsZF M) (l : L ∈ M) (t' : t ∈ M) : failures M L t ∈ M := by
  let v := ![W₀,numTable M,R₀,P₀,B₀,F₀,S₀,L,t]
  have q := (problem_code (some 0) (some 1) (some 2) (some 3) (some 4) (some 5) (some 6)
    (some 7) (some 8) none).sep m ((reals_def (x := L) m).power m).1 v (by
      intro j; fin_cases j; exact m.omega_mem; exact Boundary.table_mem m; exact (real_ideal m).mem
      exact positions_in m m.omega_mem; exact book_mem m; exact rounds_mem m _; exact rounds_mem m _
      exact l;exact t')
  have h : failures M L t = (space M R₀).sep
      (Problem M W₀ (numTable M) R₀ P₀ B₀ F₀ S₀ L t) := by
    ext A
    rw [mem_sep]
    exact ⟨fun i => ⟨(mem_sep.mp i).1,(problem m l (mem_sep.mp i).2.1.1).mpr i⟩,
      fun i => (problem m l (in_space.mp i.1).2).mp i.2⟩
  rw [h]
  exact q

def Selects (M w T R P B F S L t A : Z) :=
  ∃ Y ∈ M, (∀ y ∈ M, y ∈ Y ↔ Problem M w T R P B F S L t y) ∧ First M L Y A

theorem selects_code (w t r p b f s l x a : ι) :
    Expressible (fun M v => Selects M (v w) (v t) (v r) (v p) (v b) (v f) (v s) (v l) (v x) (v a)) := by
  unfold Selects
  apply Expressible.bound
  apply Expressible.conj
  · apply Expressible.univ
    exact Expressible.iff (by firstOrder) (problem_code _ _ _ _ _ _ _ _ _ _)
  apply first_code

theorem selects (m : ModelsZF M) (l : L ∈ M) (t' : t ∈ M) :
    Selects M W₀ (numTable M) R₀ P₀ B₀ F₀ S₀ L t A ↔ First M L (failures M L t) A := by
  constructor
  · rintro ⟨Y,i,k,g⟩
    have e : Y = failures M L t := by
      ext z
      exact ⟨fun j => (problem m l (m.trans _ i j)).mp ((k _ (m.trans _ i j)).mp j),
        fun j => (k _ ((mem_sep.mp j).2.1.1)).mpr ((problem m l (mem_sep.mp j).2.1.1).mpr j)⟩
    exact e ▸ g
  exact fun a => ⟨_,failures_mem m l t',fun _ j => (problem m l j).symm,a⟩

def ballot (M L : Z) := (reals M).sep fun t =>
  ∃ A ∈ M, First M L (failures M L t) A ∧
    ∃ u ∈ reals M, Primary M W₀ (numTable M) t u ∧ u ∈ A

theorem ballot_def (m : ModelsZF M) (l : L ∈ M) : Def M (Params {L}) (ballot M L) := by
  let P := fun (M : Z) (v : Option (Fin 8) → Z) =>
    ∃ A ∈ M, Selects M (v (some 0)) (v (some 1)) (v (some 2)) (v (some 3))
        (v (some 4)) (v (some 5)) (v (some 6)) (v (some 7)) (v none) A ∧
      ∃ u ∈ v (some 2), Primary M (v (some 0)) (v (some 1)) (v none) u ∧ u ∈ A
  have code : Expressible P := by
    unfold P Primary Triple
    apply Expressible.bound
    apply Expressible.conj (selects_code _ _ _ _ _ _ _ _ _ _) (by firstOrder)
  apply Def.subsets m (reals_def m) (show ballot M L ⊆ R₀ from sep_subset)
    code ![W₀,numTable M,R₀,P₀,B₀,F₀,S₀,L]
  · intro i; fin_cases i
    exact omega_def m; exact plain (table_def m); exact reals_def m; exact plain (positions_od m)
    exact plain (book_od m); exact plain (rounds_od m _);exact plain (rounds_od m _);exact own l
  intro z i
  change (∃ A ∈ M, Selects M W₀ (numTable M) R₀ P₀ B₀ F₀ S₀ L z A ∧
    ∃ u ∈ R₀, Primary M W₀ (numTable M) z u ∧ u ∈ A) ↔ _
  rw [ballot,mem_sep]
  simp only [selects m l i]
  apply iff_and_self.mpr
  rintro ⟨A,_,d,_⟩
  obtain ⟨_,_,I,h,e,_⟩ := mem_sep.mp d.1
  exact e.sub h

theorem ballot_at (m : ModelsZF M) (l : L ∈ M) {z : Stream} (i : playZ z ∈ R₀)
    (d : First M L (failures M L (playZ z)) A) :
    playZ z ∈ ballot M L ↔ playZ (ordinary ∘ z) ∈ A := by
  rw [ballot,mem_sep,and_iff_right i]
  constructor
  · rintro ⟨_,_,q,y,h,r,v⟩
    obtain rfl := first_unique m (failures_mem m l (word.mp i).1) d q
    obtain ⟨y,_,rfl⟩ := as_play h
    rwa [(primary m _ _).mp r]
  exact fun k => ⟨_,(mem_sep.mp d.1).2.1.1,d,_,(real_ideal m).down i (ordinary_le z),
    (primary m _ _).mpr rfl,k⟩

theorem payoff_of_sub (_m : ModelsZF M) (a : A ∈ M) (s : A ⊆ sequences M K) :
    IsPayoff M K A :=
  ⟨a,fun _ j => isFunc_iff_play.mp (word.mp (s j)).2⟩

theorem payoff_sub (m : ModelsZF M) (a : IsPayoff M K A) : A ⊆ sequences M K :=
  fun _ i => word.mpr ⟨m.trans _ a.1 i,isFunc_iff_play.mpr (a.2 _ i)⟩

theorem simultaneous (m : ModelsZF M) (l : L ∈ M) (g : DeterminedFrom M L W₀) :
    ∃ t ∈ reals M, ∀ I, Ideal M I → t ∈ I →
      ∀ A, IsPayoff M W₀ A → Def M (Params {L}) A → Settled I A := by
  have d := ballot_def m l
  obtain ⟨i,p,b,c⟩ := coded_winner m (g _ (payoff_of_sub m d.1 sep_subset) d)
  refine ⟨_,b,?_⟩
  intro I h k A a u
  by_contra r
  have j : A ∈ failures M L (playZ p) := mem_sep.mpr
    ⟨in_space.mpr ⟨payoff_sub m a,a.1⟩,u,_,k,h,r⟩
  obtain ⟨B,f⟩ := first_exists m l (failures_mem m l (word.mp b).1) j u
  obtain ⟨_,v,J,t,e,n⟩ := mem_sep.mp f.1
  apply n
  apply simulate_ideal (i := i) e t t
  intro z s w y
  have x := e.sub s
  have d : B ∈ failures M L (playZ z) := mem_sep.mpr
    ⟨(mem_sep.mp f.1).1,v,_,s,e,n⟩
  have sub : failures M L (playZ z) ⊆ failures M L (playZ p) := by
    intro Q j
    obtain ⟨o,b,R,g,r,t⟩ := mem_sep.mp j
    exact mem_sep.mpr ⟨o,b,_,r.down g w,r,t⟩
  have r := first_narrow m l (failures_mem m l (word.mp x).1) sub f d
  exact (ballot_at m l x r).symm.trans (c z x y)

theorem ideal_base (m : ModelsZF M) (h : DeterminedOD M W₀) :
    ∃ t ∈ reals M, ∀ I, Ideal M I → t ∈ I → WinningIdeal M I := by
  obtain ⟨t,b,e⟩ := simultaneous m m.empty (determined_empty m h)
  exact ⟨_,b,fun I i k A a u => e I i k A a (plain u)⟩

end
end V3Reflection
