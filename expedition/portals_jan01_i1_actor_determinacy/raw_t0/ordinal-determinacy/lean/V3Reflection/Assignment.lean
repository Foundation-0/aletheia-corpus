import V3Reflection.Closed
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

open V3Main
open Classical

def firstLetter (a : Letter L) (b : Letter (prod K K)) : Letter L :=
  if i : (unpack b).1.val ∈ L then ⟨_,i⟩ else a

def FirstLetter (K L o b y : Z) :=
  ∃ i ∈ K, ∃ j ∈ K, b = pair i j ∧ ((i ∈ L ∧ i = y) ∨ (i ∉ L ∧ y = o))

theorem first_decodes (m : ModelsZF M) (k : K ∈ M) (l : L ∈ M) (a : Letter L) :
    ∃ F ∈ M, Decodes F (firstLetter (K := K) a) := by
  let R := FirstLetter K L a.val
  let F := filterPairs (prod (prod K K) L) R
  have g : F ∈ M := by
    let w := fun j : Fin 3 => some (some (some j))
    let P := fun (_ : Z) (v : Forcing.Three (Fin 3) → Z) =>
      FirstLetter (v (w 0)) (v (w 1)) (v (w 2)) (v (some none)) (v none)
    have e : Expressible P := by unfold P FirstLetter;firstOrder
    have d : InModel M ![K,L,a.val] := by
      intro j;fin_cases j;exact k;exact l;exact m.trans _ l a.property
    unfold F
    exact Long.filter_in m (m.product (m.product k k) l) e d (fun _ _ _ => Iff.rfl)
  refine ⟨_,g,?_⟩
  intro b y i
  unfold F
  rw [pair_filterPairs,and_iff_right (pair_mem_prod.mpr ⟨b.property,i⟩)]
  constructor
  · rintro ⟨p,_,q,_,h,j⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp (h.symm.trans (parts b))
    unfold firstLetter
    rcases j with j|j
    · rw [dite_eq_left j.1];exact j.2
    rw [dite_eq_right j.1];exact j.2.symm
  rintro rfl
  refine ⟨_,(unpack b).1.property,_,(unpack b).2.property,parts b,?_⟩
  unfold firstLetter
  split
  · exact .inl ⟨by assumption,rfl⟩
  exact .inr ⟨by assumption,rfl⟩

def feed (s : L ⊆ K) (v : Play (Letter L)) : Script L (prod K K) :=
  fun n u => move (incl s u) (incl s (v n))

theorem feed_mem (m : ModelsZF M) (k : K ∈ M) (l : L ∈ M) (s : L ⊆ K)
    {v : Play (Letter L)} (a : playZ v ∈ M) : scriptZ (feed s v) ∈ M := by
  apply script_internal m l (m.product k k) (feed s v) (playZ v) L a l
    (fun E L i x _ u => ∃ z ∈ L, pair i z ∈ E ∧ u = pair x z)
    (by intros;firstOrder)
  intro i x y _
  constructor
  · rintro ⟨z,_,e,h⟩
    obtain rfl := (at_nat _ _).mp e
    exact h.symm
  exact fun h => ⟨_,(v i).property,(at_nat _ _).mpr rfl,h.symm⟩

theorem feed_first (s : L ⊆ K) (v : Play (Letter L)) (a : Letter L)
    (n) (u : Letter L) : firstLetter a (feed s v n u) = u := by
  apply Subtype.ext
  unfold feed firstLetter
  have d : (unpack (move (incl s u) (incl s (v n)))).1.val = u.val := by rw [unpack_move];rfl
  rw [dite_eq_left (d.symm ▸ u.property)]
  exact d

def Alphabet (M w K B z L : Z) :=
  ∀ a ∈ M, a ∈ L ↔ a ∈ w ∨
    ∃ i ∈ w, ∃ u ∈ B, ∃ b ∈ K, ∃ c ∈ K, pair i u ∈ z ∧ u = pair b c ∧ (a = b ∨ a = c)

def Front (w K B z u : Z) :=
  ∀ i ∈ w, ∀ p ∈ B, ∀ a ∈ K, ∀ b ∈ K, pair i p ∈ z → p = pair a b → pair i a ∈ u

def arena (M K F : Z) := (sequences M (prod K K)).sep fun z =>
  ∃ L ∈ M, Alphabet M W₀ K (prod K K) z L ∧ ∃ A ∈ M, pair L A ∈ F ∧
    ∃ u ∈ M, IsFunc W₀ L u ∧ Front W₀ K (prod K K) z u ∧ u ∈ A

theorem arena_def (m : ModelsZF M) (k : K ∈ M) (o : K.IsOrdinal) (f : OD M F) :
    Def M (Params {∅}) (arena M K F) := by
  have a : Def M (Params {∅}) K := parameter k (.inl o)
  have q := a.product a m
  have b := words_def m q
  let P := fun M (v : Option (Fin 5) → Z) =>
    v none ∈ v (some 0) ∧ ∃ L ∈ M,
      Alphabet M (v (some 1)) (v (some 2)) (v (some 3)) (v none) L ∧
      ∃ A ∈ M, pair L A ∈ v (some 4) ∧
        ∃ u ∈ M, IsFunc (v (some 1)) L u ∧
          Front (v (some 1)) (v (some 2)) (v (some 3)) (v none) u ∧ u ∈ A
  have c : Expressible P := by unfold P Alphabet Front;firstOrder
  apply Def.subsets m b (show arena M K F ⊆ sequences M (prod K K) from sep_subset)
    c ![sequences M (prod K K),W₀,K,prod K K,F]
  · intro j;fin_cases j;exact b;exact omega_def m;exact a;exact q;exact plain f
  intro z _
  rw [arena,mem_sep]
  rfl

variable {σ : Strategy (Letter (prod K K))} {s : L ⊆ K} {i₀ : Seat}
variable {v₀ x₀ : Play (Letter L)} {z₀ : Play (Letter (prod K K))}

theorem supervised (r : Stays L σ) (h : Runs i₀ σ (feed s v₀) x₀ z₀) :
    ∀ n, (z₀ n).val ∈ prod L L := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases a : turn n = i₀
    · rw [h.1 _ a]
      exact r z₀ n ih
    have g := turn_index (opposite_turn a)
    rw [g,h.2]
    exact pair_mem_prod.mpr ⟨(x₀ _).property,(v₀ _).property⟩

theorem alphabet_iff (m : ModelsZF M) (j : V3Main.Small M K L) (a : Y ∈ M)
    (e : Approx.Surjects W₀ L (playZ v₀)) (r : Stays L σ)
    (h : Runs i₀ σ (feed j.sub v₀) x₀ z₀) :
    Alphabet M W₀ K (prod K K) (playZ z₀) Y ↔ L = Y := by
  have p (t : Z) : (∃ i ∈ W₀, ∃ u ∈ prod K K, ∃ b ∈ K, ∃ c ∈ K,
       pair i u ∈ playZ z₀ ∧ u = pair b c ∧ (t = b ∨ t = c)) ↔ t ∈ L := by
    constructor
    · rintro ⟨_,i,_,_,_,_,_,_,g,rfl,d⟩
      obtain ⟨n,rfl⟩ := omegaZ_cases i
      have q := supervised r h n
      rw [(at_nat z₀ n).mp g] at q
      obtain ⟨u,w⟩ := pair_mem_prod.mp q
      exact d.elim (fun l => l.symm ▸ u) (fun l => l.symm ▸ w)
    intro t'
    obtain ⟨_,b,w⟩ := e.2 _ t'
    obtain ⟨n,rfl⟩ := omegaZ_cases b
    obtain rfl := (at_nat _ _).mp w
    rw [show (v₀ n).val = (incl j.sub (v₀ n)).val from rfl]
    exact ⟨_,natZ_in_omega _,_,(z₀ (playerIndex (other i₀) n)).property,_,j.sub (x₀ n).property,
      _,j.sub (v₀ n).property,(at_nat _ _).mpr rfl,by rw [h.2];rfl,.inr rfl⟩
  have q (t) : (t ∈ W₀ ∨ t ∈ L) ↔ t ∈ L := or_iff_right_of_imp fun u => j.omega u
  unfold Alphabet
  simp only [p,q]
  constructor
  · intro g
    ext t
    exact ⟨fun h => (g _ (m.trans _ j.mem h)).mpr h,fun h => (g _ (m.trans _ a h)).mp h⟩
  rintro rfl _ _
  rfl

theorem front_iff (a : Letter L) (r : Stays L σ) (h : Runs i₀ σ (feed s v₀) x₀ z₀)
    (u : Play (Letter L)) :
    Front W₀ K (prod K K) (playZ z₀) (playZ u) ↔ firstLetter a ∘ z₀ = u := by
  constructor
  · intro t
    funext n
    have q := supervised r h n
    rw [parts] at q
    have d := (at_nat u n).mp (t _ (natZ_in_omega n) _ (z₀ n).property _
      (unpack (z₀ n)).1.property _ (unpack (z₀ n)).2.property
        ((at_nat _ _).mpr rfl) (parts _))
    apply Subtype.ext
    simp only [Function.comp_apply,firstLetter,dite_eq_left (pair_mem_prod.mp q).1]
    exact d.symm
  rintro rfl _ b _ _ _ _ _ _ j p
  obtain ⟨n,rfl⟩ := omegaZ_cases b
  obtain rfl := (at_nat _ _).mp j
  have q := supervised r h n
  rw [parts] at q
  obtain ⟨rfl,rfl⟩ := pair_inj.mp (p.symm.trans (parts _))
  apply (at_nat _ _).mpr
  simp only [Function.comp_apply,firstLetter,dite_eq_left (pair_mem_prod.mp q).1]

theorem assignment (m : ModelsZF M) (k : ν.toZFSet ∈ M) (o : Ω₀ ≤ ν)
    (g : DeterminedOD M ν.toZFSet) (f : OD M F) (u : UniqueValues F) :
    ∃ i, Club M ν.toZFSet (fun L => ∀ A, pair L A ∈ F → Wins M L A i) := by
  have d := arena_def m k (isOrdinal_toZFSet _) f
  obtain ⟨i,σ,t,b⟩ := wins_iff.mp (two_letters m k o g _ (payoff_of_sub m d.1 sep_subset) d)
  refine ⟨i,(stays_club m k (Ordinal.toZFSet_subset_toZFSet_iff.mpr o) t).mono ?_⟩
  intro L h r A a
  obtain ⟨E,e,v⟩ := h.onto m
  obtain ⟨y,c⟩ := isFunc_iff_play.mp v.1
  subst E
  let l : Letter L := ⟨_,h.omega (natZ_in_omega 0)⟩
  obtain ⟨G,j,q⟩ := first_decodes m k h.mem l
  apply simulate m h.mem ⟨_,l.property⟩ (m.product k k) t (feed_mem m k h.mem h.sub e)
    (firstLetter l) j q (feed_first h.sub y l)
  intro x z _ z' p
  have w : playZ z ∈ arena M ν.toZFSet F ↔ playZ (firstLetter l ∘ z) ∈ A := by
    rw [arena,mem_sep,and_iff_right ((play_mem _).mpr z')]
    constructor
    · rintro ⟨Y,l',y',D,_,p',s,_,u',v',j'⟩
      obtain rfl := (alphabet_iff m h l' v r p).mp y'
      obtain rfl := u a p'
      obtain ⟨s,rfl⟩ := isFunc_iff_play.mp u'
      rwa [(front_iff l r p s).mp v']
    intro t
    exact ⟨_,h.mem,(alphabet_iff m h h.mem v r p).mpr rfl,_,snd_in m.trans (m.trans _ f.1 a),a,_,
      decoded_mem m (m.product k k) h.mem j q z',isFunc_iff_play.mpr ⟨_,rfl⟩,
      (front_iff l r p _).mpr rfl,t⟩
  have c := b z z' p.1
  cases i
  · exact w.mp c
  exact fun e => c (w.mpr e)

end
end V3Reflection
