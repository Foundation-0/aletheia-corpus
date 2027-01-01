import V3Reflection.DirectScore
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

variable {i : Seat}
theorem pops_prim : Primrec₂ pops := by
  let g := fun (_ : ℕ) (q : ℕ × ℕ) => (q.2-1).unpair.1
  have h : Primrec₂ g := Primrec₂.uncurry.mp
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.nat_sub.comp (.comp .snd .snd) (.const 1))))
  apply (Primrec.nat_rec Primrec.id h).of_eq
  intro a n
  induction n with
  | zero => rfl
  | succ n ih =>
    change (_ - 1).unpair.1 = ((Nat.pair a (Nat.pair n (pops a n))).unpair.2.unpair.2 - 1).unpair.1
    rw [ih,Nat.unpair_pair,Nat.unpair_pair]

theorem getAt_prim : Primrec₂ getAt := by
  apply Primrec₂.uncurry.mp
  have x : Primrec (fun t : ℕ × ℕ => t.1.unpair) := .comp .unpair .fst
  exact Primrec.snd.comp (Primrec.unpair.comp (Primrec.nat_sub.comp
    (pops_prim.comp (.comp .snd x)
      (Primrec.nat_sub.comp (.comp .fst x) (.comp .succ .snd))) (.const 1)))

def decode (n : ℕ) := (List.range n.unpair.1).map (getAt n)

theorem decode_prim : Primrec decode :=
  Primrec.list_map (.comp .list_range (.comp .fst .unpair)) getAt_prim

theorem inverse (l : List ℕ) : decode (d l) = l := by
  let p : Stream := fun i => digit (l.getD i 0)
  have v : prefixAt p l.length = l.map digit := by
    apply List.ext_getElem (by rw [Search.prefix_length,List.length_map])
    intro i a b
    have c : i < l.length := by simpa using b
    simp only [prefixAt,List.getElem_ofFn,List.getElem_map,p,List.getD_eq_getElem?_getD,
      List.getD_getElem?,dite_eq_left c]
  have e : (d l).unpair.1 = l.length := by simp [d,number]
  unfold decode
  apply List.ext_getElem (by rw [List.length_map,List.length_range,e])
  intro i a b
  rw [List.getElem_map,List.getElem_range,d,← v,getAt_prefix _ _ _ b]
  simp only [p,val_digit,List.getD_eq_getElem?_getD,List.getD_getElem?,dite_eq_left b]

def insertProgram (p : List ℕ → ℕ) : ℕ → ℕ := p ∘ decode
def readProgram (f : ℕ → ℕ) : List ℕ → ℕ := f ∘ d

theorem total_iff {p : List ℕ → ℕ} :
    Computable p ↔ ∃ f, Computable f ∧ readProgram f = p := by
  refine ⟨fun h => ⟨insertProgram p,h.comp decode_prim.to_comp,?_⟩,?_⟩
  · funext l
    simp [insertProgram,readProgram,inverse]
  rintro ⟨f,c,rfl⟩
  exact c.comp d_prim.to_comp

def programRule (w P H p f t : Z) (i : Seat) :=
  ∀ n ∈ w, ∃ k ∈ w, (if isFirst i then k = n else k = insert n n) ∧
    ∃ q ∈ P, IsFunc k w q ∧ (∀ a ∈ q, a ∈ f) ∧
    ∃ j ∈ w, pair q j ∈ H ∧ ∃ z ∈ w, pair j z ∈ p ∧ pair n z ∈ t

def tape (f : ℕ → ℕ) := playZ (ii f)
theorem tape_eq (f : ℕ → ℕ) (j : ℕ) :
    pair (natZ j) z ∈ tape f ↔ natZ (f j) = z := at_nat (ii f) j

theorem seen_eq (i : Seat) (n : ℕ) :
    (if isFirst i then k = natZ n else k = insert (natZ n) (natZ n)) ↔ k = natZ (seen i n) := by
  cases i <;> simp [seen,isFirst,natZ_step]

theorem numbered (m : ModelsZF M) (f : ℕ → ℕ) (j : ℕ) :
    pair (posZ (prefixAt (ii f) j)) z ∈ Book M ↔ natZ (d (prefixAt f j)) = z := by
  rw [book_pair m]
  simp only [prefixAt,d,ii,List.map_ofFn]
  rfl

theorem rule_iff (m : ModelsZF M) (i : Seat) (p f g : ℕ → ℕ) :
    programRule W₀ (Positions M W₀) (Book M) (tape p) (tape f) (tape g) i ↔
    responses i (readProgram p) f = g := by
  have u (j) : posZ (prefixAt (ii f) j) ⊆ tape f := by
    intro a t
    obtain ⟨k,_,rfl⟩ := (Match.history_mem _ _ _).mp t
    exact (at_nat _ _).mpr rfl
  constructor
  · intro h
    funext n
    obtain ⟨k,_,a,q,_,b,c,j,_,e,z,_,l,w⟩ := h _ (natZ_in_omega n)
    obtain rfl := (seen_eq _ _).mp a
    obtain rfl := Match.agree b (Match.history (ii f) _) (isFunc_unique (play_isFunc (ii f)))
      (fun _ v => c _ v) (u _)
    obtain rfl := (numbered m f _).mp e
    obtain rfl := (tape_eq p _).mp l
    exact natZ_inj.mp ((tape_eq g _).mp w).symm
  rintro rfl n j
  obtain ⟨n,rfl⟩ := omegaZ_cases j
  exact ⟨_,natZ_in_omega _,(seen_eq _ _).mpr rfl,_,position m m.omega_mem _,
    Match.history _ _,fun _ a => u _ a,_,natZ_in_omega _,(numbered m _ _).mpr rfl,
    _,natZ_in_omega _,(tape_eq _ _).mpr rfl,(tape_eq _ _).mpr rfl⟩
end Direct

end
end V3Reflection
