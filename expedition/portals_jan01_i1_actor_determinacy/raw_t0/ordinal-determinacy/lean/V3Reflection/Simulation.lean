import V3Reflection.Selection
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


variable {i₀ : Seat} {σ : Strategy (Letter B)} {f : Script X B}

def track (i : Seat) (z : Play (Letter X)) : Play (Letter X) :=
  fun n => z (playerIndex i n)

def Trace (w X R z p : Z) :=
  ∀ j ∈ w, ∀ k ∈ w, pair j k ∈ R → ∀ u ∈ X, pair k u ∈ z → pair j u ∈ p

theorem trace_iff (i : Seat) (z p : Play (Letter X)) :
    Trace W₀ X (rounds i) (playZ z) (playZ p) ↔ p = track i z := by
  constructor
  · intro h
    exact funext fun j => Subtype.ext ((at_nat p j).mp (h _ (natZ_in_omega j)
      _ (natZ_in_omega _) ((rounds_at i j _).mpr rfl) _ (track i z j).property
      ((at_nat z _).mpr rfl)))
  rintro rfl _ a _ b h _ _ k
  obtain ⟨j,rfl⟩ := omegaZ_cases a
  obtain rfl := (rounds_at _ _ _).mp h
  obtain rfl := (at_nat _ _).mp k
  exact (at_nat _ _).mpr rfl

theorem track_mem (m : ModelsZF M) (hx : X ∈ M)
    (i : Seat) {z : Play (Letter X)} (h : playZ z ∈ M) : playZ (track i z) ∈ M := by
  let P := fun (_ : Z) (v : Option (Fin 4) → Z) => ∃ j ∈ v (some 0), ∃ u ∈ v (some 1),
    v none = pair j u ∧ ∃ k ∈ v (some 0), pair j k ∈ v (some 2) ∧ pair k u ∈ v (some 3)
  have c : Expressible P := by unfold P; firstOrder
  let a := ![W₀,X,rounds i,playZ z]
  have e : playZ (track i z) = (prod W₀ X).sep fun t => P M (bindVar t a) := by
    ext t
    rw [mem_sep]
    constructor
    · intro l
      obtain ⟨j,rfl⟩ := mem_range.mp l
      exact ⟨pair_mem_prod.mpr ⟨natZ_in_omega j,(track i z j).property⟩,_,natZ_in_omega j,
        _,(track i z j).property,rfl,_,natZ_in_omega _,(rounds_at i j _).mpr rfl,
        (at_nat z _).mpr rfl⟩
    rintro ⟨_,j,hj,u,_,r,k,hk,p,q⟩
    change t = pair j u at r
    rw [r]
    exact (trace_iff i z _).mpr rfl j hj k hk p u (pair_mem_prod.mp (r ▸ ‹t ∈ prod W₀ X›)).2 q
  rw [e]
  exact c.sep m (m.product m.omega_mem hx) a (by
    intro j; fin_cases j; exact m.omega_mem; exact hx; exact rounds_mem m _; exact h)

def Answer (w X B R S U V G F p a : Z) :=
  ∃ n ∈ w, IsFunc n X p ∧ (∃ j ∈ w, pair j n ∈ R) ∧
    ∃ x ∈ U, Trace w X S p x ∧ ∃ z ∈ V, pair x z ∈ G ∧
      ∃ b ∈ B, pair n b ∈ z ∧ pair b a ∈ F

def response (M X B R S G F : Z) :=
  Answer W₀ X B R S (sequences M X) (sequences M B) G F

theorem answer_mem (m : ModelsZF M) (hx : X ∈ M) (hb : B ∈ M) (hr : R ∈ M)
    (hs : S ∈ M) (hg : G ∈ M) (hf : F ∈ M) :
    filterPairs (prod (Positions M X) X) (response M X B R S G F) ∈ M := by
  let P := fun (_ : Z) (v : Option (Option (Option (Fin 9))) → Z) =>
    let w := fun j => v (some (some (some j)))
    Answer (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 8) (v (some none)) (v none)
  have c : Expressible P := by unfold P Answer Trace; dsimp only; firstOrder
  obtain ⟨p,h⟩ := c
  apply m.filter (m.product (positions_in m hx) hx) _
    ![W₀,X,B,R,S,sequences M X,sequences M B,G,F] (by
      intro j; fin_cases j
      exact m.omega_mem; exact hx; exact hb; exact hr; exact hs
      exact sequences_in m hx; exact sequences_in m hb; exact hg; exact hf) p
  intro x a y b z e
  apply h M m.trans (fun _ => False) _
  rintro (_|(_|(_|i)))
  · exact b
  · exact a
  · exact m.trans _ (m.product (positions_in m hx) hx) e
  fin_cases i
  exact m.omega_mem; exact hx; exact hb; exact hr; exact hs
  exact sequences_in m hx; exact sequences_in m hb; exact hg; exact hf

theorem adapt (m : ModelsZF M) (hx : X ∈ M) (ha : a ∈ X) (hc : C ∈ M) :
    ∃ σ : Strategy (Letter X), strategyZ σ ∈ M ∧ ∀ l u, u ∈ X → pair (posZ l) u ∈ C →
      (∀ v ∈ X, pair (posZ l) v ∈ C → v = u) → (σ l).val = u := by
  let Strict := fun X C p u : Z => pair p u ∈ C ∧ ∀ v ∈ X, pair p v ∈ C → v = u
  let Q := fun X C a p u : Z => Strict X C p u ∨ u = a ∧ ¬ ∃ t ∈ X, Strict X C p t
  let P := fun (_ : Z) (v : Option (Option (Option (Fin 3))) → Z) =>
    Q (v (some (some (some 0)))) (v (some (some (some 1)))) (v (some (some (some 2))))
      (v (some none)) (v none)
  have c : Expressible P := by unfold P Q Strict; firstOrder
  let G := filterPairs (prod (Positions M X) X) (Q X C a)
  have g : G ∈ M := by
    obtain ⟨p,h⟩ := c
    apply m.filter (m.product (positions_in m hx) hx) _ ![X,C,a] (by
      intro j; fin_cases j; exact hx; exact hc; exact m.trans _ hx ha) p
    intro x i y j z e
    apply h M m.trans (fun _ => False) _
    rintro (_|(_|(_|l)))
    · exact j
    · exact i
    · exact m.trans _ (m.product (positions_in m hx) hx) e
    fin_cases l; exact hx; exact hc; exact m.trans _ hx ha
  have h : IsFunc (Positions M X) X G := by
    refine isFunc_iff.mpr ⟨sep_subset,?_,?_⟩
    · intro p y z u v
      obtain ⟨i,f⟩ := pair_filterPairs.mp u
      obtain ⟨j,k⟩ := pair_filterPairs.mp v
      have hy := (pair_mem_prod.mp i).2
      have hz := (pair_mem_prod.mp j).2
      rcases f with f|f <;> rcases k with k|k
      · exact k.2 _ hy f.1
      · exact (k.2 ⟨_,hy,f⟩).elim
      · exact (f.2 ⟨_,hz,k⟩).elim
      exact f.1.trans k.1.symm
    intro p hp
    by_cases e : ∃ t ∈ X, Strict X C p t
    · obtain ⟨t,y,k⟩ := e
      exact ⟨t,y,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hp,y⟩,.inl k⟩⟩
    exact ⟨_,ha,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hp,ha⟩,.inr ⟨rfl,e⟩⟩⟩
  obtain ⟨σ,e⟩ := (ExteriorHigh.strategy_iff m hx).mp h
  refine ⟨σ,e.symm ▸ g,?_⟩
  intro l u hu j k
  apply (strategyZ_at σ l u).mp
  rw [e]
  exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨position m hx l,hu⟩,.inl ⟨j,k⟩⟩

def Decodes (F : Z) (d : Letter B → Letter X) :=
  ∀ b : Letter B, ∀ a ∈ X, pair b.val a ∈ F ↔ (d b).val = a

theorem simulate (m : ModelsZF M) (hx : X ∈ M) (ha : X.Nonempty)
    (hb : B ∈ M) (hs : strategyZ σ ∈ M) (hf : scriptZ f ∈ M)
    (dec : Letter B → Letter X) (hF : F ∈ M) (dc : Decodes F dec)
    (ds : ∀ n u, dec (f n u) = u)
    (win : ∀ (x : Play (Letter X)) (z : Play (Letter B)),
      playZ x ∈ M → playZ z ∈ M → Runs i₀ σ f x z →
      Companion.Outcome i₀ A (playZ (dec ∘ z))) : Wins M X A i₀ := by
  let j := other i₀
  let G := runGraph M i₀ σ f
  let C := filterPairs (prod (Positions M X) X)
    (response M X B (rounds i₀) (rounds j) G F)
  have h : C ∈ M := answer_mem m hx hb (rounds_mem m _) (rounds_mem m _)
    (runs_mem m hx hb hf i₀ hs) hF
  obtain ⟨a,ha⟩ := ha
  obtain ⟨τ,t,r⟩ := adapt m hx ha h
  refine ⟨τ,t,?_⟩
  intro x he p
  have v := track_mem m hx j (z := x) he
  obtain ⟨z,hz,k⟩ := run_exists m hx hb hf i₀ hs v
  have e : dec ∘ z = x := by
    funext n
    by_cases b : turn n = i₀
    · rw [p n b]
      symm
      apply Subtype.ext
      refine r _ _ (dec (z n)).property ?_ ?_
      · apply pair_filterPairs.mpr
        refine ⟨pair_mem_prod.mpr ⟨position m hx _,(dec (z n)).property⟩,
          _,natZ_in_omega n,Match.history x n,⟨_,natZ_in_omega (n/2),
            (rounds_at _ _ _).mpr (congrArg natZ (turn_index b).symm)⟩,
          _,(play_mem _).mpr v,?_,_,(play_mem _).mpr hz,(runs_at m hb v hz).mpr k,
          _,(z n).property,(at_nat z n).mpr rfl,(dc (z n) _ (dec (z n)).property).mpr rfl⟩
        intro l i w j' y u hu d
        obtain ⟨l,rfl⟩ := omegaZ_cases i
        obtain rfl := (rounds_at _ _ _).mp y
        obtain ⟨t,_,k⟩ := (Match.history_mem x n _).mp d
        obtain ⟨a,e⟩ := pair_inj.mp k
        obtain rfl := natZ_inj.mp a
        exact (at_nat _ _).mpr e.symm
      intro u hu d
      obtain ⟨l,hl,p',_,y,hy,tr,w,hw,q,b',hb',s',d'⟩ := (pair_filterPairs.mp d).2
      obtain ⟨l,rfl⟩ := omegaZ_cases hl
      obtain ⟨t,eq,p''⟩ := posZ_onto p'
      obtain rfl := posZ_injective p''
      rw [prefixAt,List.length_ofFn] at eq
      obtain rfl := eq
      obtain ⟨y,hy₀,rfl⟩ := as_play hy
      obtain ⟨w,hw₀,rfl⟩ := as_play hw
      obtain rfl := (at_nat w _).mp s'
      have q' := (runs_at m hb hy₀ hw₀).mp q
      have a : w n = z n := by
        apply q'.prefix k (n+1) _ n (Nat.lt_succ_self _)
        intro l g
        have l' : playerIndex j l < n := by
          have ne : playerIndex j l ≠ n := by
            intro e
            have a : i₀ = other i₀ := b.symm.trans (e ▸ player_turn j l)
            cases i₀ <;> contradiction
          change playerIndex j l < n+1 at g
          omega
        exact Subtype.ext ((at_nat y l).mp (tr _ (natZ_in_omega l) _ (natZ_in_omega _)
          ((rounds_at _ _ _).mpr rfl) _ (x (playerIndex j l)).property
          ((Match.history_mem x n _).mpr ⟨_,l',rfl⟩)))
      exact ((dc _ _ hu).mp d').symm.trans (congrArg (fun b => (dec b).val) a)
    have o : turn n = j := by unfold j; cases i₀ <;> cases e : turn n <;> simp_all [other]
    have a := turn_index o
    exact (congrArg (dec ∘ z) a).trans ((congrArg dec (k.2 _)).trans
      ((ds _ _).trans (congrArg x a.symm)))
  exact e ▸ win _ _ v hz k

end
end V3Reflection
