module

public import AbcConjecture.Foundations.Tiling.TensorNetwork.Defs
public import AbcConjecture.Foundations.Tiling.TensorNetwork.HiddenVariables

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.NetworkSteps
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type}

abbrev Q (D : CapData B) : Type := D.A ⊕ D.J ⊕ D.J

def nd (D : CapData B) : Q D → B := Sum.elim D.node (Sum.elim D.pairNode D.pairNode)

def partyCap (D : CapData B) : Q D → Option D.C := Sum.elim D.capOf (Sum.elim (fun j => some (D.pairCap j)) fun _ => none)

variable {D : CapData B}

def Acted (H : Finset D.C) (q : Q D) : Prop := ∃ i ∈ H, partyCap D q = some i

def Holds (H : Finset D.C) (q : Q D) : Prop := Acted H q ∨ (q.isLeft ∧ D.pt (nd D q) = true)

theorem not_acted_empty (q : Q D) : ¬Acted ∅ q := fun ⟨_, h, _⟩ => notMem_empty _ h

theorem acted_insert {H : Finset D.C} {i : D.C} {q : Q D} :
    Acted (insert i H) q ↔ partyCap D q = some i ∨ Acted H q := by simp [Acted]

theorem acted_singleton {i : D.C} {q : Q D} : Acted {i} q ↔ partyCap D q = some i := by simp [Acted]

theorem not_acted_of_cap {H : Finset D.C} {i : D.C} (hi : i ∉ H) {q : Q D} (hq : partyCap D q = some i) :
    ¬Acted H q := fun ⟨_, h, e⟩ => hi (Option.some.inj (e.symm.trans hq) ▸ h)

section good
variable [Fintype B] [DecidableEq B] {ε γ₀ : ℝ} (hD : D.Good ε γ₀)
include hD

omit [Fintype B] in
theorem pairNode_eq (j : D.J) : D.pairNode j = D.capNode (D.pairCap j) := hD.cap_node _ _ (hD.capOf_pairVertex_eq j)

omit [Fintype B] in
theorem node_eq_capNode_of_cap {i : D.C} : ∀ {q : Q D}, partyCap D q = some i → nd D q = D.capNode i
  | .inl a, h => hD.cap_node a i h
  | .inr (.inl j), h => (pairNode_eq hD j).trans (congrArg D.capNode (Option.some.inj h))
  | .inr (.inr _), h => nomatch h

omit [Fintype B] in
theorem not_holds_of_cap {H : Finset D.C} {i : D.C} (hi : i ∉ H) {q : Q D} (hq : partyCap D q = some i) :
    ¬Holds H q := by
  rintro (h | ⟨-, h⟩)
  · exact not_acted_of_cap hi hq h
  · rw [node_eq_capNode_of_cap hD hq, hD.pt_cap] at h
    exact Bool.false_ne_true h

end good

variable (t : Tables D Z W)

abbrev Ent : Type := (B → t.Lb) × (D.J → t.Dm)
abbrev IdleEntryLetters : Type := t.Lb × t.Dm
abbrev Out : Type := ∀ j, t.Dc j

def known : Q D → Ent t → IdleEntryLetters t
  | .inl a, e => (e.1 (D.node a), Classical.arbitrary _)
  | .inr (.inl j), e => (e.1 (D.pairNode j), e.2 j)
  | .inr (.inr j), e => (Classical.arbitrary _, e.2 j)

def post : Q D → IdleEntryLetters t → Out t → ℚ
  | .inr (.inl j), k, o => t.η j k.1 (o j) k.2
  | _, _, _ => 1

open Classical in
def slot (a : Prop) (q : Q D) (k x : IdleEntryLetters t) (o : Out t) : ℚ := if a then post t q k o else ind (x = k)

theorem slot_pos {a : Prop} (h : a) (q : Q D) (k x : IdleEntryLetters t) (o : Out t) : slot t a q k x o = post t q k o :=
  ite_eq_left h

theorem slot_neg {a : Prop} (h : ¬a) (q : Q D) (k x : IdleEntryLetters t) (o : Out t) : slot t a q k x o = ind (x = k) :=
  ite_eq_right h

def slots (a : Prop) (q : Q D) (ι₀ : Z₀) (k x : Z₀ → IdleEntryLetters t) (o : Out t) : ℚ :=
  slot t a q (k ι₀) (x ι₀) o * ind (∀ ι, ι ≠ ι₀ → x ι = k ι)

theorem slots_neg {a : Prop} (h : ¬a) (q : Q D) (ι₀ : Z₀) (k x : Z₀ → IdleEntryLetters t) (o : Out t) :
    slots t a q ι₀ k x o = ind (x = k) := by
  rw [slots, slot_neg t h, ← ind_and]
  refine ind_congr ⟨fun ⟨h₀, h₁⟩ => funext fun ι => ?_, fun e => by simp [e]⟩
  by_cases hι : ι = ι₀
  exacts [hι ▸ h₀, h₁ ι hι]

def entryLocalFactor (V : Type) (H : Finset D.C) : V ⊕ Q D → Ent t → IdleEntryLetters t × Out t → ℚ :=
  Sum.elim (fun _ _ _ => 1) fun q e x => slot t (Acted H q) q (known t q e) x.1 x.2

def entry [Fintype B] [DecidableEq B] (V : Type) [Fintype V] (H : Finset D.C) : (V ⊕ Q D → IdleEntryLetters t × Out t) → ℚ :=
  hs (fun _ => 1) (entryLocalFactor t V H)

section swap
variable [DecidableEq Z₀] (c : B → Option Z₀)

def swp (e : Ent t × (Z₀ → Ent t)) : Ent t × (Z₀ → Ent t) :=
  ((fun b => (c b).elim (e.1.1 b) fun ι => (e.2 ι).1 b,
      fun j => (c (D.pairNode j)).elim (e.1.2 j) fun ι => (e.2 ι).2 j),
    fun ι => (fun b => if c b = some ι then e.1.1 b else (e.2 ι).1 b,
      fun j => if c (D.pairNode j) = some ι then e.1.2 j else (e.2 ι).2 j))

theorem swap_swap₂ (e : Ent t × (Z₀ → Ent t)) : swp t c (swp t c e) = e := by
  refine Prod.ext (Prod.ext (funext fun b => ?_) (funext fun j => ?_))
    (funext fun ι => Prod.ext (funext fun b => ?_) (funext fun j => ?_))
  · cases h : c b <;> simp [swp, h]
  · cases h : c (D.pairNode j) <;> simp [swp, h]
  · by_cases h : c b = some ι <;> simp [swp, h]
  · by_cases h : c (D.pairNode j) = some ι <;> simp [swp, h]

theorem known_swap_fst (e : Ent t × (Z₀ → Ent t)) (q : Q D) :
    known t q (swp t c e).1 = (c (nd D q)).elim (known t q e.1) fun ι => known t q (e.2 ι) := by
  rcases q with a | j | j
  · cases h : c (D.node a) <;> simp [known, swp, nd, h]
  · cases h : c (D.pairNode j) <;> simp [known, swp, nd, h]
  · cases h : c (D.pairNode j) <;> simp [known, swp, nd, h]

theorem known_swap_snd (e : Ent t × (Z₀ → Ent t)) (q : Q D) (ι : Z₀) :
    known t q ((swp t c e).2 ι) = if c (nd D q) = some ι then known t q e.1 else known t q (e.2 ι) := by
  rcases q with a | j | j
  · by_cases h : c (D.node a) = some ι <;> simp [known, swp, nd, h]
  · by_cases h : c (D.pairNode j) = some ι <;> simp [known, swp, nd, h]
  · by_cases h : c (D.pairNode j) = some ι <;> simp [known, swp, nd, h]

theorem known_swap_snd_of_some (e : Ent t × (Z₀ → Ent t)) (q : Q D) {ι : Z₀} (h : c (nd D q) = some ι) :
    (fun ι' => known t q ((swp t c e).2 ι')) =
      Function.update (fun ι' => known t q (e.2 ι')) ι (known t q e.1) := by
  funext ι'
  rw [known_swap_snd, h, Function.update_apply]
  simp only [Option.some.injEq, eq_comm]

theorem known_swap_snd_of_none (e : Ent t × (Z₀ → Ent t)) (q : Q D) (h : c (nd D q) = none) :
    (fun ι' => known t q ((swp t c e).2 ι')) = fun ι' => known t q (e.2 ι') := by
  funext ι'
  rw [known_swap_snd, h, ite_eq_right (by simp)]

def hiddenSwapEquiv {G : Type} (c : G → B → Option Z₀) :
    (G × (Z₀ → Ent t)) × Ent t ≃ Ent t × G × (Z₀ → Ent t) where
  toFun h := ((swp t (c h.1.1) (h.2, h.1.2)).1, h.1.1, (swp t (c h.1.1) (h.2, h.1.2)).2)
  invFun h := ((h.2.1, (swp t (c h.2.1) (h.1, h.2.2)).2), (swp t (c h.2.1) (h.1, h.2.2)).1)
  left_inv h := by simp only [Prod.mk.eta, swap_swap₂]
  right_inv h := by simp only [Prod.mk.eta, swap_swap₂]

theorem ind_update_eq (x k : Z₀ → IdleEntryLetters t) (ι : Z₀) (y : IdleEntryLetters t) :
    ind (Function.update x ι y = k) = ind (y = k ι) * ind (∀ ι', ι' ≠ ι → x ι' = k ι') := by
  rw [← ind_and, Function.update_eq_iff]

theorem ind_update_update (x k : Z₀ → IdleEntryLetters t) (ι : Z₀) (y l : IdleEntryLetters t) :
    ind (∀ ι', ι' ≠ ι → Function.update x ι y ι' = Function.update k ι l ι') =
      ind (∀ ι', ι' ≠ ι → x ι' = k ι') :=
  ind_congr (forall₂_congr fun ι' h => by rw [Function.update_of_ne h, Function.update_of_ne h])

theorem ind_update_eq_update (x k : Z₀ → IdleEntryLetters t) (ι : Z₀) (y l : IdleEntryLetters t) :
    ind (Function.update x ι y = Function.update k ι l) = ind (y = l) * ind (∀ ι', ι' ≠ ι → x ι' = k ι') := by
  rw [ind_update_eq, Function.update_self]
  exact congrArg _ (ind_congr (forall₂_congr fun ι' h => by rw [Function.update_of_ne h]))

theorem slots_update (a : Prop) (q : Q D) {ι₀ ι : Z₀} (h : ι₀ ≠ ι) (k x : Z₀ → IdleEntryLetters t) (y l : IdleEntryLetters t) (o : Out t) :
    ind (x ι = k ι) * slots t a q ι₀ (Function.update k ι l) (Function.update x ι y) o =
      slots t a q ι₀ k x o * ind (y = l) := by
  rw [slots, slots, Function.update_of_ne h, Function.update_of_ne h, mul_left_comm, mul_assoc, ← ind_and,
    ← ind_and]
  congr 1
  refine ind_congr ⟨fun ⟨h₁, h₂⟩ => ⟨fun ι' h' => ?_, by simpa using h₂ ι h.symm⟩,
    fun ⟨h₁, h₂⟩ => ⟨h₁ ι h.symm, fun ι' h' => ?_⟩⟩
  · by_cases e : ι' = ι
    · exact e ▸ h₁
    · simpa [e] using h₂ ι' h'
  · by_cases e : ι' = ι
    · simp [e, h₂]
    · simp [e, h₁ ι' h']

end swap

variable (X X₀ Z₀ W₀) in
abbrev Hid : Type := ((∀ v, X v × X₀ v) × (B → Z₀) × (B → W₀)) × (Z₀ → Ent t)

variable (Z₀ W₀) in
abbrev NodeLetters : Type := (Z₀ × W₀) × (Z₀ → IdleEntryLetters t) × Out t

def gen (hz a : Prop) (q : Q D) (ι₀ : Z₀) (w : W₀) (k : Z₀ → IdleEntryLetters t) (x : NodeLetters Z₀ W₀ t) : ℚ :=
  ind (q.isLeft → x.1.2 = w) * ind (hz → x.1.1 = ι₀) * slots t a q ι₀ k x.2.1 x.2.2

def networkLocalFactor (hz a : Q D → Prop) (ι₀ : Q D → (B → Z₀) → Z₀) :
    ∀ p, Hid Z₀ W₀ X X₀ t → legs (fun v => X v × X₀ v) (fun _ : Q D => NodeLetters Z₀ W₀ t) p → ℚ
  | .inl v, h, x => ind (x = h.1.1 v)
  | .inr q, h, x => gen t (hz q) (a q) q (ι₀ q h.1.2.1) (h.1.2.2 (nd D q)) (fun ι => known t q (h.2 ι)) x

variable [Fintype B] [DecidableEq B] [Fintype Z]

def closeBy (T : Fam B Z W V X) (l : B → t.Lb) : (∀ v, X v) → ℚ :=
  T.close (fun b => t.u b (l b)) fun b => t.θ b (l b)

variable (T : Fam B Z W V X) (T₀ : Fam B Z₀ W₀ V X₀)

def wt (s : B → Finset Z₀) (h : Hid Z₀ W₀ X X₀ t) : ℚ :=
  ind (∀ b, h.1.2.1 b ∈ s b) * (T₀ h.1.2.1 h.1.2.2 (fun v => (h.1.1 v).2) *
    closeBy t T (fun b => (h.2 (h.1.2.1 b)).1 b) fun v => (h.1.1 v).1)

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀]
  [Fintype W₀]

def networkTensor (s : B → Finset Z₀) (H : Finset D.C) :
    (∀ p, legs (fun v => X v × X₀ v) (fun _ : Q D => NodeLetters Z₀ W₀ t) p) → ℚ :=
  hs (wt t T T₀ s) (networkLocalFactor t (Holds H) (Acted H) fun q z => z (nd D q))

end AbcFoundations.Tiling.NetworkSteps
