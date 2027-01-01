import UniversalDet.SearchCommon

/-!
# The two fixed image parameters and the payoff formula

The table of images on the canonical alphabet is formed by Replacement
and Separation using the ordinary set-forcing definition of an image.
The payoff is defined by a formula with an independent canonical parameter.
-/
namespace UniversalDet.Search.Code
noncomputable section

variable {M X : Z} {c : Parameters} {ι : Type*}


/-- Renaming free variables is capture-free under the fresh-variable convention. -/
def rename {α β : Type} (f : α → β) : Form α → Form β
  | .eq x y => .eq (f x) (f y)
  | .mem x y => .mem (f x) (f y)
  | .pred x => .pred (f x)
  | .neg p => .neg (rename f p)
  | .conj p q => .conj (rename f p) (rename f q)
  | .ex p => .ex (rename (Option.map f) p)

theorem sat_rename {α β : Type} (f : α → β) (p : Form α) (U : Z) (S : Z → Prop) (v : β → Z) :
    (rename f p).sat U S v ↔ p.sat U S (v ∘ f) := by
  induction p generalizing β with
  | eq => rfl
  | mem => rfl
  | pred => rfl
  | neg p ih => exact not_congr (ih f v)
  | conj p q ih ik => exact and_congr (ih f v) (ik f v)
  | ex p ih =>
    rw [rename,Form.sat,Form.sat]
    apply exists_congr
    intro z
    apply and_congr Iff.rfl
    rw [ih]
    have e : bindVar z v ∘ Option.map f = bindVar z (v ∘ f) := by
      funext i
      cases i <;> rfl
    rw [e]

/-- Schematic forcing formula for the top condition forcing a particular
ordinal-set image. The family of tower generics must capture every decision. -/
structure ImageFormula (M X : Z) (images : ι → Image M) where
  n : ℕ
  env : Fin n → Z
  inside : InModel M env
  form : Form (Option (Option (Fin n)))
  exactImage : ∀ x ∈ X, ∀ y ∈ M, Holds M form (bindVar y (bindVar x env)) ↔
    ∀ k, (images k).map x = y

/-- Generic independence of the image on each individual member of the alphabet. -/
def FixedOn (M X : Z) (images : ι → Image M) :=
  ∀ x ∈ X, ∃ y ∈ M, ∀ k, (images k).map x = y

/-- A fixed pointwise function on the whole alphabet, coded in the ground. -/
structure LetterImages (M X : Z) (images : ι → Image M) where
  map : Z → Z
  graph : graphOn X map ∈ M
  common : ∀ k, ∀ x ∈ X, (images k).map x = map x

theorem form_table (m : ModelsZF M) (hx : X ∈ M) {images : ι → Image M}
    (k₀ : ι) (F : ImageFormula M X images) (fix : FixedOn M X images) :
    Nonempty (LetterImages M X images) := by
  let b := (images k₀).map
  have same (k) (x) (h : x ∈ X) : (images k).map x = b x := by
    obtain ⟨y,_,hy⟩ := fix x h
    exact (hy k).trans (hy k₀).symm
  have old (x) (h : x ∈ X) : b x ∈ M := by
    obtain ⟨y,hy,he⟩ := fix x h
    exact (show (images k₀).map x ∈ M from (he k₀).symm ▸ hy)
  have defn (x) (h : x ∈ X) (y) (hy : y ∈ M) :
      Holds M F.form (bindVar y (bindVar x F.env)) ↔ y = b x := by
    rw [F.exactImage x h y hy]
    exact ⟨fun h' => (h' k₀).symm,fun e k => (same k x h).trans e.symm⟩
  have total : ∀ x ∈ X, ∃! y, y ∈ M ∧ Holds M F.form (bindVar y (bindVar x F.env)) := by
    intro x h
    exact ⟨b x,⟨old x h,(defn x h _ (old x h)).mpr rfl⟩,
      fun y hy => (defn x h y hy.1).mp hy.2⟩
  obtain ⟨Y,hY,range⟩ := m.repl _ F.form F.env F.inside X hx total
  have into (x) (h : x ∈ X) : b x ∈ Y :=
    (range _).mpr ⟨old x h,x,h,(defn _ h _ (old x h)).mpr rfl⟩
  refine ⟨b,?_,same⟩
  have eq : graphOn X b = filterPairs (ZFSet.prod X Y) (fun x y => y = b x ∧ x ∈ X) := by
    ext q
    constructor
    · intro hq
      obtain ⟨x,h,rfl⟩ := mem_graphOn.mp hq
      exact pair_filterPairs.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨h,into x h⟩,rfl,h⟩
    · intro hq
      obtain ⟨_,x,y,rfl,e,h⟩ := ZFSet.mem_sep.mp hq
      exact pair_graphOn.mpr ⟨h,e⟩
  rw [eq]
  let env : Fin (F.n+1) → Z := Fin.cases X F.env
  have hv : InModel M env := Fin.cases hx F.inside
  let ren : Option (Option (Fin F.n)) → Option (Option (Option (Fin (F.n+1)))) :=
    Option.map (Option.map (fun i => some i.succ))
  let p := Form.conj (rename ren F.form) (.mem (some none) (some (some (some 0))))
  apply m.filter (m.product hx hY) _ env hv p
  intro x _ y hy q _
  let v := bindVar y (bindVar x (bindVar q env))
  have he : v ∘ ren = bindVar y (bindVar x F.env) := by
    funext i
    rcases i with _|(_|i)
    · rfl
    · rfl
    · simp [ren,v,bindVar,env]
  change ((rename ren F.form).sat M (fun _ => False) v ∧ x ∈ X) ↔ _
  rw [sat_rename,he]
  exact and_congr_left (fun h => defn x h y hy)


def twoVars (a b : Z) : Fin 2 → Z := ![a,b]

/-- Parameters are an input z and a canonical set S. The payoff B is not a
parameter of the formula defining its membership. -/
def Defined (N : Expanded) (B S : Z) (ψ : Form (Fin 2)) :=
  B ∈ N.carrier ∧ S ∈ N.carrier ∧
    ∀ z ∈ N.carrier, z ∈ B ↔ ψ.sat N.carrier N.predicate (twoVars z S)

def TestIn (N : Expanded) (S z : Z) (ψ : Form (Fin 2)) :=
  z ∈ N.carrier ∧ ψ.sat N.carrier N.predicate (twoVars z S)

/-- Elementarity of the stationary-tower map restricted to the two expanded
canonical structures, as in the proof of Berkeley 2.3(3). -/
def ExpandedMap (N P : Expanded) (j : Z → Z) :=
  (∀ x ∈ N.carrier, j x ∈ P.carrier) ∧
  ∀ (n : ℕ) (f : Form (Fin n)) (v : Fin n → Z), InModel N.carrier v →
    (f.sat N.carrier N.predicate v ↔ f.sat P.carrier P.predicate (j ∘ v))

private def state (ψ : Form (Fin 2)) : Form (Fin 2) :=
  let f : Fin 2 → Option (Fin 2) := ![none,some 1]
  let lhs := Form.mem none (some 0)
  let rhs := rename f ψ
  .all (.conj (lhs.imp rhs) (rhs.imp lhs))

private theorem state_sat (N : Expanded) (B S : Z) (ψ : Form (Fin 2)) :
    (state ψ).sat N.carrier N.predicate (twoVars B S) ↔
    ∀ z ∈ N.carrier, z ∈ B ↔ ψ.sat N.carrier N.predicate (twoVars z S) := by
  unfold state
  rw [Form.sat_all]
  apply forall_congr'
  intro z
  apply forall_congr'
  intro _
  let v := bindVar z (twoVars B S)
  have e : v ∘ (![none,some 1] : Fin 2 → Option (Fin 2)) = twoVars z S := by
    funext k
    fin_cases k <;> rfl
  rw [Form.sat,Form.sat_imp,Form.sat_imp,sat_rename,e]
  exact iff_iff_implies_and_implies.symm

theorem Defined.move {N P : Expanded} {B S : Z} {ψ : Form (Fin 2)} {j : Z → Z}
    (d : Defined N B S ψ) (e : ExpandedMap N P j) :
    Defined P (j B) (j S) ψ := by
  have hv : InModel N.carrier (twoVars B S) := by
    intro k
    fin_cases k
    · exact d.1
    · exact d.2.1
  have q := (e.2 2 (state ψ) _ hv).mp ((state_sat N B S ψ).mpr d.2.2)
  have e' : j ∘ twoVars B S = twoVars (j B) (j S) := by
    funext k
    fin_cases k <;> rfl
  rw [e'] at q
  exact ⟨e.1 B d.1,e.1 S d.2.1,(state_sat P _ _ _).mp q⟩

theorem Defined.test {N : Expanded} {B S : Z} {ψ : Form (Fin 2)}
    (d : Defined N B S ψ) (trans : N.carrier.IsTransitive) (z : Z) :
    TestIn N S z ψ ↔ z ∈ B :=
  ⟨fun h => (d.2.2 z h.1).mpr h.2,fun h =>
    ⟨trans _ d.1 h,(d.2.2 z (trans _ d.1 h)).mp h⟩⟩

end
end UniversalDet.Search.Code
