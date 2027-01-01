import UniversalDet.Search

/-!
# Coverage after small forcing

For every actual generic and every name whose value is the given play, use the
forcing truth witnesses for single decisions. The sequence of conditions meeting
all scheduled tests is constructed here, with no assumptions of club closure or
of correctness for newly countable sets.
-/

namespace UniversalDet.Search

universe u v
variable {X : Type u} {U : Type v}

/-- The preorder and downward closure facts about fixed forcing tables. -/
structure Laws (T : Tables X U) : Prop where
  refl : ∀ r p, T.condition r p → T.below r p p
  trans : ∀ r p q t, T.below r p q → T.below r q t → T.below r p t
  open_set : ∀ r D p q, T.denseOpen r D → T.below r p q → T.hits D q → T.hits D p
  verdict : ∀ r τ p q s, T.below r p q → T.verdict r τ q s → T.verdict r τ p s
  reads : ∀ r τ p q n x, T.below r p q → T.reads r τ q n x → T.reads r τ p n x

/-- Filter on the small ground order meeting all its ground dense open sets. -/
structure Generic (T : Tables X U) (r : U) (g : Set U) : Prop where
  nonempty : g.Nonempty
  cond : ∀ p ∈ g, T.condition r p
  upward : ∀ p ∈ g, ∀ q, T.condition r q → T.below r p q → q ∈ g
  directed : ∀ p ∈ g, ∀ q ∈ g, ∃ t ∈ g, T.below r t p ∧ T.below r t q
  meet : ∀ D, T.denseOpen r D → ∃ p ∈ g, T.hits D p

/-- Finite directedness meets any finite family of open requirements using
only their separate witnesses in the filter. -/
private structure Req (T : Tables X U) (r : U) (g : Set U) (P : U → Prop) : Prop where
  has : ∃ p ∈ g, P p
  mono : ∀ p q, T.below r p q → P q → P p

variable {T : Tables X U} {r : U} {g : Set U}
private theorem Req.and {P Q : U → Prop} (H : Generic T r g) (a : Req T r g P)
    (b : Req T r g Q) : Req T r g (fun p => P p ∧ Q p) := by
  obtain ⟨p,hp,ap⟩ := a.has
  obtain ⟨q,hq,bq⟩ := b.has
  obtain ⟨t,ht,lt,rt⟩ := H.directed p hp q hq
  exact ⟨⟨t,ht,a.mono t p lt ap,b.mono t q rt bq⟩,fun i j h w =>
    ⟨a.mono i j h w.1,b.mono i j h w.2⟩⟩

private theorem Req.mem {A : Type*} (H : Generic T r g) (P : A → U → Prop)
    (l : List A) (a : ∀ i ∈ l, Req T r g (P i)) :
    Req T r g (fun p => ∀ i ∈ l, P i p) := by
  induction l with
  | nil =>
    obtain ⟨p,hp⟩ := H.nonempty
    exact ⟨⟨p,hp,by simp⟩,by simp⟩
  | cons i l ih =>
    simp only [List.forall_mem_cons] at a ⊢
    exact Req.and H a.1 (ih a.2)

private theorem Req.bound (H : Generic T r g) (P : ℕ → U → Prop)
    (n : ℕ) (a : ∀ i ≤ n, Req T r g (P i)) :
    Req T r g (fun p => ∀ i ≤ n, P i p) := by
  have b := Req.mem H P (List.range (n+1))
  simpa only [List.mem_range,Nat.lt_succ_iff] using
    b (fun i hi => a i (Nat.lt_succ_iff.mp (List.mem_range.mp hi)))

/-- Extend a finite stem with conditions in the generic, retaining all the
pairwise comparisons in the test. -/
private theorem select_step (L : Laws T) (H : Generic T r g) (e : Stage X U → ℕ → U)
    (τ : U) (s : Bool) (t : Stage X U) (y : X)
    (hv : T.valid r τ)
    (ht : ∀ b ∈ t, r = b.2.1 ∧ τ = b.2.2.1 ∧ b.2.2.2 ∈ g)
    (hs : ∃ p ∈ g, T.verdict r τ p s)
    (hy : ∃ p ∈ g, T.reads r τ p t.length y) :
    ∃ p ∈ g, Check T e s t (y,r,τ,p) := by
  have fol : Req T r g (fun p => ∀ b ∈ t, r = b.2.1 ∧ τ = b.2.2.1 ∧
      T.below r p b.2.2.2) := by
    apply Req.mem H (fun b p => r = b.2.1 ∧ τ = b.2.2.1 ∧ T.below r p b.2.2.2) t
    intro b hb
    obtain ⟨hr,hτ,hg⟩ := ht b hb
    exact ⟨⟨_,hg,hr,hτ,L.refl _ _ (H.cond _ hg)⟩,fun p q h w =>
      ⟨hr,hτ,L.trans _ _ _ _ h w.2.2⟩⟩
  have op (D : U) : Req T r g (fun p => T.denseOpen r D → T.hits D p) := by
    refine ⟨?_,fun p q h w hd => L.open_set _ _ _ _ hd h (w hd)⟩
    by_cases hd : T.denseOpen r D
    · obtain ⟨p,hp,hD⟩ := H.meet D hd
      exact ⟨p,hp,fun _ => hD⟩
    · obtain ⟨p,hp⟩ := H.nonempty
      exact ⟨p,hp,fun h => (hd h).elim⟩
  have allD := Req.bound H
    (fun i p => ∀ k ≤ t.length, T.denseOpen r (e (t.take i) k) → T.hits (e (t.take i) k) p)
    t.length (fun i _ => Req.bound H
      (fun k p => T.denseOpen r (e (t.take i) k) → T.hits (e (t.take i) k) p)
      t.length (fun k _ => op _))
  have v : Req T r g (fun p => T.verdict r τ p s) :=
    ⟨hs,fun p q h => L.verdict _ _ _ _ _ h⟩
  have c : Req T r g (fun p => T.reads r τ p t.length y) :=
    ⟨hy,fun p q h => L.reads _ _ _ _ _ _ h⟩
  obtain ⟨p,hp,ff,mm,vv,cc⟩ := (Req.and H fol (Req.and H allD (Req.and H v c))).has
  exact ⟨p,hp,hv,H.cond p hp,ff,mm,vv,cc⟩

private theorem serial {A : Type*} (P : List A → Prop) (Q : List A → A → Prop)
    (base : P []) (step : ∀ t, P t → ∃ a, Q t a ∧ P (t ++ [a])) :
    ∃ f : Play A, ∀ n, Q (prefixAt f n) (f n) := by
  let next (t : Subtype P) := (step _ t.property).choose
  let go (t : Subtype P) : Subtype P :=
    ⟨t.val ++ [next t],(step _ t.property).choose_spec.2⟩
  let seq (n : ℕ) : Subtype P := Nat.rec ⟨[],base⟩ (fun _ t => go t) n
  let f (n : ℕ) := next (seq n)
  have length (n) : prefixAt f n = (seq n).val := by
    induction n with
    | zero => simp [prefixAt,seq]
    | succ n ih => rw [prefix_succ,ih]
  refine ⟨f, fun n => ?_⟩
  rw [length]
  exact (step _ (seq n).property).choose_spec.1

/-- Given the ordinary truth witnesses for a name, there is a branch even in
a universe with new countable sequences. No club predicate occurs in this statement. -/
theorem branch_of_generic (L : Laws T) (H : Generic T r g)
    (e : Stage X U → ℕ → U) (τ : U) (s : Bool) (x : Play X)
    (hv : T.valid r τ) (hs : ∃ p ∈ g, T.verdict r τ p s)
    (hx : ∀ n, ∃ p ∈ g, T.reads r τ p n (x n)) :
    ∃ w, Branch (searchTree T e s) x w := by
  let P := fun t : List (Letter U) => ∀ b ∈ t, r = b.1 ∧ τ = b.2.1 ∧ b.2.2 ∈ g
  let pack (t : List (Letter U)) := (prefixAt x t.length).zip t
  have len (t) : (pack t).length = t.length := by
    simp [pack,prefix_length]
  let Q := fun (t : List (Letter U)) (a : Letter U) =>
    Check T e s (pack t) (x t.length,a)
  have step (t) (ht : P t) : ∃ a, Q t a ∧ P (t ++ [a]) := by
    have hh : ∀ b ∈ pack t, r = b.2.1 ∧ τ = b.2.2.1 ∧ b.2.2.2 ∈ g :=
      fun _ hb => ht _ (List.of_mem_zip hb).2
    have hy : ∃ p ∈ g, T.reads r τ p (pack t).length (x t.length) := by
      rw [len]
      exact hx _
    obtain ⟨p,hp,h⟩ := select_step L H e τ s (pack t) _ hv hh hs hy
    refine ⟨(r,τ,p), h, ?_⟩
    intro b hb
    rcases List.mem_append.mp hb with h1|h2
    · exact ht b h1
    · obtain rfl := List.mem_singleton.mp h2
      exact ⟨rfl,rfl,hp⟩
  obtain ⟨w,hw⟩ := serial P Q (by simp [P]) step
  refine ⟨w,(branch_iff T e s x w).mpr (fun n => ?_)⟩
  have h := hw n
  unfold Q pack at h
  rw [prefix_length] at h
  have zp : (prefixAt x n).zip (prefixAt w n) = prefixAt (fun i => (x i,w i)) n := by
    apply List.ext_getElem
    · simp [prefix_length]
    · intro i h₁ h₂
      simp [List.getElem_zip,prefixAt]
  rw [zp] at h
  exact h


/-- The use of forcing truth for an individual input. No branch or simultaneous
choice of witnessing conditions is part of these data. -/
structure Named (T : Tables X U) (x : Play X) where
  order : U
  name : U
  filter : Set U
  sign : Bool
  valid : T.valid order name
  generic : Generic T order filter
  sign_truth : ∃ p ∈ filter, T.verdict order name p sign
  nth_truth : ∀ n, ∃ p ∈ filter, T.reads order name p n (x n)

/-- Joint coverage on arbitrary inputs with small names, using the original
enumeration throughout. -/
theorem cover (L : Laws T) (e : Stage X U → ℕ → U) {x : Play X} (N : Named T x) :
    ∃ s w, Branch (searchTree T e s) x w :=
  ⟨N.sign,branch_of_generic L N.generic e N.name N.sign x N.valid N.sign_truth N.nth_truth⟩

/-- On ground plays one may take check names in the trivial forcing. -/
theorem ground_projection (L : Laws T) {C : Club U} (e : Schedule T C)
    {A : Set (Play X)} (hc : ∀ Z ∈ C.carrier, Correct T A Z)
    {x : Play X} (N : Named T x) (s : Bool) :
    (∃ w, Branch (searchTree T e.list s) x w) ↔ (x ∈ A ↔ s = true) := by
  constructor
  · rintro ⟨w,hb⟩
    exact e.sound hc hb
  · intro h
    obtain ⟨t,w,hb⟩ := cover L e.list N
    have eq := (e.sound hc hb).symm.trans h
    have te : t = s := by cases t <;> cases s <;> simp_all
    exact te ▸ (show ∃ v, Branch (searchTree T e.list t) x v from ⟨w,hb⟩)

end UniversalDet.Search
