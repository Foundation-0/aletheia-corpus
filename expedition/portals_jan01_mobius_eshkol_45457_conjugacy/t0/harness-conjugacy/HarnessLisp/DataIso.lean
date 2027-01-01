import HarnessLisp.DataWrap

/-! Effective conjugacy of the entire stateful evaluation relation.
    A single permutation is used for programs, inputs and outputs.
    Translating just the program index would not suffice. -/
namespace HarnessLisp.DataIso
open DataFlow DataRoute DataWrap RichTree RichTree.X

structure Match (R S : Run) where
  code : X → X
  undo : X → X
  encode : Total code
  decode : Total undo
  left : ∀ x, undo (code x) = x
  right : ∀ y, code (undo y) = y
  calls : ∀ s p x y t, R s p x y t ↔ S s (code p) (code x) (code y) t

variable {R S : Run}

theorem direct {A B : Field} (er : Effective R) (es : Effective S)
    (a : Hosts R A) (b : Hosts S B) :
    ∃ d, ∀ s p x y t, R s p x y t ↔
      S s (go A B d p) (go A B d x) (go A B d y) t := by
  -- Both headers are generated with a variable for their description.
  obtain ⟨k,hk⟩ := header a es (uniform_go A B) (uniform_back A B)
  obtain ⟨m,hm⟩ := header b er (uniform_back A B) (uniform_go A B)
  -- Only now do we supply their joint description, as ordinary data.
  let d := cell k m
  refine ⟨d,?_⟩
  intro s p x y t
  rcases edge A B d p with forward|reverse
  · rw [forward]
    change R s p x y t ↔ S s (push B m d p) _ _ t
    rw [hm,DataRoute.left]
    constructor
    · exact fun h => ⟨y,h,rfl⟩
    · rintro ⟨z,h,e⟩
      have q := congrArg (back A B d) e
      rw [DataRoute.left,DataRoute.left] at q
      exact q ▸ h
  · have eq : R s p x y t ↔
        ∃ z, S s (go A B d p) (go A B d x) z t ∧ back A B d z = y := by
      exact (congrArg (fun q => R s q x y t) reverse).to_iff.trans
        (hk d (go A B d p) s x y t)
    rw [eq]
    constructor
    · rintro ⟨z,h,rfl⟩
      rwa [DataRoute.right]
    · exact fun h => ⟨_,h,DataRoute.left ..⟩

theorem fixed {f} (h : Uniform f) (d : X) : Total (f d) := by
  have k := (Total.pair (.lit d) .copy).comp h
  exact k

/-- Any two complete serialized dynamics are conjugate by a pair
    of mutually inverse total data transformations. -/
theorem unique (u : Complete R) (v : Complete S) : Nonempty (Match R S) := by
  obtain ⟨er,A,a⟩ := u
  obtain ⟨es,B,b⟩ := v
  obtain ⟨d,h⟩ := direct (A := A) (B := B) er es a b
  exact ⟨⟨go A B d,back A B d,fixed (uniform_go A B) d,fixed (uniform_back A B) d,
    DataRoute.left A B d,DataRoute.right A B d,h⟩⟩

end HarnessLisp.DataIso
