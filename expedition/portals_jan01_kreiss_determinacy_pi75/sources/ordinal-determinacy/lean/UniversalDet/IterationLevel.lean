import UniversalDet.IterationPrefixPerm
import UniversalDet.SeedChoice

/-! Base and successor interfaces for the recursive definition of
the restoration. The predecessor levels control all uses of closure
and of weak homogeneity. The output level is derived from the least
successful ordinal and the exact two-step identity. -/
namespace UniversalDet.Iteration
open ZFSet Forcing Search.Code Limit.Packing
noncomputable section
variable {D G R z : Z} {δ : Ord}

theorem one_homogeneous (base : Base D {z} R) : RelativeHomogeneous D {z} R {z} := by
  have hz : z ∈ ({z} : Z) := mem_singleton.mpr rfl
  have refl := base.reflexive hz
  have perm : Permutes {z} R {z} R := by
    constructor
    · refine ⟨base.order.domain,?_⟩
      intro x hx
      exact ⟨x,base.reflexive hx,fun y h =>
        (mem_singleton.mp (base.right h)).trans (mem_singleton.mp hx).symm⟩
    · exact fun x hx => ⟨x,hx,base.reflexive hx⟩
    · exact fun _ hx _ hy _ _ _ _ => (mem_singleton.mp hx).trans (mem_singleton.mp hy).symm
    · intro x hx y hy a ha b hb _ _
      rw [mem_singleton.mp hx,mem_singleton.mp hy,mem_singleton.mp ha,mem_singleton.mp hb]
    · exact fun x hx => base.reflexive hx
  intro x hx y hy _
  rw [mem_singleton.mp hx,mem_singleton.mp hy]
  exact ⟨R,base.order.order,perm,z,hz,refl,z,hz,refl,refl⟩

theorem one_extension (base : Base D {z} R) (gen : Generic D {z} R G) :
    extension D G = D := by
  obtain ⟨p,hp⟩ := gen.nonempty
  have eq : G = {z} := by
    ext x
    refine ⟨gen.cond x,?_⟩
    intro h
    rw [(mem_singleton.mp h).trans (mem_singleton.mp (gen.cond _ hp)).symm]
    exact hp
  have sub := evaluations_subset (eval_extension D G) base.model (fun _ h => h)
    (show G ∈ D by rw [eq]; exact base.order.conditions)
  exact ZFSet.ext fun _ => ⟨fun h => sub h,fun h => base.ground gen h⟩

theorem one_level (base : Base D {z} R) (gen : Generic D {z} R G) (dc : Forcing.DC D)
    (n : Next D Ordinal.omega0 δ) : Rows.Level (extension D G) δ := by
  rw [one_extension base gen]
  exact Rows.after base.model base.model.omega_mem le_rfl (Limit.Runs.omega_dc base.model dc) n

theorem first_level (d : ModelsZF D) (dc : Forcing.DC D) :
    ∃! δ, Next D Ordinal.omega0 δ ∧ Rows.Level D δ := by
  obtain ⟨δ,n,h⟩ := Rows.base d dc
  exact ⟨δ,⟨n,h⟩,fun _ k => Rows.next_unique k.1 n⟩

namespace Frame
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {E : Z}
    {C : Coding D T} {b κ : Ord} {a : Alphabet C} {worlds : Tower C}
    {t : P} {γ : Ord → Ord}

theorem empty_stage (A : T.Presentation) (a : Alphabet C) (h0 : T.endPt = 0)
    (t : P) : C.poset = {C.code t} := by
  ext x
  constructor
  · intro hx
    obtain ⟨s,rfl⟩ := C.range _ hx
    have eq : T.proj T.endPt s = T.proj T.endPt t := by
      apply A.restrict le_rfl le_rfl
      intro i hi
      rw [h0] at hi
      exact (not_lt_of_ge bot_le hi).elim
    rw [A.last,A.last] at eq
    exact mem_singleton.mpr (congrArg C.code eq)
  · exact fun hx => (mem_singleton.mp hx).symm ▸ a.contains t

theorem homogeneous_at_end (A : T.Presentation) (d : ModelsZF D) (w : Realized E a worlds)
    (tokens : Tokens a worlds) (early : Earlier a worlds γ G)
    (top : ∀ i < T.endPt, T.read t i = ∅)
    (tail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅) :
    RelativeHomogeneous D C.poset a.relation {C.code t} := by
  rcases (show (0 : Ord) ≤ T.endPt from bot_le).eq_or_lt with eq|lt
  · have base : Base D C.poset a.relation := ⟨d,a.groundOrder d⟩
    rw [empty_stage A a eq.symm t] at base ⊢
    exact one_homogeneous base
  · exact weak_homogeneous A d w tokens early.size lt top tail

theorem choose_next (A : T.Presentation) (d : ModelsZF D) (w : Realized E a worlds)
    (tokens : Tokens a worlds) (early : Earlier a worlds γ G)
    (top : ∀ i < T.endPt, T.read t i = ∅)
    (tail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅)
    (supply : Seed.Supply D) (cnt : (D : Set Z).Countable) (gen : GenericOver a D G)
    (level : Rows.Level (extension D G) κ) :
    ∃! B, B ∈ D ∧ Seed.Chosen D C.poset a.relation (C.code t) κ.toZFSet B :=
  Seed.choose supply cnt ⟨d,a.groundOrder d⟩ (groundTop A a top)
    (homogeneous_at_end A d w tokens early top tail) gen (Rows.old_ordinal d level.cardinal.1) level

theorem chosen_at_prefix (A : T.Presentation) (d : ModelsZF D) (w : Realized E a worlds)
    (tokens : Tokens a worlds) (early : Earlier a worlds γ G)
    (top : ∀ i < T.endPt, T.read t i = ∅)
    (tail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅)
    (cnt : (D : Set Z).Countable) (hg : Alphabet.fromWorld (C := C) G ∈ T.worlds)
    (hb : b < T.endPt) (high : δ.toZFSet ∈ D)
    (choice : Seed.Chosen D (a.earlier b) (prefixOrd a b) (C.code t) (γ b).toZFSet δ.toZFSet) :
    γ b < δ ∧ CardinalIn (extension D (G ∩ a.earlier b)) δ ∧
    RegularBound (extension D (G ∩ a.earlier b)) δ ∧
    ∀ U, TwoStep (extension D (G ∩ a.earlier b)) U (γ b) δ → Rows.Level U δ := by
  have step := choice.result cnt (prefixBase d a hb) (prefix_top A a hb top tail)
    (prefix_homogeneous A d w tokens early.size hb top tail) (initial_generic w hb hg)
    (early.inside b hb) (Ordinal.omega0_pos.trans (early.level b hb).infinite) high
  rw [Ordinal.rank_toZFSet] at step
  obtain ⟨_,lt,k,r,next⟩ := step
  refine ⟨lt,k,r,?_⟩
  rintro _ ⟨h,gen,rfl⟩
  exact next h gen

theorem successor_level (A : T.Presentation) (d : ModelsZF D) (w : Realized E a worlds)
    (tokens : Tokens a worlds) (early : Earlier a worlds γ G)
    (top : ∀ i < T.endPt, T.read t i = ∅)
    (tail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅)
    (cnt : (D : Set Z).Countable) (gen : GenericOver a D G)
    (hg : Alphabet.fromWorld (C := C) G ∈ T.worlds) (hk : b+1 = T.endPt)
    (high : δ.toZFSet ∈ D)
    (choice : Seed.Chosen D (a.earlier b) (prefixOrd a b) (C.code t) (γ b).toZFSet δ.toZFSet)
    (rule : T.allowed b (Alphabet.fromWorld (C := C) G) =
      ValuesAt (extension D (G ∩ a.earlier b)) (γ b) δ) :
    γ b < δ ∧ Rows.Level (extension D G) δ := by
  have hb : b < T.endPt := (Order.lt_succ _).trans_eq hk
  have h := chosen_at_prefix A d w tokens early top tail cnt hg hb high choice
  exact ⟨h.1,h.2.2.2 _ (terminal_factor A d w tokens hk gen hg (early.fixed b hb _ hg) high rule)⟩

end Frame
end
end UniversalDet.Iteration
