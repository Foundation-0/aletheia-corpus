import UniversalDet.LimitInaccessible

/-!
# Directness and elementary cuts at earlier stages

Choose the critical point after specifying the current stage, any
additional function bounds and an extra predicate. The ordinal controls
for reflection come from the witness bounds of LimitBound. No stage
past the current one is needed.
-/
namespace UniversalDet.Limit
noncomputable section
open ZFSet Cardinal Comparison.Hull
open scoped Cardinal
variable {Ω : Cardinal.{0}} {κ a : Ord} {D : Ord → Z} {P : Z → Prop} {M : Z}

theorem Supply.direct (s : Supply Ω D P κ) (m : ModelsZF M) (hk : κ.toZFSet ∈ M) :
    Iteration.Direct M κ := by
  refine ⟨s.2.1,hk,?_,?_⟩
  · intro β hβ
    rw [Iteration.cut_eq_rankIn]
    exact m.rank_mem (m.trans _ hk (Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ))
  intro β hβ f _ hf
  rw [Iteration.cut_eq_rankIn] at hf ⊢
  let A := rankIn M β
  have small : #A < Cardinal.lift.{1} κ.cof := by
    rw [cardinalMk_coe_sort,lift_lt]
    exact s.card_lt ((rankIn_le _ _).trans_lt hβ)
  have h (x : A) : ∃ i < κ, pair x.val i.toZFSet ∈ f := by
    obtain ⟨u,hu,_⟩ := hf.2 x.val x.property
    obtain ⟨i,hi,rfl⟩ := Ordinal.mem_toZFSet_iff.mp (pair_mem_prod.mp (hf.1 hu)).2
    exact ⟨i,hi,hu⟩
  let g (x : A) := (h x).choose
  have lt : (⨆ x, g x + 1) < κ := by
    apply Ordinal.lift_iSup_add_one_lt_of_lt_cof _ (fun x => (h x).choose_spec.1)
    rwa [lift_uzero, ← Ordinal.lift_cof]
  refine ⟨_,lt,?_⟩
  intro x hx b hb
  have eq : b = g ⟨x,hx⟩ :=
    Ordinal.toZFSet_injective ((hf.2 x hx).unique hb (h ⟨x,hx⟩).choose_spec.2)
  exact eq.trans_le (Ordinal.lt_iSup_add_one g _).le

def Bounds (Ω : Cardinal.{0}) (D : Ord → Z) (a : Ord) (R : Ord → Ord) : Prop :=
  ∀ β < Ω.ord, R β < Ω.ord ∧ ∀ t ≤ a, ∀ (n : ℕ) (p : Form (Option (Fin n))) (v : Fin n → Z),
    InModel (vonNeumann β) v → (pick (D t) (fun _ => False) p v).rank < R β

theorem bounds (hΩ : Ω.IsInaccessible) (ha : a < Ω.ord)
    (small : ∀ t ≤ a, D t ⊆ vonNeumann Ω.ord) : ∃ R, Bounds Ω D a R := by
  have h (β : Ord) (hβ : β < Ω.ord) :=
    simultaneous_bound hΩ ha small (fun _ _ => False) hβ
  classical
  let R (β : Ord) := if hβ : β < Ω.ord then (h β hβ).choose else 0
  refine ⟨R,?_⟩
  intro β hβ
  unfold R
  rw [dite_eq_left hβ]
  exact (h β hβ).choose_spec

theorem Bounds.reflect {R : Ord → Ord} (h : Bounds Ω D a R)
    (s : Supply Ω D P κ) (closed : ∀ β < κ, R β < κ) :
    ∀ t ≤ a, Elementary (fun _ => False) (rankIn (D t) κ) (D t) id := by
  intro t ht
  apply tv_elementary (fun _ hx => (rankIn_iff.mp hx).1)
  intro n p v hv he
  let f (i : Fin n) := (v i).rank
  have hi : (⨆ i, f i + 1) < κ :=
    Ordinal.iSup_add_one_lt_of_lt_cof (mk_le_aleph0.trans_lt s.inaccessible.aleph0_lt)
      (fun i => (rankIn_iff.mp (hv i)).2)
  have hk := (h _ (hi.trans s.1)).2 t ht n p v
    (fun i => mem_vonNeumann.mpr (Ordinal.lt_iSup_add_one f i))
  have hw := pick_spec he
  exact ⟨_,rankIn_iff.mpr ⟨hw.1,hk.trans (closed _ hi)⟩,hw.2⟩

structure Point (Ω : Cardinal.{0}) (D : Ord → Z) (a : Ord) (P : Z → Prop)
    (F : Ord → Ord) (κ : Ord) : Prop where
  above : a < κ
  closed : ∀ i < κ, F i < κ
  prior : ∀ i < a, bound Ω D i < κ
  reflect : ∀ t ≤ a, Elementary (fun _ => False) (rankIn (D t) κ) (D t) id
  direct : ∀ t ≤ a, Iteration.Direct (D t) κ
  witnesses : ∃ R, Supply Ω D (control R P) κ

theorem Ready.points (v : Vopenka Ω) (ready : Ready Ω D a) (ha : a < Ω.ord)
    (P : Z → Prop) (F : Ord → Ord) (small : ∀ i < Ω.ord, F i < Ω.ord)
    {b : Ord} (hb : b < Ω.ord) :
    ∃ κ > b, Point Ω D a P F κ := by
  obtain ⟨R,hr⟩ := bounds v.1 ha (fun i hi => (ready.stage i hi).small)
  classical
  let L (i : Ord) := if i < a then bound Ω D i else 0
  have ll (i : Ord) : L i < Ω.ord := by
    unfold L
    split
    · exact (bound_spec (ready.earlier _ ‹i < a›)).1
    · exact Cardinal.ord_pos.mpr v.1.pos
  let G (i : Ord) := max (F i) (max (L i) (R i))
  have hg (i : Ord) (hi : i < Ω.ord) : G i < Ω.ord :=
    max_lt (small i hi) (max_lt (ll i) (hr i hi).1)
  obtain ⟨κ,lt,s,cl⟩ := controlled_above v D P G hg (max_lt ha hb)
  obtain ⟨ak,bk⟩ := max_lt_iff.mp lt
  refine ⟨κ,bk,ak,fun i hi => (max_lt_iff.mp (cl i hi)).1,?_,hr.reflect s ?_,?_,⟨_,s⟩⟩
  · intro i hi
    have l := (max_lt_iff.mp (max_lt_iff.mp (cl i (hi.trans ak))).2).1
    rwa [show L i = bound Ω D i from ite_eq_left hi] at l
  · intro i hi
    exact (max_lt_iff.mp (max_lt_iff.mp (cl i hi)).2).2
  · intro t ht
    exact s.direct (ready.stage t ht).model ((ready.stage t ht).ords _ s.1)

end
end UniversalDet.Limit
