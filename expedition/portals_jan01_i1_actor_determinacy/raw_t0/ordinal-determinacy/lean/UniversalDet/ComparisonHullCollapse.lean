import UniversalDet.ComparisonHull

/-!
# Mostowski collapse of the elementary hull

The recursion is on actual set membership, restricted at each step to
predecessors lying in H. The collapsed set and the inverse map are
constructed in the ambient universe. The predicate on the collapsed set
is pulled back along the inverse map.
-/

namespace UniversalDet.Comparison.Hull
noncomputable section
open ZFSet

variable {H W : Z} {S : Z → Prop}

def TraceExtensional (H : Z) : Prop :=
  ∀ x ∈ H, ∀ y ∈ H, (∀ z ∈ H, z ∈ x ↔ z ∈ y) → x = y

theorem subset_of_trace (hW : W.IsTransitive) (sub : H ⊆ W)
    (he : Witnesses H W S) {x y : Z} (hx : x ∈ H) (hy : y ∈ H)
    (h : ∀ z ∈ H, z ∈ x → z ∈ y) : x ⊆ y := by
  intro z hz
  by_contra hzy
  let p : Form (Option (Fin 2)) :=
    .conj (.mem none (some 0)) (.neg (.mem none (some 1)))
  let v : Fin 2 → Z := fun i => if i.val = 0 then x else y
  have hv : InModel H v := by
    intro i
    unfold v
    split <;> assumption
  have hp : p.sat W S (bindVar z v) := ⟨hz, hzy⟩
  obtain ⟨z', hz', hp'⟩ := he 2 p v hv ⟨z, hW _ (sub hx) hz, hp⟩
  have : z' ∈ x ∧ z' ∉ y := hp'
  exact this.2 (h _ hz' this.1)

theorem trace_extensional (hW : W.IsTransitive) (sub : H ⊆ W)
    (he : Witnesses H W S) : TraceExtensional H := by
  intro x hx y hy h
  exact ZFSet.ext fun z => ⟨fun hz => subset_of_trace hW sub he hx hy
    (fun a ha => (h a ha).mp) hz, fun hz => subset_of_trace hW sub he hy hx
    (fun a ha => (h a ha).mpr) hz⟩

/-- Collapse of x relative to the membership trace on H. -/
def collapse (H : Z) : Z → Z :=
  ZFSet.mem_wf.fix fun x rec => ZFSet.range fun y : (x ∩ H : Z) =>
    rec y.val (ZFSet.mem_inter.mp y.property).1

theorem mem_collapse {x y : Z} :
    y ∈ collapse H x ↔ ∃ z ∈ x, z ∈ H ∧ collapse H z = y := by
  unfold collapse
  rw [WellFounded.fix_eq, ZFSet.mem_range]
  constructor
  · rintro ⟨z, hz⟩
    have ht := ZFSet.mem_inter.mp z.property
    exact ⟨z.val, ht.1, ht.2, hz⟩
  · rintro ⟨z, hz, hz', h⟩
    exact ⟨⟨z, ZFSet.mem_inter.mpr ⟨hz, hz'⟩⟩, h⟩

/-- The underlying transitive set. -/
def model (H : Z) := collapse H H

theorem mem_model {y : Z} :
    y ∈ model H ↔ ∃ z ∈ H, collapse H z = y := by
  rw [model, mem_collapse]
  exact ⟨fun ⟨z, hz, _, e⟩ => ⟨z, hz, e⟩, fun ⟨z, hz, e⟩ => ⟨z, hz, hz, e⟩⟩

theorem transitive (H : Z) : (model H).IsTransitive := by
  intro x hx y hy
  obtain ⟨_, _, rfl⟩ := mem_model.mp hx
  obtain ⟨z, _, hz, e⟩ := mem_collapse.mp hy
  exact mem_model.mpr ⟨z, hz, e⟩

theorem model_countable (h : (H : Set Z).Countable) : (model H : Set Z).Countable :=
  (h.image (collapse H)).mono fun _ hx => mem_model.mp hx

theorem injective_on (h : TraceExtensional H) (x : Z) :
    x ∈ H → ∀ y ∈ H, collapse H x = collapse H y → x = y := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    intro hx y hy e
    apply h x hx y hy
    intro z hz
    constructor
    · intro hzx
      have hm : collapse H z ∈ collapse H y := e ▸ mem_collapse.mpr ⟨z, hzx, hz, rfl⟩
      obtain ⟨u, hu, hu', eu⟩ := mem_collapse.mp hm
      exact (ih z hzx hz u hu' eu.symm).symm ▸ hu
    · intro hzy
      have hm : collapse H z ∈ collapse H x := e.symm ▸ mem_collapse.mpr ⟨z, hzy, hz, rfl⟩
      obtain ⟨u, hu, hu', eu⟩ := mem_collapse.mp hm
      exact ih u hu hu' z hz eu ▸ hu

theorem collapse_mem_iff (h : TraceExtensional H) {x y : Z} (hx : x ∈ H) :
    collapse H x ∈ collapse H y ↔ x ∈ y := by
  constructor
  · intro hm
    obtain ⟨u, hu, hu', eu⟩ := mem_collapse.mp hm
    exact injective_on h u hu' x hx eu ▸ hu
  · exact fun hxy => mem_collapse.mpr ⟨x, hxy, hx, rfl⟩

/-- Uncollapse is only used on the collapsed set. -/
def uncollapse (H y : Z) : Z := by
  classical
  exact if h : y ∈ model H then (mem_model.mp h).choose else ∅

theorem uncollapse_spec {y : Z} (hy : y ∈ model H) :
    uncollapse H y ∈ H ∧ collapse H (uncollapse H y) = y := by
  unfold uncollapse
  rw [dite_eq_left hy]
  exact (mem_model.mp hy).choose_spec

theorem uncollapse_collapse (h : TraceExtensional H) {x : Z} (hx : x ∈ H) :
    uncollapse H (collapse H x) = x := by
  have e := uncollapse_spec (mem_model.mpr ⟨x, hx, rfl⟩)
  exact injective_on h _ e.1 _ hx e.2

theorem fixed (H : Z) {a : Z} (ha : a.IsTransitive) (hs : a ⊆ H) (x : Z) :
    x ∈ a → collapse H x = x := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    intro hx
    ext y
    rw [mem_collapse]
    constructor
    · rintro ⟨z, hz, _, rfl⟩
      rwa [ih z hz (ha x hx hz)]
    · exact fun hy => ⟨y, hy, hs (ha x hx hy), ih y hy (ha x hx hy)⟩

theorem uncollapse_mem (h : TraceExtensional H) {x y : Z}
    (hx : x ∈ model H) (hy : y ∈ model H) :
    x ∈ y ↔ uncollapse H x ∈ uncollapse H y := by
  have ep := collapse_mem_iff (y := uncollapse H y) h (uncollapse_spec hx).1
  rw [(uncollapse_spec hx).2, (uncollapse_spec hy).2] at ep
  exact ep

theorem uncollapse_eq {x y : Z} (hx : x ∈ model H) (hy : y ∈ model H) :
    x = y ↔ uncollapse H x = uncollapse H y :=
  ⟨congrArg _, fun e => (uncollapse_spec hx).2.symm.trans
    ((congrArg _ e).trans (uncollapse_spec hy).2)⟩

theorem uncollapse_sat (he : TraceExtensional H)
    {α : Type} (p : Form α) (v : α → Z) (hv : InModel (model H) v) :
    p.sat (model H) (S ∘ uncollapse H) v ↔ p.sat H S (uncollapse H ∘ v) := by
  induction p with
  | eq i j => exact uncollapse_eq (hv i) (hv j)
  | mem i j => exact uncollapse_mem he (hv i) (hv j)
  | pred => rfl
  | neg p ih => exact not_congr (ih v hv)
  | conj p q ih ih' => exact and_congr (ih v hv) (ih' v hv)
  | ex p ih =>
    have hb (x : Z) (hx : x ∈ model H) : InModel (model H) (bindVar x v) := by
      intro i
      cases i with
      | none => exact hx
      | some j => exact hv j
    have eq (x : Z) : uncollapse H ∘ bindVar x v =
        bindVar (uncollapse H x) (uncollapse H ∘ v) := by
      funext i
      cases i <;> rfl
    constructor
    · rintro ⟨x, hx, hp⟩
      have h := (ih _ (hb x hx)).mp hp
      rw [eq] at h
      exact ⟨_, (uncollapse_spec hx).1, h⟩
    · rintro ⟨x, hx, hp⟩
      have hx' := mem_model.mpr ⟨x, hx, rfl⟩
      refine ⟨_, hx', (ih _ (hb _ hx')).mpr ?_⟩
      rwa [eq, uncollapse_collapse he hx]

/-- A countable transitive source and an elementary map into W carrying
all prescribed parameters in its range, with the predicate pulled back. -/
theorem countable_transitive_expanded (W : Z) (hW : W.IsTransitive)
    (S : Z → Prop) {a : Set Z} (ha : a ⊆ (W : Set Z)) (hc : a.Countable) :
    ∃ M : Z, ∃ π : Z → Z, M.IsTransitive ∧ (M : Set Z).Countable ∧
      (∀ x ∈ M, π x ∈ W) ∧ (∀ x ∈ a, ∃ y ∈ M, π y = x) ∧
      ∀ (n : ℕ) (p : Form (Fin n)) (v : Fin n → Z), InModel M v →
        (p.sat M (S ∘ π) v ↔ p.sat W S (π ∘ v)) := by
  obtain ⟨H, sub, hin, hc', hall⟩ := countable_many W (fun _ => S) ha hc
  have ht := (hall 0).1
  have he := trace_extensional hW sub ht
  refine ⟨model H, uncollapse H, transitive H, model_countable hc',
    fun _ hx => sub (uncollapse_spec hx).1, ?_, ?_⟩
  · intro x hx
    exact ⟨_, mem_model.mpr ⟨x, hin hx, rfl⟩, uncollapse_collapse he (hin hx)⟩
  · intro n p v hv
    apply (uncollapse_sat (S := S) he p v hv).trans
    exact tv_sat sub ht p _ (fun i => (uncollapse_spec (hv i)).1)

/-- Pure membership version, in the exact elementary-map semantics of World. -/
theorem countable_transitive (W : Z) (hW : W.IsTransitive)
    {a : Set Z} (ha : a ⊆ (W : Set Z)) (hc : a.Countable) :
    ∃ M : Z, ∃ π : Z → Z, M.IsTransitive ∧ (M : Set Z).Countable ∧
      Elementary (fun _ => False) M W π ∧ ∀ x ∈ a, ∃ y ∈ M, π y = x := by
  obtain ⟨M, π, ht, hc', hm, hr, he⟩ :=
    countable_transitive_expanded W hW (fun _ => False) ha hc
  exact ⟨M, π, ht, hc', ⟨hm, he⟩, hr⟩

end
end UniversalDet.Comparison.Hull
