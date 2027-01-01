import UniversalDet.LimitFormula

/-!
# ZF closure of a transitive intersection

The hypothesis on the intersection is internality of sufficiently high
reflecting rank cuts. In particular Separation and Replacement in the
intersection are conclusions. The preceding models are not required to
contain the sequence of preceding models.
-/

namespace UniversalDet.Limit
noncomputable section
open ZFSet

/-- The earlier stages and their actual pointwise intersection. -/
structure Intersection (D : Ord → Z) (a : Ord) (M : Z) : Prop where
  pos : 0 < a
  prior : ∀ b < a, ModelsZF (D b)
  mem : ∀ x : Z, x ∈ M ↔ ∀ b < a, x ∈ D b

/-- Sufficiently high elementary cuts which are sets of M. -/
def InternalCuts (M : Z) : Prop :=
  ∀ (n : ℕ) (v : Fin n → Z), InModel M v →
    ∃ η : Ord, rankIn M η ∈ M ∧ InModel (rankIn M η) v ∧
      Elementary (fun _ => False) (rankIn M η) M id

variable {D : Ord → Z} {a : Ord} {M : Z} {n : ℕ}

theorem cut_for (cuts : InternalCuts M) {x : Z} (hx : x ∈ M) {v : Fin n → Z}
    (hv : InModel M v) :
    ∃ η : Ord, rankIn M η ∈ M ∧ x ∈ rankIn M η ∧ InModel (rankIn M η) v ∧
      Elementary (fun _ => False) (rankIn M η) M id := by
  obtain ⟨η, hr, h, e⟩ := cuts (n+1) _ (in_front hx hv)
  exact ⟨η, hr, h 0, fun i => h i.succ, e⟩

namespace Intersection

variable (d : Intersection D a M)
include d

theorem below {b : Ord} (hb : b < a) : M ⊆ D b :=
  fun x hx => (d.mem x).mp hx b hb

theorem transitive : M.IsTransitive := by
  intro x hx y hy
  exact (d.mem y).mpr fun b hb => (d.prior b hb).trans _ (d.below hb hx) hy

theorem power (cuts : InternalCuts M) {x : Z} (hx : x ∈ M) :
    x.powerset ∩ M ∈ M := by
  obtain ⟨η, hr, h, _⟩ := cuts 1 (fun _ => x) (fun _ => hx)
  have hη := (rankIn_iff.mp (h 0)).2
  apply (d.mem _).mpr
  intro b hb
  have eq : x.powerset ∩ M = (x.powerset ∩ D b) ∩ rankIn M η := by
    ext y
    simp only [mem_inter, mem_powerset, rankIn_iff]
    exact ⟨fun h => ⟨⟨h.1, d.below hb h.2⟩, h.2, (rank_mono h.1).trans_lt hη⟩,
      fun h => ⟨h.1.1, h.2.1⟩⟩
  rw [eq]
  have m := d.prior b hb
  exact m.intersection (m.power _ (d.below hb hx)) (d.below hb hr)

theorem separates (cuts : InternalCuts M) : Separates M := by
  intro n p v hv x hx
  obtain ⟨η, hr, hxr, hvr, e⟩ := cut_for cuts hx hv
  have eq : x.sep (fun y => Holds M p (bindVar y v)) =
      x.sep (fun y => Holds (rankIn M η) p (bindVar y v)) := by
    ext y
    rw [mem_sep, mem_sep]
    apply and_congr_right
    intro hy
    have hyr := rankIn_trans d.transitive η x hxr hy
    exact (cut_holds e p _ (in_bind hyr hvr)).symm
  rw [eq]
  apply (d.mem _).mpr
  intro b hb
  exact sep_rank (d.prior b hb) (d.below hb hr) (d.below hb hx) p v
    (fun i => d.below hb (hv i))

theorem replaces (cuts : InternalCuts M) : Replaces M := by
  intro n p v hv x hx unique
  obtain ⟨η, hr, hxr, hvr, e⟩ := cut_for cuts hx hv
  let R := rankIn M η
  have sub : R ⊆ M := fun _ h => (rankIn_iff.mp h).1
  let z := R.sep (fun y => ∃ w ∈ x, Holds R p (bindVar y (bindVar w v)))
  have hz : z ∈ M := by
    apply (d.mem _).mpr
    intro b hb
    exact image_rank (d.prior b hb) (d.below hb hr) (d.below hb hx) p v
      (fun i => d.below hb (hv i))
  refine ⟨z, hz, ?_⟩
  intro y
  unfold z
  rw [mem_sep]
  constructor
  · rintro ⟨hy, w, hw, hp⟩
    have hwR := rankIn_trans d.transitive η x hxr hw
    exact ⟨sub hy, w, hw, (cut_holds e p _ (in_bind hy (in_bind hwR hvr))).mp hp⟩
  · rintro ⟨hy, w, hw, hp⟩
    have hwR := rankIn_trans d.transitive η x hxr hw
    have henv := in_bind hwR hvr
    have hex : Holds M (.ex p) (bindVar w v) := ⟨y, hy, hp⟩
    obtain ⟨u, hu, hp'⟩ := (cut_holds e (.ex p) _ henv).mpr hex
    have euy : u = y := (unique w hw).unique
      ⟨sub hu, (cut_holds e p _ (in_bind hu henv)).mp hp'⟩ ⟨hy, hp⟩
    subst y
    exact ⟨hu, w, hw, hp'⟩

theorem model (cuts : InternalCuts M) : ModelsZF M where
  trans := d.transitive
  empty := (d.mem _).mpr fun b hb => (d.prior b hb).empty
  pair := fun x hx y hy => (d.mem _).mpr fun b hb =>
    (d.prior b hb).pair x (d.below hb hx) y (d.below hb hy)
  union := fun x hx => (d.mem _).mpr fun b hb =>
    (d.prior b hb).union x (d.below hb hx)
  power := fun _ => d.power cuts
  infinity := (d.mem _).mpr fun b hb => (d.prior b hb).infinity
  sep := d.separates cuts
  repl := d.replaces cuts

/-- Countable closure is inherited, with no need for a sequence of
witnesses to closure in the individual stages. -/
theorem countable (closed : ∀ b < a, ∀ f : ℕ → Z, (∀ n, f n ∈ D b) → seqZ f ∈ D b)
    (f : ℕ → Z) (hf : ∀ n, f n ∈ M) : seqZ f ∈ M :=
  (d.mem _).mpr fun b hb => closed b hb f fun n => d.below hb (hf n)

end Intersection

end
end UniversalDet.Limit
