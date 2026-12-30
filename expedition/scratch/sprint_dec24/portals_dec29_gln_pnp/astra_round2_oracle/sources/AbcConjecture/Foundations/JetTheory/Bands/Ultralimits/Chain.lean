module

public import AbcConjecture.Foundations.JetTheory.Bands.Ultralimits.EquivariantMaps

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Ultralimits
open HCone Hadamard
variable {K : Type} [Field K] {G : Type} [Group G]

theorem ici_mem (n : ℕ) : Set.Ici n ∈ hyperfilter ℕ := Nat.hyperfilter_le_atTop (mem_atTop n)

section Degen
variable {O : ℕ → Obj K G} (d : ∀ n, EDegen (O n).a (O (n + 1)).a)
def iter {n m : ℕ} (h : n ≤ m) : EDegen (O n).a (O m).a :=
  Nat.leRec (motive := fun m _ => EDegen (O n).a (O m).a) (EquivariantHom.refl _).degen (fun k _ D => D.trans (d k)) h
theorem iter_self (n : ℕ) (x) : (iter d (le_refl n)).fil x = x := by
  rw [iter, Nat.leRec_self]; rfl
theorem iter_succ {n m : ℕ} (h : n ≤ m) (x) :
    (iter d (h.trans m.le_succ)).fil x = (d m).fil ((iter d h).fil x) := by
  rw [iter, Nat.leRec_succ (h1 := h)]; rfl
theorem eq_iter {n : ℕ} {x : ∀ m, (O m).M.F} (hx : ∀ m ≥ n, x (m + 1) = (d m).fil (x m)) {m : ℕ} (h : n ≤ m) :
    x m = (iter d h).fil (x n) := by
  induction m, h using Nat.le_induction with
  | base => rw [iter_self]
  | succ m h ih => rw [iter_succ d h, ← ih, hx m h]
theorem iter_left {n m : ℕ} (h : n + 1 ≤ m) (x) :
    (iter d (n.le_succ.trans h)).fil x = (iter d h).fil ((d n).fil x) := by
  induction m, h using Nat.le_induction with
  | base => rw [iter_self, iter_succ d (le_refl n), iter_self]
  | succ m h ih => rw [iter_succ d h, ← ih, iter_succ d (n.le_succ.trans h)]
end Degen

theorem exists_chain (O : ℕ → Obj K G) (d : ∀ n, EDegen (O n).a (O (n + 1)).a) :
    ∃ (Ω : Obj K G) (l : ∀ n, EDegen (O n).a Ω.a), (∀ n x, (l (n + 1)).fil ((d n).fil x) = (l n).fil x) ∧
      ∀ (n : ℕ) (x y : ∀ m, (O m).M.F) (t : ℝ),
        (∀ m ≥ n, x (m + 1) = (d m).fil (x m) ∧ y (m + 1) = (d m).fil (y m) ∧ ip (x m) (y m) = t) →
        ip ((l n).fil (x n)) ((l n).fil (y n)) = t := by
  obtain ⟨Ω, ⟨U⟩⟩ := exists_equivariantUltraproduct (hyperfilter ℕ) O
  choose l hl using fun n => U.exists_equivariant_degen_ultraproduct (ici_mem n) fun m (h : n ≤ m) => iter d h
  refine ⟨Ω, l, fun n x => ?_, fun n x y t h => ?_⟩
  · obtain ⟨y, hy⟩ := exists_extend (α := fun m => (O m).M.F) (Set.Ici n) fun m h => (iter d h).fil x
    rw [(hl n x y hy).2]
    exact (hl (n + 1) _ y fun m h => (hy m (n.le_succ.trans h)).trans (iter_left d h x)).2
  · obtain ⟨tx, ex⟩ := hl n (x n) x fun m => eq_iter d fun k hk => (h k hk).1
    obtain ⟨ty, ey⟩ := hl n (y n) y fun m => eq_iter d fun k hk => (h k hk).2.1
    rw [ex, ey]
    refine tendsto_nhds_unique (U.toUP.tendsto_inner_ultralimit (fun m => (O m).one) tx ty) (tendsto_const_nhds.congr' ?_)
    filter_upwards [ici_mem n] with m hm using (h m hm).2.2.symm

section Ext
variable {S : ℕ → Stage K G} (E : ∀ n, Ext (S n) (S (n + 1)))
def iterExt {n m : ℕ} (h : n ≤ m) : Ext (S n) (S m) :=
  Nat.leRec (motive := fun m _ => Ext (S n) (S m)) (Ext.refl _) (fun k _ D => D.trans (E k)) h
theorem iterExt_self (n : ℕ) : iterExt E (le_refl n) = Ext.refl _ := Nat.leRec_self _ _
theorem iterExt_succ {n m : ℕ} (h : n ≤ m) : iterExt E (h.trans m.le_succ) = (iterExt E h).trans (E m) :=
  Nat.leRec_succ _ _ h
theorem iterExt_left {n m : ℕ} (h : n + 1 ≤ m) : iterExt E (n.le_succ.trans h) = (E n).trans (iterExt E h) := by
  induction m, h using Nat.le_induction with
  | base => rw [iterExt_self, iterExt_succ E (le_refl n), iterExt_self]; rfl
  | succ m h ih => rw [iterExt_succ E h, iterExt_succ E (n.le_succ.trans h), ih]; rfl
end Ext

theorem exists_ext_chain (S : ℕ → Stage K G) (E : ∀ n, Ext (S n) (S (n + 1))) :
    ∃ (T : Stage K G) (l : ∀ n, Ext (S n) T), ∀ n,
      (∀ ι [Fintype ι] A, (l (n + 1)).i.hom.app ι ((E n).i.hom.app ι A) = (l n).i.hom.app ι A) ∧
      ∀ ι [Fintype ι] A, (l (n + 1)).i'.hom.app ι ((E n).i'.hom.app ι A) = (l n).i'.hom.app ι A := by
  obtain ⟨P, ⟨U⟩⟩ := exists_equivariantUltraproduct (hyperfilter ℕ) fun m => (S m).src
  obtain ⟨P', ⟨U'⟩⟩ := exists_equivariantUltraproduct (hyperfilter ℕ) fun m => (S m).tgt
  obtain ⟨D, gr, fil⟩ := U.toUP.exists_degen₂ (fun m => (S m).src.one) U'.toUP fun m => (S m).d.toDegen
  have equi : ∀ g ι [Fintype ι] A, D.gr ι ((P.a.hom g).app ι A) = (P'.a.hom g).app ι (D.gr ι A) := fun g ι _ A => by
    obtain ⟨A, rfl⟩ := U.surj ι A
    simp only [U.act, U'.act, gr, EDegen.equi]
  choose j app lim using fun n => U.exists_equivariantHom_ultraproduct (ici_mem n) fun m (h : n ≤ m) => (iterExt E h).i
  choose j' app' lim' using fun n => U'.exists_equivariantHom_ultraproduct (ici_mem n) fun m (h : n ≤ m) => (iterExt E h).i'
  have comm : ∀ n x, D.fil ((j n).fil x) = (j' n).fil ((S n).d.fil x) := fun n x => by
    obtain ⟨y, hy⟩ := exists_extend (α := fun m => (S m).src.M.F) (Set.Ici n) fun m h => (iterExt E h).i.fil x
    obtain ⟨tight, e⟩ := lim n x y hy
    rw [e, fil y tight]
    exact (lim' n _ _ fun m h => by rw [hy m h]; exact (iterExt E h).comm x).2.symm
  refine ⟨⟨P, P', ⟨D, equi⟩⟩, fun n => ⟨j n, j' n, comm n⟩, fun n => ⟨fun ι _ A => ?_, fun ι _ A => ?_⟩⟩
  · obtain ⟨T, hT⟩ := exists_extend (α := fun m => (S m).src.M.Sub ι) (Set.Ici n)
      fun m h => (iterExt E h).i.hom.app ι A
    exact (app (n + 1) ι _ T fun m h => by rw [hT m (n.le_succ.trans h), iterExt_left E h]; rfl).trans
      (app n ι A T hT).symm
  · obtain ⟨T, hT⟩ := exists_extend (α := fun m => (S m).tgt.M.Sub ι) (Set.Ici n)
      fun m h => (iterExt E h).i'.hom.app ι A
    exact (app' (n + 1) ι _ T fun m h => by rw [hT m (n.le_succ.trans h), iterExt_left E h]; rfl).trans
      (app' n ι A T hT).symm

end AbcFoundations.JetTheory.Ultralimits
