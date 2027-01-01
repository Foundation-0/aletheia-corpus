import UniversalDet.Elementarity

namespace UniversalDet
noncomputable section
open ZFSet
variable {M N : Z} {S : Z → Prop} {j : Z → Z}

/-- For each member of a graph choose an argument that identifies that member.
This is used together with totality on the pointwise image of the domain. -/
def Indexed (W f I : Z) : Prop :=
  ∀ p ∈ f, ∃ i ∈ I, ∀ r ∈ f, ∀ z ∈ W, r = pair i z → r = p

def Form.indexed {α : Type} (f I : α) : Form α :=
  all (imp (.mem none (some f))
    (.ex (.conj (.mem none (some (some I)))
      (all (imp (.mem none (some (some (some f))))
        (all (imp (ordered (some (some none)) none (some none))
          (.eq (some none) (some (some (some none)))))))))))

theorem Form.sat_indexed {α : Type} {W : Z} (hW : W.IsTransitive)
    (S : Z → Prop) (v : α → Z) (f I : α) (hf : v f ∈ W) (hi : v I ∈ W) :
    (indexed f I).sat W S v ↔ Indexed W (v f) (v I) := by
  simp only [indexed, sat_all, sat_imp, Form.sat, bindVar]
  constructor
  · intro h p hp
    obtain ⟨i, _, ii, e⟩ := h p (hW _ hf hp) hp
    refine ⟨i, ii, ?_⟩
    intro r hr z hz eq
    apply e r (hW _ hf hr) hr z hz
    exact (sat_ordered hW S (bindVar z (bindVar r (bindVar i (bindVar p v))))
      (some (some none)) none (some none) (hW _ hf hr)).mpr eq
  · intro h p _ hp
    obtain ⟨i, ii, e⟩ := h p hp
    refine ⟨i, hW _ hi ii, ii, ?_⟩
    intro r rw' hr z hz eq
    exact e r hr z hz ((sat_ordered hW S (bindVar z (bindVar r (bindVar i (bindVar p v))))
      (some (some none)) none (some none) rw').mp eq)

theorem Elementary.indexed (e : Elementary S M N j)
    (hm : M.IsTransitive) (hn : N.IsTransitive) {f I : Z}
    (hf : f ∈ M) (hi : I ∈ M) (h : Indexed M f I) :
    Indexed N (j f) (j I) := by
  let v : Fin 2 → Z := fun i => if i.val = 0 then f else I
  have hv : InModel M v := fun i => by unfold v; split <;> assumption
  exact (Form.sat_indexed hn S (j ∘ v) 0 1 (e.maps hf) (e.maps hi)).mp
    ((e.2 2 (.indexed 0 1) v hv).mp ((Form.sat_indexed hm S v 0 1 hf hi).mpr h))

def omegaZ : Z := Ordinal.omega0.toZFSet

theorem natZ_in_omega (n : ℕ) : natZ n ∈ omegaZ :=
  Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)

theorem omegaZ_cases {i : Z} (hi : i ∈ omegaZ) : ∃ n, natZ n = i := by
  obtain ⟨o,ho,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hi
  obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp ho
  exact ⟨n,rfl⟩

theorem indexed_seq (W : Z) (x : ℕ → Z) : Indexed W (seqZ x) omegaZ := by
  intro p hp
  obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hp
  refine ⟨natZ n, natZ_in_omega n, ?_⟩
  intro r hr z _ eq
  rw [eq] at hr ⊢
  rw [← (seqZ_apply _ _ _).mp hr]

theorem Elementary.seq (e : Elementary S M N j)
    (hm : M.IsTransitive) (hn : N.IsTransitive) {κ η : Ord}
    (past : MovesPast j κ η) (big : Ordinal.omega0 < κ) (hw : omegaZ ∈ M)
    (x : ℕ → Z) (hx : ∀ n, x n ∈ M) (hp : seqZ x ∈ M) :
    j (seqZ x) = seqZ (j ∘ x) := by
  have entry (n : ℕ) : pair (natZ n) (j (x n)) ∈ j (seqZ x) := by
    have a : pair (natZ n) (x n) ∈ seqZ x := (seqZ_apply _ _ _).mpr rfl
    have b := hm _ hp a
    have c := (e.mem b hp).mp a
    rw [e.ordered hm hn (hm _ hw (natZ_in_omega n)) (hx n) b,
      show j (natZ n) = natZ n from past.1 _ ((Ordinal.natCast_lt_omega0 n).trans big)] at c
    exact c
  have hi := e.indexed hm hn hp hw (indexed_seq M x)
  rw [show j omegaZ = omegaZ from past.1 _ big] at hi
  ext p
  constructor
  · intro pIn
    obtain ⟨i, io, key⟩ := hi p pIn
    obtain ⟨n,rfl⟩ := omegaZ_cases io
    exact ZFSet.mem_range.mpr ⟨n, key _ (entry n) _ (e.maps (hx n)) rfl⟩
  · intro h
    obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp h
    exact entry n

/-- The equivalence (7.2) on every old play, with no assumption on
membership of the pointwise range of X in the canonical model. -/
theorem Elementary.payoff (e : Elementary S M N j)
    (hm : M.IsTransitive) (hn : N.IsTransitive) {κ η : Ord}
    (past : MovesPast j κ η) (big : Ordinal.omega0 < κ) (hw : omegaZ ∈ M)
    {X A : Z} (hX : X ∈ M) (hA : A ∈ M)
    (x : Play (Letter X)) (hp : playZ x ∈ M) :
    playZ x ∈ A ↔ playZ ((fun a : Letter X =>
      (⟨j a.val, (e.mem (hm _ hX a.property) hX).mp a.property⟩ : Letter (j X))) ∘ x) ∈ j A := by
  have eq := e.seq hm hn past big hw (fun n => (x n).val)
    (fun n => hm _ hX (x n).property) hp
  exact (e.mem hp hA).trans (by unfold playZ at *; rw [eq]; rfl)

end
end UniversalDet
