module

public import AbcConjecture.Foundations.JetTheory.Bands.Degenerations

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Squeeze
open HCone Hadamard

section State
variable {K : Type} [Field K] {M N P : FiniteLengthSystem.{0} K}
def degenRefl (M : FiniteLengthSystem.{0} K) : FiniteLengthSystem.Degen M M where
  gr _ _ := OrderHom.id
  lengthGr _ _ _ := rfl
  gr_top _ _ := rfl
  map_le _ _ := le_rfl
  le_comap _ _ := le_rfl
  gr_oplus _ _ := rfl
def degenTrans (d : FiniteLengthSystem.Degen M N) (d' : FiniteLengthSystem.Degen N P) : FiniteLengthSystem.Degen M P where
  gr ι _ := (d'.gr ι).comp (d.gr ι)
  lengthGr ι _ A := (d'.lengthGr ι _).trans (d.lengthGr ι A)
  gr_top ι _ := by simp [d.gr_top, d'.gr_top]
  map_le t A := (d'.map_le t _).trans ((d'.gr _).mono (d.map_le t A))
  le_comap t B := ((d'.gr _).mono (d.le_comap t B)).trans (d'.le_comap t _)
  gr_oplus A B := by simp [d.gr_oplus, d'.gr_oplus]
theorem degenTrans_fil (d : FiniteLengthSystem.Degen M N) (d' : FiniteLengthSystem.Degen N P) (x) :
    (degenTrans d d').fil x = d'.fil (d.fil x) := rfl

structure State (𝒢 : Set (M.F × M.F)) : Type 1 where
  N : FiniteLengthSystem.{0} K
  d : FiniteLengthSystem.Degen M N
  opp : ∀ g ∈ 𝒢, Fil.Opp (d.fil g.1) (d.fil g.2)
variable {𝒢 : Set (M.F × M.F)}
@[reducible] def State.init (h : ∀ g ∈ 𝒢, Fil.Opp g.1 g.2) : State 𝒢 := ⟨M, degenRefl M, h⟩
theorem State.init_fil (h : ∀ g ∈ 𝒢, Fil.Opp g.1 g.2) (x) : (State.init h).d.fil x = x := rfl

theorem State.fil_box (σ : State 𝒢) {n n' x : M.F} (h : (n, n') ∈ 𝒢) (hx : Fil.Keeps n n' x) :
    σ.d.fil (x ⊞₂ n) = σ.d.fil x ⊞₂ σ.d.fil n ∧ σ.d.fil (x ⊞₂ n') = σ.d.fil x ⊞₂ σ.d.fil n' :=
  have h₁ := degen_keeps σ.d (σ.opp _ h) hx
  ⟨degen_box σ.d h₁.2.1.le, degen_box σ.d h₁.2.2.le⟩

theorem State.exists_gr (σ : State 𝒢) {V : M.F} (hV : ∀ g ∈ 𝒢, Fil.Keeps g.1 g.2 V) :
    ∃ τ : State 𝒢, (∀ x y, ip (σ.d.fil x) (σ.d.fil y) ≤ ip (τ.d.fil x) (τ.d.fil y)) ∧
      (∀ z, ip (τ.d.fil z) (τ.d.fil V) = ip (σ.d.fil z) (σ.d.fil V)) ∧
      ∀ z x, ip (τ.d.fil z) (τ.d.fil x ⊞₂ τ.d.fil V) =
        ip (τ.d.fil z) (τ.d.fil x) + ip (τ.d.fil z) (τ.d.fil V) := by
  obtain ⟨N, c, V', hc⟩ := FiniteLengthSystem.exists_grAlong σ.N (σ.d.fil V)
  have opp : ∀ g ∈ 𝒢, Fil.Opp ((degenTrans σ.d c).fil g.1) ((degenTrans σ.d c).fil g.2) := fun g hg => by
    rw [degenTrans_fil, degenTrans_fil]
    exact (grAlong_opp hc (σ.opp g hg) (degen_keeps σ.d (σ.opp g hg) (hV g hg)).1).1
  refine ⟨⟨N, degenTrans σ.d c, opp⟩, fun x y => ?_, fun z => ?_, fun z x => ?_⟩ <;> simp only [degenTrans_fil]
  · exact inner_le_inner_degen c _ _
  · exact hc.ip_eq _
  · exact Par.inner_box_of_parallel hc.opp ((hc.opp.keeps_iff _).1 (hc.keeps (σ.d.fil x)))
      ((hc.opp.keeps_iff _).1 (hc.keeps (σ.d.fil z)))

theorem keeps_box {L : Type*} [RkLat L] {n n' x y : Fil L} (h : Fil.Opp n n') (hx : Fil.Keeps n n' x)
    (hy : Fil.Keeps n n' y) : Fil.Keeps n n' (x ⊞₂ y) :=
  (h.keeps_iff _).2 (Par.box h ((h.keeps_iff _).1 hx) ((h.keeps_iff _).1 hy))
end State

section Frames
variable {p : ℕ} [Fact p.Prime]
def partner : OnePoint (ZMod p) → Vec p
  | OnePoint.infty => e p 0
  | (_ : ZMod p) => -e p 1
def coform : OnePoint (ZMod p) → Form p
  | OnePoint.infty => eStar p 1
  | (_ : ZMod p) => eStar p 0
theorem formAt_partner (s : OnePoint (ZMod p)) : formAt s (partner s) = 1 := by
  induction s using OnePoint.rec <;> simp [formAt, partner]
theorem formAt_partner_ne (s : OnePoint (ZMod p)) : formAt s (partner s) ≠ 0 := by
  rw [formAt_partner]; exact one_ne_zero
theorem partner_ne_zero (s : OnePoint (ZMod p)) : partner s ≠ 0 := fun h => formAt_partner_ne s (by rw [h, map_zero])
theorem formAt_self (s : OnePoint (ZMod p)) : formAt s (vecAt s) = 0 := formAt_vecAt.2 rfl
theorem vecAt_zero : vecAt ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by simp [vecAt]

theorem exists_toNode (s : OnePoint (ZMod p)) :
    ∃ g : FinitaryGL p, g.1 (e p 0) = vecAt s ∧ g.1 (e p 1) = partner s ∧ coact g (eStar p 1) = formAt s := by
  have hf : FinForm p (coform s) := by induction s using OnePoint.rec <;> exact finForm_eStar _
  obtain ⟨g, hg⟩ := FinitaryGL.exists_frame ![vecAt s, partner s] ![coform s, formAt s]
    (fun i => by fin_cases i; exacts [hf, finForm_formAt s]) (fun i j => by
      induction s using OnePoint.rec <;> fin_cases i <;> fin_cases j <;> simp [coform, formAt, vecAt, partner])
  exact ⟨g, (hg 0).1, (hg 1).1, (hg 1).2⟩
def toNode (s : OnePoint (ZMod p)) : FinitaryGL p := (exists_toNode s).choose
theorem toNode_e₀ (s : OnePoint (ZMod p)) : (toNode s).1 (e p 0) = vecAt s := (exists_toNode s).choose_spec.1
theorem toNode_e₁ (s : OnePoint (ZMod p)) : (toNode s).1 (e p 1) = partner s := (exists_toNode s).choose_spec.2.1
theorem toNode_eStar₁ (s : OnePoint (ZMod p)) : coact (toNode s) (eStar p 1) = formAt s :=
  (exists_toNode s).choose_spec.2.2

theorem span_frame (s : OnePoint (ZMod p)) :
    Submodule.span (ZMod p) {e p 0, e p 1} = Submodule.span (ZMod p) {vecAt s, partner s} := by
  induction s using OnePoint.rec with
  | infty => rw [Set.pair_comm]; rfl
  | coe s =>
    change _ = Submodule.span (ZMod p) {e p 0 + s • e p 1, -e p 1}
    refine le_antisymm ?_ ?_ <;> rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff] <;>
      simp only [SetLike.mem_coe, Submodule.mem_span_pair]
    · exact ⟨⟨1, s, by simp⟩, ⟨0, -1, by simp⟩⟩
    · exact ⟨⟨1, s, by simp⟩, ⟨0, -1, by simp⟩⟩
theorem indep_e₀₁ : LinearIndependent (ZMod p) ![e p 0, e p 1] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  exact ⟨by simpa using congrArg (eStar p 0) h, by simpa using congrArg (eStar p 1) h⟩

variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M}
open Member
theorem V_eq (X : Member a) (s : OnePoint (ZMod p)) : X.V = X.F (vecAt s) ⊞₂ X.F (partner s) :=
  X.line_box_line_eq_of_span_eq indep_e₀₁ (span_frame s)
theorem V_congr {X Y : Member a} (h : Eqv X Y) : X.V = Y.V := by
  rw [V, V, f, f, h.F (e_ne_zero 0), h.F (e_ne_zero 1)]
theorem V_smul (t : ℝ≥0) (X : Member a) : (t • X).V = t • X.V := (smul_box t _ _).symm
theorem V_sum {X Y Z : Member a} (h : IsSum X Y Z) : Z.V = X.V ⊞₂ Y.V := by
  have opp : ∀ i, Fil.Opp (Y.f i) (Y.h i) := fun i => Y.opp' (finForm_eStar i) (by simp)
  have par : ∀ {W : Member a}, Compat W Y → ∀ i j, Par (Y.f i) (Y.h i) (W.f j) := fun hW i j =>
    ((opp i).keeps_iff _).1 (hW.keepsF (finForm_eStar i) (by simp) (e_ne_zero j) (by
      rcases eq_or_ne i j with rfl | hij
      · exact .inr ⟨1, by simp⟩
      · exact .inl (by simp [hij])))
  have hXV : ∀ i, Par (Y.f i) (Y.h i) (X.f 0 ⊞₂ X.f 1) := fun i => Par.box (opp i) (par h.1 i 0) (par h.1 i 1)
  rw [V, V, V, f, f, h.F (e_ne_zero 0), h.F (e_ne_zero 1),
    ← Par.assoc (opp 1) (Par.box (opp 1) (par h.1 1 0) (par Y.compatible_self 1 0)) (par h.1 1 1),
    ← Par.assoc (opp 1) (hXV 1) (par Y.compatible_self 1 0), box_comm (X.f 0 ⊞₂ Y.f 0) (X.f 1),
    ← Par.assoc (opp 0) (par h.1 0 1) (par h.1 0 0), box_comm (X.f 1)]
theorem dist_V_le {X Y : Member a} (h : Compat X Y) : dist X.V Y.V ≤ 2 * dist (X.f 0) (Y.f 0) := by
  have h₁ : dist (X.f 1) (Y.f 1) = dist (X.f 0) (Y.f 0) := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq, dist_sq_eq, X.nrm_F (e_ne_zero 1), Y.nrm_F (e_ne_zero 1),
      h.inner_line_line (e_ne_zero 1)]
  rw [V, V]
  linarith [dist_box (X.f 0) (X.f 1) (Y.f 0) (Y.f 1)]
open Classical in
theorem nrm_leg_sq (X : Member a) (s : OnePoint (ZMod p)) : nrm (X.leg s) ^ 2 = nrm (X.f 0) ^ 2 / 2 := by
  rw [← coneInner_self, X.compatible_self.inner_leg_leg_eq_ite, ite_eq_left rfl, ipL, coneInner_self]
end Frames

end AbcFoundations.JetTheory.Squeeze
