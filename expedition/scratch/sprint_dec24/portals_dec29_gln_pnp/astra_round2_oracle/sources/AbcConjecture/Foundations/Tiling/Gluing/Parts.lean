module

public import AbcConjecture.Foundations.Tiling.ActiveEntry

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling.Gluing
variable {B Z W V A Z' W' : Type} {X X' : V → Type}

theorem fam_power_ne_zero {T : Fam B Z W V X} (h0 : T ≠ 0) (n : ℕ) : T.pw n ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  intro h
  exact prod_ne_zero_iff.2 (fun _ _ => hx) (congrFun₃ h (fun b _ => z b) (fun b _ => w b) fun v _ => x v)

theorem fam_kronecker_ne_zero {S : Fam B Z W V X} {T : Fam B Z' W' V X'} (hS : S ≠ 0) (hT : T ≠ 0) : S.kr T ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hS
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  obtain ⟨z', hz'⟩ := Function.ne_iff.1 hT
  obtain ⟨w', hw'⟩ := Function.ne_iff.1 hz'
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 hw'
  exact fun h => mul_ne_zero hx hx'
    (congrFun₃ h (fun b => (z b, z' b)) (fun b => (w b, w' b)) fun v => (x v, x' v))

variable [Fintype B] [DecidableEq B] [Fintype Z]

theorem exists_close_ne_zero {T : Fam B Z W V X} (h0 : T ≠ 0) :
    ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ T.close u θ ≠ 0 := by
  classical
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  refine ⟨fun b _ => w b, fun b z' => if z' = z b then 1 else 0, fun b z' => ?_, fun h => hw ?_⟩
  · by_cases e : z' = z b <;> simp [e]
  · funext x
    simpa [Fam.close, Fintype.prod_boole, ← funext_iff] using congrFun h x

def regroup (X : V → Type) (Z W A : Type) (n : ℕ) : ∀ p, (Fin n → legs X (fun _ : A => Z × W) p) →
    legs (fun v => Fin n → X v) (fun _ : A => (Fin n → Z) × (Fin n → W)) p
  | .inl _, x => x
  | .inr _, x => (fun i => (x i).1, fun i => (x i).2)

variable [Fintype W]

theorem tensorPow_copied (T : Fam B Z W V X) (node : A → B) (n : ℕ) (x : ∀ p, Fin n → legs X (fun _ : A => Z × W) p) :
    pw n (T.copied node) x = (T.pw n).copied node fun p => regroup X Z W A n p (x p) := by
  classical
  simp only [pw, Fam.copied]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.piComm _) _ _ fun z => ?_
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.piComm _) _ _ fun w => ?_
  rw [Fintype.prod_ite_zero]
  congr 1
  refine propext ⟨fun h a => ?_, fun h i a => ?_⟩
  · exact Prod.ext (funext fun i => congrArg Prod.fst (h i a)) (funext fun i => congrArg Prod.snd (h i a))
  · exact Prod.ext (congrFun (congrArg Prod.fst (h a)) i) (congrFun (congrArg Prod.snd (h a)) i)

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

theorem mul_val_copied_le_val_pow_copied (F : Flat) (T : Fam B Z W V X) (node : A → B) (n : ℕ) (y : V ⊕ A → E2) :
    n * F.val (at' (T.copied node) y) ≤ F.val (at' ((T.pw n).copied node) y) :=
  F.pow (T.copied node) y n ▸ F.res (Res.sub' (regroup X Z W A n) (tensorPow_copied T node n)) y

section caps
variable {D : CapData B} {ε γ₀ : ℝ}

omit [Fintype B] [DecidableEq B] in
theorem vert_finite (D : CapData B) (b : B) : (D.vert b).Finite := (Set.toFinite _).image _

omit [Fintype B] [DecidableEq B] in
theorem shrunk_finite (D : CapData B) (t : D.J → ℝ) (b : B) : (D.shrunk t b).Finite :=
  ((Set.toFinite _).image _).union ((Set.toFinite _).image _)

omit [Fintype B] in
theorem vert_nonempty (hD : D.Good ε γ₀) (b : B) : (D.vert b).Nonempty :=
  let ⟨a, ha⟩ := hD.onto b
  ⟨_, a, ha, rfl⟩

omit [Fintype B] in
theorem shrunk_nonempty (hD : D.Good ε γ₀) (hγ : 0 < γ₀) (t : D.J → ℝ) (b : B) : (D.shrunk t b).Nonempty := by
  obtain ⟨a, ha⟩ := hD.onto b
  rcases hc : D.capOf a with _ | i
  · exact ⟨_, .inl ⟨a, ⟨ha, hc⟩, rfl⟩⟩
  obtain ⟨j, hj, -⟩ := exists_ne_zero_of_sum_ne_zero (hγ.trans_le (hD.γ_ge i)).ne'
  refine ⟨_, .inr ⟨j, ?_, rfl⟩⟩
  exact (hD.cap_node _ _ (hD.capOf_pairVertex_eq j)).trans <| (mem_filter.1 hj).2 ▸ (hD.cap_node a i hc).symm.trans ha

omit [Fintype B] in
theorem shrunk_subset (hD : D.Good ε γ₀) {t : D.J → ℝ} (ht : ∀ j, t j ∈ Set.Icc (0 : ℝ) 1) (b : B) :
    D.shrunk t b ⊆ convexHull ℝ (D.vert b) := by
  rintro _ (⟨a, ha, rfl⟩ | ⟨j, rfl, rfl⟩)
  · exact subset_convexHull ℝ _ ⟨a, ha.1, rfl⟩
  · have hk : D.pos (D.kv j) ∈ D.vert (D.pairNode j) := ⟨_, rfl, rfl⟩
    exact (convex_convexHull ℝ _).lineMap_mem (subset_convexHull ℝ _ hk) (hD.pairPoint_mem j) (ht j)

omit [Fintype B] [DecidableEq B] in
theorem isBodies_hull {R : Set E2} {K S : B → Set E2} (hK : IsBodies R K) (hfin : ∀ b, (S b).Finite)
    (hne : ∀ b, (S b).Nonempty) (hS : ∀ b, S b ⊆ K b) :
    IsBodies R (fun b => convexHull ℝ (S b)) ∧ ∀ b, convexHull ℝ (S b) ⊆ K b :=
  have hsub := fun b => convexHull_min (hS b) (hK b).2.2.1
  ⟨fun b => ⟨(hne b).convexHull, (hfin b).isCompact_convexHull ℝ, convex_convexHull ℝ _,
    (hsub b).trans (hK b).2.2.2⟩, hsub⟩

omit [Fintype B] [DecidableEq V] in
theorem V1_actPlace_le (hD : D.Good ε γ₀) {y : V → E2} (hR : ∀ b, D.vert b ⊆ region y) :
    Flat.V1 (D.actPlace y) ≤ Flat.V1 y := by
  refine V1_le_of_mem_hull _ _ ?_
  rintro (v | a | j | j)
  · exact (inRegion y v).2
  · exact hR _ ⟨a, rfl, rfl⟩
  · exact hR _ ⟨D.kv j, rfl, rfl⟩
  · exact convexHull_min (hR _) (convex_convexHull ℝ _) (hD.pairPoint_mem j)

end caps

end AbcFoundations.Tiling.Gluing
