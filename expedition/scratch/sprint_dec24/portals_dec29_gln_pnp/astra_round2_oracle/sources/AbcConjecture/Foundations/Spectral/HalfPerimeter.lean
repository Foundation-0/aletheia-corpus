module

public import AbcConjecture.Foundations.Spectral.Flats
public import AbcConjecture.Foundations.Spectral.Polygon

@[expose] public section

open Finset Filter Topology

namespace AbcFoundations

namespace Flat
variable (F : Flat) {V V' : Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']

private theorem convexOn_g : ConvexOn ℝ Set.univ fun y : V → E2 => F.g y := by
  have h := (F.convexOn (unitOn (A := Bool) (univ : Finset V))).smul (inv_nonneg.2 (Real.log_nonneg one_le_two))
  simpa only [PFun.g, div_eq_inv_mul, smul_eq_mul] using h

private theorem g_translate (y : V → E2) (c : E2) : F.g (fun v => y v + c) = F.g y :=
  congrArg (· / Real.log 2) (F.translate (at' (unitOn (A := Bool) (univ : Finset V)) y) c)

private theorem g_submod_range {W Z : Type} [Fintype W] [DecidableEq W] [Fintype Z] [DecidableEq Z] [Nonempty Z]
    {y : V → E2} {y' : V' → E2} {w : W → E2} {z : Z → E2} (hw : Set.range w ⊆ Set.range y ∪ Set.range y')
    (hz : Set.range z ⊆ Set.range y ∩ Set.range y') : F.g w + F.g z ≤ F.g y + F.g y' := by
  classical
  let u : V ⊕ V' → E2 := Sum.elim y y'
  let S : Finset (V ⊕ V') := univ.filter fun a => u a ∈ Set.range y
  let T : Finset (V ⊕ V') := univ.filter fun a => u a ∈ Set.range y'
  have hS : ∀ a, a ∈ S ↔ u a ∈ Set.range y := fun a => mem_filter_univ a
  have hT : ∀ a, a ∈ T ↔ u a ∈ Set.range y' := fun a => mem_filter_univ a
  have hinter : ∀ c, ∃ a ∈ S ∩ T, u a = z c := fun c => by
    obtain ⟨⟨v, hv⟩, h'⟩ := hz (Set.mem_range_self c)
    exact ⟨.inl v, mem_inter.2 ⟨(hS _).2 ⟨v, rfl⟩, (hT _).2 (hv ▸ h' :)⟩, hv⟩
  have hne : (S ∩ T).Nonempty := (hinter (Classical.arbitrary Z)).imp fun _ h => h.1
  have h1 : F.g w ≤ F.g fun a : (S ∪ T : Finset _) => u a := F.g_mono fun p hp => by
    obtain ⟨v, rfl⟩ | ⟨v, rfl⟩ := hw hp
    · exact ⟨⟨.inl v, mem_union_left _ ((hS _).2 ⟨v, rfl⟩)⟩, rfl⟩
    · exact ⟨⟨.inr v, mem_union_right _ ((hT _).2 ⟨v, rfl⟩)⟩, rfl⟩
  have h2 : F.g z ≤ F.g fun a : (S ∩ T : Finset _) => u a := F.g_mono <| Set.range_subset_iff.2 fun c => by
    obtain ⟨a, ha, h⟩ := hinter c
    exact ⟨⟨a, ha⟩, h⟩
  have h3 : (F.g fun a : S => u a) ≤ F.g y := F.g_mono <| Set.range_subset_iff.2 fun a => (hS _).1 a.2
  have h4 : (F.g fun a : T => u a) ≤ F.g y' := F.g_mono <| Set.range_subset_iff.2 fun a => (hT _).1 a.2
  linarith [F.g_submod u S T hne]

theorem g_le_of_hull {y : V → E2} {y' : V' → E2} (h : Set.range y ⊆ convexHull ℝ (Set.range y')) :
    F.g y ≤ F.g y' := by
  have hconv : Convex ℝ {z ∈ (Set.univ : Set (V → E2)) | F.g z ≤ F.g y'} := F.convexOn_g.convex_le _
  have hsub : (Set.univ.pi fun _ : V => Set.range y') ⊆ {z ∈ (Set.univ : Set (V → E2)) | F.g z ≤ F.g y'} :=
    fun z hz => ⟨trivial, F.g_mono (Set.range_subset_iff.2 fun v => hz v trivial)⟩
  exact (convexHull_min hsub hconv (mem_convexHull_pi fun v _ => h (Set.mem_range_self v))).2

theorem two_g_le_path (n : ℕ) (v : ℕ → E2) :
    2 * F.g (fun i : Fin (n + 1) => v i) ≤ ∑ i ∈ range n, dist (v i) (v (i + 1)) + dist (v n) (v 0) := by
  induction n with
  | zero =>
    have h : F.g (fun i : Fin (0 + 1) => v i) ≤ F.d (v 0) (v 0) :=
      F.g_mono (Set.range_subset_iff.2 fun i => ⟨0, by rw [Fin.fin_one_eq_zero i]; rfl⟩)
    rw [F.d_self] at h
    rw [sum_range_zero, dist_self]
    linarith
  | succ n ih =>
    have hglue : F.g (fun i : Fin (n + 1 + 1) => v i) + F.d (v 0) (v n) ≤
        F.g (fun i : Fin (n + 1) => v i) + F.g ![v 0, v n, v (n + 1)] := by
      refine F.g_submod_range (Set.range_subset_iff.2 fun i => ?_) (Set.range_subset_iff.2 fun i => ?_)
      · induction i using Fin.lastCases with
        | last => exact .inr ⟨2, rfl⟩
        | cast i => exact .inl ⟨i, rfl⟩
      · fin_cases i
        · exact ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩
        · exact ⟨⟨Fin.last n, rfl⟩, ⟨1, rfl⟩⟩
    have htri := F.two_g_le_perimeter (v 0) (v n) (v (n + 1))
    simp only [F.eucl] at hglue htri
    rw [sum_range_succ]
    linarith [dist_comm (v 0) (v n)]

private noncomputable def ladder (y : V → E2) (s : E2) (n : ℕ) : ℝ :=
  F.g fun p : V × Fin (n + 1) => y p.1 + (p.2 : ℝ) • s

private theorem ladder_concave [Nonempty V] (y : V → E2) (s : E2) (n : ℕ) :
    F.ladder y s (n + 2) + F.ladder y s n ≤ 2 * F.ladder y s (n + 1) := by
  have hstep : ∀ (v : V) (j : ℕ), y v + (j : ℝ) • s + s = y v + ((j + 1 : ℕ) : ℝ) • s := fun v j => by
    rw [Nat.cast_succ, add_smul, one_smul, add_assoc]
  have h := F.g_submod_range (y := fun p : V × Fin (n + 2) => y p.1 + (p.2 : ℝ) • s)
    (y' := fun p : V × Fin (n + 2) => y p.1 + (p.2 : ℝ) • s + s)
    (w := fun p : V × Fin (n + 3) => y p.1 + (p.2 : ℝ) • s)
    (z := fun p : V × Fin (n + 1) => y p.1 + (p.2 : ℝ) • s + s)
    (Set.range_subset_iff.2 fun ⟨v, j⟩ => by
      induction j using Fin.cases with
      | zero => exact .inl ⟨(v, 0), rfl⟩
      | succ j => exact .inr ⟨(v, j), hstep v j⟩)
    (Set.range_subset_iff.2 fun ⟨v, j⟩ => ⟨⟨(v, j.succ), (hstep v j).symm⟩, ⟨(v, j.castSucc), rfl⟩⟩)
  rw [F.g_translate, F.g_translate] at h
  rw [two_mul]
  exact h

private theorem ladder_le [Nonempty V] (y : V → E2) (s : E2) (n : ℕ) :
    F.ladder y s n ≤ F.ladder y s 0 + n * (F.ladder y s 1 - F.ladder y s 0) := by
  have hinc : ∀ k, F.ladder y s (k + 1) - F.ladder y s k ≤ F.ladder y s 1 - F.ladder y s 0 := fun k => by
    induction k with
    | zero => exact le_rfl
    | succ k ih => linarith [F.ladder_concave y s k]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    linarith [hinc n]

private theorem le_ladder [Nonempty V] (y : V → E2) (s : E2) (n : ℕ) : n * ‖s‖ ≤ F.ladder y s n := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have h := F.d_le_g (fun p : V × Fin (n + 1) => y p.1 + (p.2 : ℝ) • s) (v, Fin.last n) (v, 0)
  rw [F.eucl] at h
  simpa [norm_smul, ladder] using h

theorem g_add_segment [Nonempty V] (y : V → E2) (s : E2) :
    F.g y + ‖s‖ ≤ F.g fun p : V × Bool => y p.1 + if p.2 then s else 0 := by
  have h0 : F.g y ≤ F.ladder y s 0 := F.g_mono (Set.range_subset_iff.2 fun v => ⟨(v, 0), by simp⟩)
  have h1 : F.ladder y s 1 ≤ F.g fun p : V × Bool => y p.1 + if p.2 then s else 0 :=
    F.g_mono <| Set.range_subset_iff.2 fun ⟨v, j⟩ => by
      fin_cases j
      · exact ⟨(v, false), by simp⟩
      · exact ⟨(v, true), by simp⟩
  have hslope : ‖s‖ ≤ F.ladder y s 1 - F.ladder y s 0 := by
    by_contra hlt
    obtain ⟨n, hn⟩ := exists_nat_gt (F.ladder y s 0 / (‖s‖ - (F.ladder y s 1 - F.ladder y s 0)))
    rw [div_lt_iff₀ (sub_pos.2 (not_le.1 hlt))] at hn
    linarith [F.le_ladder y s n, F.ladder_le y s n]
  linarith

theorem le_g_zonotope {n : ℕ} (c : E2) (s : Fin n → E2) :
    ∑ i, ‖s i‖ ≤ F.g fun b : Fin n → Bool => c + ∑ i, (if b i then s i else 0) := by
  induction n with
  | zero => simpa using F.g_nonneg _
  | succ n ih =>
    have hadd := F.g_add_segment (fun b : Fin n → Bool => c + ∑ i, (if b i then s i.succ else 0)) (s 0)
    rw [Fin.sum_univ_succ, add_comm]
    refine (add_le_add_left (ih fun i => s i.succ) _).trans (hadd.trans (F.g_mono ?_))
    rintro _ ⟨⟨b, b₀⟩, rfl⟩
    refine ⟨Fin.cons b₀ b, ?_⟩
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    abel

theorem g_midpoint_le [Nonempty V] [Nonempty V'] (y : V → E2) (y' : V' → E2) :
    F.g (fun p : V × V' => midpoint ℝ (y p.1) (y' p.2)) ≤ (F.g y + F.g y') / 2 := by
  have h := F.convexOn_g.2 (Set.mem_univ fun p : V × V' => y p.1) (Set.mem_univ fun p : V × V' => y' p.2)
    one_half_pos.le one_half_pos.le (add_halves 1)
  have e : (fun p : V × V' => midpoint ℝ (y p.1) (y' p.2)) =
      (1 / 2 : ℝ) • (fun p : V × V' => y p.1) + (1 / 2 : ℝ) • fun p : V × V' => y' p.2 := by
    funext p
    simp [midpoint_eq_smul_add]
  have h1 : (F.g fun p : V × V' => y p.1) ≤ F.g y := F.g_mono (Set.range_subset_iff.2 fun p => ⟨p.1, rfl⟩)
  have h2 : (F.g fun p : V × V' => y' p.2) ≤ F.g y' := F.g_mono (Set.range_subset_iff.2 fun p => ⟨p.2, rfl⟩)
  simp only [smul_eq_mul] at h
  rw [e]
  linarith

theorem g_le_V1 [Nonempty V] (y : V → E2) : F.g y ≤ V1 y := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, v, h1, h2⟩ := exists_path y hε
  have e : v '' Set.Iic n = Set.range fun i : Fin (n + 1) => v i := by
    ext p
    exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, Nat.lt_succ_of_le hi⟩, h⟩, fun ⟨i, h⟩ => ⟨i, Nat.le_of_lt_succ i.2, h⟩⟩
  linarith [F.g_le_of_hull (e ▸ h1), F.two_g_le_path n v]

theorem g_eq_V1 [Nonempty V] (y : V → E2) : F.g y = V1 y := by
  refine le_antisymm (F.g_le_V1 y) (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨n, c, s, h1, h2⟩ := exists_zonotope y (half_pos hε)
  have h3 := F.g_le_of_hull (y := fun b : Fin n → Bool => c + ∑ i, (if b i then s i else 0))
    (Set.range_subset_iff.2 h1)
  linarith [F.le_g_zonotope c s, F.g_midpoint_le y fun v => -y v, F.g_le_V1 fun v => -y v, V1_neg y]

end Flat

end AbcFoundations
