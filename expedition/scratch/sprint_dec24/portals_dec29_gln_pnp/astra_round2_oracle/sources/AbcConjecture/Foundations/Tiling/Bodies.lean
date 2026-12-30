module

public import AbcConjecture.Foundations.Tiling.Nodes
import AbcConjecture.Foundations.Tiling.NodeBodies.PlaneGeometry
import AbcConjecture.Foundations.Tiling.NodeBodies.Teleportation
import AbcConjecture.Foundations.Tiling.NodeBodies.Weights

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling
variable {B Z W V A : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

def region (y : V → E2) : Set E2 := convexHull ℝ (Set.range y)

def inRegion (y : V → E2) (v : V) : region y := ⟨y v, subset_convexHull ℝ _ ⟨v, rfl⟩⟩

def IsBodies (R : Set E2) (K : B → Set E2) : Prop :=
  ∀ b, (K b).Nonempty ∧ IsCompact (K b) ∧ Convex ℝ (K b) ∧ K b ⊆ R

def Adm (F : Flat) {R : Set E2} {G : ℝ} (K : B → Set E2) (ψ : NodeObjectPoint R B G) : Prop :=
  ψ.Extends F.toPFun Subtype.val id ∧
    ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → R), (∀ a, (pos a : E2) ∈ K b) → ψ.I b pos ≤ HalfPerimeter (K b)

def Phi (F : Flat) (T : Fam B Z W V X) (y : V → E2) (K : B → Set E2) : ℝ :=
  sInf {r | ∃ ψ : NodeObjectPoint (region y) B (Flat.V1 y), Adm F K ψ ∧ r = ψ.val T (inRegion y)}

variable (F : Flat) {T : Fam B Z W V X} {y : V → E2}

omit [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] in
private theorem range_fibre {R : Set E2} (node : A → B) (pos : A → R) (b : B) :
    Set.range (Subtype.val ∘ fun a : {a // node a = b} => pos a) = body node (Subtype.val ∘ pos) b :=
  (Set.image_eq_range (Subtype.val ∘ pos) {a | node a = b}).symm

theorem adm_hull {R : Set E2} {G : ℝ} (hG : 0 < G) {ψ : NodeObjectPoint R B G} (h : ψ.Extends F.toPFun Subtype.val id)
    {node : A → B} (hn : Function.Surjective node) (pos : A → R)
    (hI : ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ HalfPerimeter (body node (Subtype.val ∘ pos) b)) :
    Adm F (fun b => convexHull ℝ (body node (Subtype.val ∘ pos) b)) ψ := by
  refine ⟨h, fun b A' _ _ pos' hp => ?_⟩
  have hne : Nonempty {a // node a = b} := ⟨⟨_, (hn b).choose_spec⟩⟩
  have hfin : (body node (Subtype.val ∘ pos) b).Finite := (Set.toFinite _).image _
  have htell := NodeBodies.I_le_of_subset hG h b (isBounded_convexHull.2 hfin.isBounded) pos' hp
    (fun a : {a // node a = b} => pos a) fun a => subset_convexHull ℝ _ ⟨a, a.2, rfl⟩
  rw [range_fibre] at htell
  linarith [hI b]

theorem Adm.listBound {R : Set E2} {G : ℝ} (hG : 0 < G) {K : B → Set E2} {ψ : NodeObjectPoint R B G} (h : Adm F K ψ)
    (h0 : T ≠ 0) (y : V → R) (node : A → B) (pos : A → R) (hp : ∀ a, (pos a : E2) ∈ K (node a)) :
    ListBound F.toPFun T (Subtype.val ∘ y) node (Subtype.val ∘ pos) (ψ.val T y) fun b => HalfPerimeter (K b) := by
  intro M _ Mb u θ hne
  rw [← Sum.comp_elim, ← h.1]
  refine (ψ.close_le _ _ u θ).trans ?_
  rw [Function.id_comp, ψ.val_withList hG h0 y node pos Mb (NodeBodies.nonempty_of_close_ne_zero hne)]
  refine add_le_add le_rfl (sum_le_sum fun b _ => ?_)
  exact mul_le_mul_of_nonneg_right (h.2 b _ _ fun ⟨a, ha⟩ => ha ▸ hp a) (Real.log_natCast_nonneg _)

private theorem Adm.mono {R : Set E2} {G : ℝ} (hG : 0 < G) {K K' : B → Set E2} {ψ : NodeObjectPoint R B G} (h : Adm F K ψ)
    (hK : IsBodies R K) (hK' : IsBodies R K') (hKK : ∀ b, K b ⊆ K' b) : Adm F K' ψ := by
  classical
  refine ⟨h.1, fun b A _ _ pos hp => le_of_forall_pos_le_add fun ε hε => ?_⟩
  obtain ⟨S, hS, hSK, hV⟩ := exists_finset_halfPerimeter_sub_le (hK b).2.1.isBounded (hK b).1 hε
  have hne : Nonempty S := hS.coe_sort
  let pos' : S → R := fun p => ⟨p, (hK b).2.2.2 (hSK p.2)⟩
  have htell := NodeBodies.I_le_of_subset hG h.1 b (hK' b).2.1.isBounded pos hp pos' fun p => hKK b (hSK p.2)
  rw [show Set.range (Subtype.val ∘ pos') = S from Subtype.range_val] at htell
  linarith [h.2 b S pos' fun p => hSK p.2]

private theorem exists_adm_lim {R : Set E2} {G : ℝ} (hG : 0 < G) (𝒰 : Ultrafilter ℕ) (Ψ : ℕ → NodeObjectPoint R B G)
    (hΨ : ∀ i, (Ψ i).Extends F.toPFun Subtype.val id) {K : B → Set E2}
    (hI : ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → R), (∀ a, (pos a : E2) ∈ K b) →
      ∀ ε > 0, ∀ᶠ i in (𝒰 : Filter ℕ), (Ψ i).I b pos ≤ HalfPerimeter (K b) + ε)
    (y : V → R) {s : ℝ} (hs : ∀ ε > 0, ∀ᶠ i in (𝒰 : Filter ℕ), (Ψ i).val T y ≤ s + ε) :
    ∃ ψ : NodeObjectPoint R B G, Adm F K ψ ∧ ψ.val T y ≤ s := by
  obtain ⟨ψ, hψ⟩ := NodeObjectPoint.exists_lim hG 𝒰 Ψ
  refine ⟨ψ, ⟨fun S y' => ?_, fun b A _ _ pos hp => ?_⟩, ?_⟩
  · exact tendsto_nhds_unique (hψ _ _) (tendsto_const_nhds.congr fun i => (hΨ i S y').symm)
  · exact le_of_forall_pos_le_add fun ε hε => le_of_tendsto ((hψ _ _).div_const _) (hI b A pos hp ε hε)
  · exact le_of_forall_pos_le_add fun ε hε => le_of_tendsto (hψ _ _) (hs ε hε)

private theorem eventually_inv_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i : ℕ in (hyperfilter ℕ : Filter ℕ), 1 / ((i : ℝ) + 1) ≤ ε :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (eventually_le_nhds hε)).filter_mono
    (Nat.hyperfilter_le_atTop)

theorem Phi_le {K : B → Set E2} {ψ : NodeObjectPoint (region y) B (Flat.V1 y)} (h : Adm F K ψ) :
    Phi F T y K ≤ ψ.val T (inRegion y) :=
  csInf_le ⟨0, by rintro _ ⟨ψ', -, rfl⟩; exact ψ'.nonneg _ _⟩ ⟨ψ, h, rfl⟩

omit [Fintype B] [DecidableEq B] [DecidableEq V] in
private theorem isBodies_region [Nonempty V] : IsBodies (region y) fun _ : B => region y := fun _ =>
  ⟨(Set.range_nonempty y).mono (subset_convexHull ℝ _), (Set.finite_range y).isCompact_convexHull ℝ,
    convex_convexHull ℝ _, subset_rfl⟩

omit [DecidableEq V] in
private theorem nonempty_of_V1_pos (hy : 0 < Flat.V1 y) : Nonempty V := by
  by_contra hV
  rw [not_nonempty_iff] at hV
  rw [Subsingleton.elim y fun _ => 0, V1_const] at hy
  exact lt_irrefl _ hy

omit [DecidableEq V] in
private theorem g_le_region (pos : A → region y) : F.g (Subtype.val ∘ pos) ≤ Flat.V1 y := by
  rw [NodeBodies.g_eq_halfPerimeter_range, ← V1_eq_halfPerimeter]
  exact V1_le_of_mem_hull _ _ fun a => (pos a).2

section
variable (h0 : T ≠ 0) (hy : 0 < Flat.V1 y)
include h0 hy

private theorem exists_ext_region (node : A → B) (pos : A → region y) {s : ℝ} {r : B → ℝ}
    (h : ∀ n : ℕ, ListBound F.toPFun (T.pw n) y node (Subtype.val ∘ pos) (n * s) r) :
    ∃ ψ : NodeObjectPoint (region y) B (Flat.V1 y), ψ.Extends F.toPFun Subtype.val id ∧ ψ.val T (inRegion y) ≤ s ∧
      ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ r b :=
  have := nonempty_of_V1_pos hy
  exists_ext_list F.toPFun Subtype.val hy (fun _ _ _ => g_le_region F) h0 (inRegion y) node pos s r h

private theorem exists_adm {K : B → Set E2} (hK : IsBodies (region y) K) :
    ∃ ψ : NodeObjectPoint (region y) B (Flat.V1 y), Adm F K ψ := by
  choose c hc using fun b => (hK b).1
  let pos : B → region y := fun b => ⟨c b, (hK b).2.2.2 (hc b)⟩
  obtain ⟨C, -, hC⟩ := NodeBodies.exists_listBound_point F.toPFun T y c
  obtain ⟨ψ, hψ, -, hI⟩ := exists_ext_region F h0 hy id pos (hC B id)
  refine ⟨ψ, hψ, fun b A _ _ pos' hp => ?_⟩
  have hne : Nonempty {a // id a = b} := ⟨⟨b, rfl⟩⟩
  have htell := NodeBodies.I_le_of_subset hy hψ b (hK b).2.1.isBounded pos' hp (fun a : {a // id a = b} => pos a)
    fun ⟨a, ha⟩ => ha ▸ hc a
  have hV := firstIntrinsicVolume_nonneg (Set.finite_range (Subtype.val ∘ fun a : {a // id a = b} => pos a)).isBounded
  have hI0 : ψ.I b (fun a : {a // id a = b} => pos a) ≤ 0 := hI b
  linarith

theorem exists_min {K : B → Set E2} (hK : IsBodies (region y) K) :
    ∃ ψ : NodeObjectPoint (region y) B (Flat.V1 y), Adm F K ψ ∧ ψ.val T (inRegion y) = Phi F T y K := by
  obtain ⟨ψ₀, hψ₀⟩ := exists_adm F h0 hy hK
  have hseq : ∀ i : ℕ, ∃ ψ : NodeObjectPoint (region y) B (Flat.V1 y), Adm F K ψ ∧
      ψ.val T (inRegion y) < Phi F T y K + 1 / ((i : ℝ) + 1) := fun i => by
    obtain ⟨_, ⟨ψ, hψ, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (s := {r | ∃ ψ : NodeObjectPoint (region y) B (Flat.V1 y),
      Adm F K ψ ∧ r = ψ.val T (inRegion y)}) ⟨_, ψ₀, hψ₀, rfl⟩ (lt_add_of_pos_right _ Nat.one_div_pos_of_nat)
    exact ⟨ψ, hψ, hlt⟩
  choose Ψ hΨ hval using hseq
  obtain ⟨ψ, hψ, hle⟩ := exists_adm_lim F (T := T) (K := K) hy (hyperfilter ℕ) Ψ (fun i => (hΨ i).1)
    (fun b A _ _ pos hp ε hε => Eventually.of_forall fun i => by linarith [(hΨ i).2 b A pos hp]) (inRegion y)
    (s := Phi F T y K) fun ε hε => (eventually_inv_le hε).mono fun i hi => by linarith [hval i]
  exact ⟨ψ, hψ, hle.antisymm (Phi_le F hψ)⟩

theorem Phi_anti {K K' : B → Set E2} (hK : IsBodies (region y) K) (hK' : IsBodies (region y) K')
    (h : ∀ b, K b ⊆ K' b) : Phi F T y K' ≤ Phi F T y K := by
  obtain ⟨ψ, hψ, hval⟩ := exists_min F h0 hy hK
  exact hval ▸ Phi_le F (hψ.mono F hy hK hK' h)

theorem exists_closing {ε : ℝ} (hε : 0 < ε) : ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧
    (T.pw ν).close u θ ≠ 0 ∧
    ν * (Phi F T y (fun _ => region y) - ε) ≤ F.val (at' ((T.pw ν).close u θ) y) := by
  by_contra hcon
  push Not at hcon
  have hV := nonempty_of_V1_pos hy
  have hall := NodeBodies.close_le_of_zeroOne F.toPFun y fun ν hν u θ hθ hne => (hcon ν hν u θ hθ hne).le
  let pos : B × V → region y := fun a => inRegion y a.2
  obtain ⟨ψ, hψ, hval, hI⟩ := exists_ext_region F h0 hy Prod.fst pos fun n =>
    NodeBodies.listBound_of_close F.toPFun y Prod.fst (Subtype.val ∘ pos)
      (Sum.comp_elim Subtype.val (inRegion y) pos ▸ g_le_region F (Sum.elim (inRegion y) pos)) (hall n)
  have hbody : ∀ b, body Prod.fst (Subtype.val ∘ pos) b = Set.range y := fun b =>
    Set.ext fun p => ⟨fun ⟨a, _, h⟩ => ⟨a.2, h⟩, fun ⟨v, h⟩ => ⟨(b, v), rfl, h⟩⟩
  have hadm := adm_hull F hy hψ Prod.fst_surjective pos fun b => by
    rw [hbody, ← V1_eq_halfPerimeter]
    exact hI b
  simp only [hbody] at hadm
  have hle : Phi F T y (fun _ => region y) ≤ ψ.val T (inRegion y) := Phi_le F hadm
  linarith

private theorem exists_lim_bodies {L : B → Set E2} (hL : IsBodies (region y) L) (Ks : ℕ → B → Set E2)
    (hKs : ∀ i, IsBodies (region y) (Ks i)) (hsub : ∀ i b, Ks i b ⊆ L b) {s m : ℝ}
    (hs : ∀ i : ℕ, Phi F T y (Ks i) ≤ s + 1 / ((i : ℝ) + 1))
    (hm : ∀ i : ℕ, ∑ b, HalfPerimeter (Ks i b) ≤ m + 1 / ((i : ℝ) + 1)) :
    ∃ K, IsBodies (region y) K ∧ (∀ b, K b ⊆ L b) ∧ Phi F T y K ≤ s ∧ ∑ b, HalfPerimeter (K b) ≤ m := by
  choose K hK hnear using fun b => NodeBodies.exists_lim_body (hyperfilter ℕ) (hL b).2.1 (fun i => Ks i b) fun i =>
    ⟨(hKs i b).1, (hKs i b).2.1, (hKs i b).2.2.1, hsub i b⟩
  refine ⟨K, fun b => ⟨(hK b).1, (hK b).2.1, (hK b).2.2.1, (hK b).2.2.2.trans (hL b).2.2.2⟩,
    fun b => (hK b).2.2.2, ?_, ?_⟩
  · choose Ψ hΨ hval using fun i => exists_min F h0 hy (hKs i)
    refine (exists_adm_lim F (T := T) (K := K) hy (hyperfilter ℕ) Ψ (fun i => (hΨ i).1)
      (fun b A _ _ pos hp ε hε => ?_) (inRegion y) (s := s) fun ε hε => (eventually_inv_le hε).mono fun i hi => by
        linarith [hval i, hs i]).elim fun ψ hψ => (Phi_le F hψ.1).trans hψ.2
    have hc : 0 < Real.pi + Fintype.card A := by positivity
    filter_upwards [hnear b _ (div_pos hε hc)] with i hi
    choose q hq hd using fun a => hi.1 _ (hp a)
    have h1 := NodeBodies.I_le_of_dist hy (hΨ i).1 b pos (fun a => ⟨q a, (hKs i b).2.2.2 (hq a)⟩) hd
    have h2 := (hΨ i).2 b A (fun a => ⟨q a, (hKs i b).2.2.2 (hq a)⟩) hq
    have h3 := firstIntrinsicVolume_le_add_pi_mul_of_dist_le (hK b).2.1.isBounded (div_pos hε hc).le hi.2
    have h4 := mul_div_cancel₀ ε hc.ne'
    linarith
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hc : 0 < 1 + Fintype.card B * Real.pi := by positivity
    have hδ := div_pos hε hc
    obtain ⟨i, hi, hnear'⟩ := ((eventually_inv_le hδ).and (eventually_all.2 fun b => hnear b _ hδ)).exists
    have h1 := sum_le_sum fun b (_ : b ∈ univ) => firstIntrinsicVolume_le_add_pi_mul_of_dist_le (hKs i b).2.1.isBounded hδ.le (hnear' b).1
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h1
    have h2 := mul_div_cancel₀ ε hc.ne'
    linarith [hm i]

private theorem exists_least_bodies : ∃ K : B → Set E2, IsBodies (region y) K ∧
    Phi F T y K ≤ Phi F T y (fun _ => region y) ∧ ∀ K' : B → Set E2, IsBodies (region y) K' →
      Phi F T y K' ≤ Phi F T y (fun _ => region y) → ∑ b, HalfPerimeter (K b) ≤ ∑ b, HalfPerimeter (K' b) := by
  have hV := nonempty_of_V1_pos hy
  let D : Set ℝ := {r | ∃ K : B → Set E2, IsBodies (region y) K ∧
    Phi F T y K ≤ Phi F T y (fun _ => region y) ∧ r = ∑ b, HalfPerimeter (K b)}
  have hne : D.Nonempty := ⟨_, _, isBodies_region, le_rfl, rfl⟩
  have hbdd : BddBelow D := ⟨0, by
    rintro _ ⟨K, hK, -, rfl⟩
    exact sum_nonneg fun b _ => firstIntrinsicVolume_nonneg (hK b).2.1.isBounded⟩
  choose r hr hlt using fun i : ℕ => exists_lt_of_csInf_lt hne
    (lt_add_of_pos_right _ (Nat.one_div_pos_of_nat (n := i)))
  choose Ks hKs hΦ hsum using hr
  obtain ⟨K, hK, -, hKΦ, hKV⟩ := exists_lim_bodies F h0 hy isBodies_region Ks hKs (fun i b => (hKs i b).2.2.2)
    (fun i => (hΦ i).trans (le_add_of_nonneg_right Nat.one_div_pos_of_nat.le)) fun i => hsum i ▸ (hlt i).le
  exact ⟨K, hK, hKΦ, fun K' hK' h => hKV.trans (csInf_le hbdd ⟨K', hK', h, rfl⟩)⟩

theorem exists_minimal_bodies : ∃ K : B → Set E2, IsBodies (region y) K ∧
    Phi F T y K = Phi F T y (fun _ => region y) ∧ ∀ δ > 0, ∃ θ > 0, ∀ K' : B → Set E2,
      IsBodies (region y) K' → (∀ b, K' b ⊆ K b) → δ ≤ ∑ b, (HalfPerimeter (K b) - HalfPerimeter (K' b)) →
      Phi F T y K + θ ≤ Phi F T y K' := by
  have hV := nonempty_of_V1_pos hy
  obtain ⟨K, hK, hΦ, hleast⟩ := exists_least_bodies F h0 hy
  refine ⟨K, hK, hΦ.antisymm (Phi_anti F h0 hy hK isBodies_region fun b => (hK b).2.2.2), fun δ hδ => ?_⟩
  by_contra hcon
  push Not at hcon
  choose Ks hKs hsub hdef hlt using fun i : ℕ => hcon _ (Nat.one_div_pos_of_nat (n := i))
  obtain ⟨K', hK', -, hΦ', hV'⟩ := exists_lim_bodies F h0 hy hK Ks hKs hsub (fun i => (hlt i).le)
    (m := ∑ b, HalfPerimeter (K b) - δ) fun i => by
      have h := hdef i
      rw [sum_sub_distrib] at h
      linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := i)]
  linarith [hleast K' hK' (hΦ'.trans hΦ)]

private theorem exists_ext_shrink {K P : B → Set E2} (hK : IsBodies (region y) K) {c : B → E2} (hc : ∀ b, c b ∈ K b)
    {C τ η : ℝ} (hC : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (n : ℕ),
      ListBound F.toPFun (T.pw n) y node (c ∘ node) (n * C) 0) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hη : 0 < η)
    (hP : ∀ b, Bornology.IsBounded (P b)) (hKP : ∀ b, NodeBodies.shrink (c b) τ '' K b ⊆ P b) :
    ∃ ψ : NodeObjectPoint (region y) B (Flat.V1 y), ψ.Extends F.toPFun Subtype.val id ∧
      ψ.val T (inRegion y) ≤ (1 - τ) * Phi F T y K + τ * C ∧
      ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → region y), (∀ a, (pos a : E2) ∈ P b) →
        ψ.I b pos ≤ HalfPerimeter (P b) + η := by
  classical
  obtain ⟨ψ₀, hψ₀, hval⟩ := exists_min F h0 hy hK
  choose S hS hSK hV using fun b => exists_finset_halfPerimeter_sub_le (hK b).2.1.isBounded (hK b).1 hη
  have hmem : ∀ a : Σ b, S b, (a.2 : E2) ∈ K a.1 := fun a => hSK a.1 a.2.2
  let pos₀ : (Σ b, S b) → region y := fun a => ⟨a.2, (hK a.1).2.2.2 (hmem a)⟩
  let pos₁ : (Σ b, S b) → region y := fun a => ⟨NodeBodies.shrink (c a.1) τ a.2,
    (hK a.1).2.2.2 ((hK a.1).2.2.1 (hmem a) (hc a.1) (sub_nonneg.2 hτ1) hτ0 (sub_add_cancel 1 τ))⟩
  obtain ⟨ψ, hψ, hle, hI⟩ := exists_ext_region F h0 hy Sigma.fst pos₁ (s := (1 - τ) * Phi F T y K + τ * C)
    (r := fun b => (1 - τ) * HalfPerimeter (K b)) fun n => by
      have h := NodeBodies.listBound_convex (hψ₀.listBound F hy (NodeBodies.power_ne_zero_of_ne_zero h0 n) (inRegion y) Sigma.fst pos₀ hmem)
        (hC _ Sigma.fst n) hτ0 hτ1
      rw [ψ₀.pow, hval, mul_left_comm, mul_left_comm τ, ← mul_add] at h
      simpa only [Pi.zero_apply, mul_zero, add_zero] using! h
  refine ⟨ψ, hψ, hle, fun b A _ _ pos hp => ?_⟩
  have hne : Nonempty {a : Σ b, S b // a.1 = b} := ⟨⟨⟨b, _, (hS b).choose_spec⟩, rfl⟩⟩
  have hrange : Set.range (Subtype.val ∘ fun a : {a : Σ b, S b // a.1 = b} => pos₁ a) =
      NodeBodies.shrink (c b) τ '' S b := Set.ext fun p =>
    ⟨fun ⟨⟨⟨_, q⟩, rfl⟩, h⟩ => ⟨q, q.2, h⟩, fun ⟨q, hq, h⟩ => ⟨⟨⟨b, q, hq⟩, rfl⟩, h⟩⟩
  have htell := NodeBodies.I_le_of_subset hy hψ b (hP b) pos hp (fun a : {a : Σ b, S b // a.1 = b} => pos₁ a)
    fun a => hKP b (Set.image_mono (hSK b) (hrange.le ⟨a, rfl⟩))
  rw [hrange, NodeBodies.firstIntrinsicVolume_image_shrink (S b).finite_toSet.isBounded (hS b) _ hτ1] at htell
  nlinarith [hI b, hV b, mul_nonneg hτ0 hη.le]

private theorem Phi_le_of_shrink {K P : B → Set E2} (hK : IsBodies (region y) K) {c : B → E2} (hc : ∀ b, c b ∈ K b)
    {C τ : ℝ} (hC : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (n : ℕ),
      ListBound F.toPFun (T.pw n) y node (c ∘ node) (n * C) 0) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hP : ∀ b, Bornology.IsBounded (P b)) (hKP : ∀ b, NodeBodies.shrink (c b) τ '' K b ⊆ P b) :
    Phi F T y P ≤ (1 - τ) * Phi F T y K + τ * C := by
  choose Ψ hΨ hval hI using fun i : ℕ =>
    exists_ext_shrink F h0 hy hK hc hC hτ0 hτ1 (Nat.one_div_pos_of_nat (n := i)) hP hKP
  obtain ⟨ψ, hψ, hle⟩ := exists_adm_lim F (T := T) (K := P) hy (hyperfilter ℕ) Ψ hΨ
    (fun b A _ _ pos hp ε hε => (eventually_inv_le hε).mono fun i hi => by linarith [hI i b A pos hp])
    (inRegion y) fun ε hε => Eventually.of_forall fun i => (hval i).trans (le_add_of_nonneg_right hε.le)
  exact (Phi_le F hψ).trans hle

theorem exists_polygons {K : B → Set E2} (hK : IsBodies (region y) K) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : B → Finset E2, (∀ b, (S b).Nonempty ∧ (S b : Set E2) ⊆ K b) ∧
      Phi F T y (fun b => convexHull ℝ (S b : Set E2)) ≤ Phi F T y K + ε := by
  choose c hc hpoly using fun b => NodeBodies.exists_polygon_between (hK b).1 (hK b).2.1 (hK b).2.2.1
  obtain ⟨C, hC0, hC⟩ := NodeBodies.exists_listBound_point F.toPFun T y c
  have hCε : 0 < C + ε := by positivity
  have hτ0 : 0 < ε / (C + ε) := div_pos hε hCε
  have hτ1 : ε / (C + ε) ≤ 1 := (div_le_one hCε).2 (le_add_of_nonneg_left hC0)
  choose S hS hSK hKS using fun b => hpoly b _ hτ0 hτ1
  refine ⟨S, fun b => ⟨hS b, hSK b⟩, (Phi_le_of_shrink F h0 hy hK hc hC hτ0.le hτ1
    (fun b => isBounded_convexHull.2 (S b).finite_toSet.isBounded) hKS).trans ?_⟩
  obtain ⟨ψ, -, hval⟩ := exists_min F h0 hy hK
  have hΦ : 0 ≤ Phi F T y K := hval ▸ ψ.nonneg _ _
  have hτC := div_mul_cancel₀ ε hCε.ne'
  nlinarith [mul_nonneg hτ0.le hΦ, mul_pos hτ0 hε]
end

end AbcFoundations.Tiling
