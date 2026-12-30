import GaussianModel.Foundations.CodesAndCurves.Divisors.ApproximatingLattices

noncomputable section
namespace GaussianFoundations.Parts
open Lin.Sub Sheaf Places Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] {T T' ι κ : Type} [Finite ι] [Finite κ] {l : Filter T}

theorem exists_off {S : Set Site} (c : S.Countable) (F : L.Sheaf ι) : ∃ g, Lies Sᶜ (move g F) :=
  let ⟨_, c', h⟩ := exists_lies F; (Site.exists_disjoint c' c).imp fun g => Lies.compl (Lies.image h g)

theorem sat_box {I : ι → L.Sheaf Unit} (h : ∀ i, sat (I i) = ⊤) : sat (box I) = ⊤ := by ext; simp [h]

theorem height_inf_sub_le {B B' : L.Sheaf ι} (s : sat B = sat B') (F : L.Sheaf ι) : height (F ⊓ B) - height (F ⊓ B') ≤ len B' B := by
  rw [inf_comm F, inf_comm F]
  linarith [len_inf_right s.ge F, len_swap (B ⊓ F) (B' ⊓ F), len_nonneg (F := B ⊓ F) (G := B' ⊓ F) (by simp [s])]

variable [Places L] {I I' : T → ι → L.Sheaf Unit} {K K' : T → L.Place → ℝ} {J J' : ι → L.Place → ℝ}

theorem tendsto_box {U : T → ι → L.Place → ℝ} (h : ∀ i, Near l (I · i) (U · i)) (h' : ∀ i, Near l (I' · i) (U · i)) (F : T → L.Sheaf ι) :
    Tendsto (fun n => height (F n ⊓ box (I n)) - height (F n ⊓ box (I' n))) l (𝓝 0) := by
  have := Fintype.ofFinite ι
  have s n : sat (box (I n)) = sat (box (I' n)) := (sat_box fun i => (h i).2 n).trans (sat_box fun i => (h' i).2 n).symm
  refine Tendsto.squeeze (g := fun n => -len (box (I n)) (box (I' n))) ?_ ?_ (fun n => ?_) fun n => height_inf_sub_le (s n) _
  · simpa [box_eq_pi] using (tendsto_finsetSum .univ fun i _ => (h i).len (h' i)).neg
  · simpa [box_eq_pi] using tendsto_finsetSum .univ fun i _ => (h' i).len (h i)
  · linarith [height_inf_sub_le (s n).symm (F n)]

theorem tendsto_shift {U : T → ι → L.Place → ℝ} (b : Base l K) (h : ∀ i, Near l (I · i) (U · i)) (h' : ∀ i, Near l (I' · i) fun n => K n + U n i)
    {X : T → L.Sub ι} (x : ∀ n, Bdl (X n)) :
    Tendsto (fun n => height (sheaf (X n) ⊓ box (I' n)) - height (sheaf (X n) ⊓ box (I n)) - rk (X n) * ∫ v, K n v) l (𝓝 0) := by
  obtain ⟨B, b⟩ := b
  have (n : T) : ∃ g, Sheaf.Apart (move g (B n)) (sheaf (X n)) ∧ ∀ i, Sheaf.Apart (move g (B n)) (I n i) := by
    obtain ⟨S, c, o, o'⟩ := Site.exists_large ((eventually_lies (sheaf (X n))).and (eventually_all.2 fun i => eventually_lies (I n i)))
    exact (exists_off c (B n)).imp fun g k => ⟨(Lies.apart_compl o k).symm, fun i => (Lies.apart_compl (o' i) k).symm⟩
  choose g s s' using this
  have a n : Sheaf.Apart (move (g n) (B n)) (box (I n)) := .symm ((ApartFrom _).inter fun i => (ApartFrom _).comap (s' n i).symm)
  have t := (tendsto_box h' (fun i => (b.move g).mul (h i) (s' · i)) fun n => sheaf (X n)).add
    (bdd_le_mul_tendsto_zero (.of_forall fun n => rk_nonneg (X n)) (.of_forall fun n => rk_le_card (X n)) b.4)
  rw [add_zero] at t
  refine t.congr fun n => ?_
  rw [← smul_box (s' n), inf_comm _ (_ • _), ← smul_inf_sheaf (a n) (s n), height_smul ((a n).inf_right (s n)), inf_comm (box _),
    Hom.map_inf, sat_box fun i => (h i).2 n]
  simp [x n, b.2]; ring

structure Frame (l : Filter T) (J : ι → L.Place → ℝ) (K : T → L.Place → ℝ) (I : T → ι → L.Sheaf Unit) : Prop where
  base : Base l K
  near (i) : Near l (I · i) fun n => K n - J i

def boxDeg (K : L.Place → ℝ) (I : ι → L.Sheaf Unit) (X : L.Sub ι) : ℝ := rk X * (∫ v, K v) - height (sheaf X ⊓ box I)

theorem exists_frame (h : ∀ i, Good (J i)) : ∃ (K : ℕ → _) (I : _), Frame atTop J K I ∧ ∀ n i k, J i ≤ᵐ[volume] J k → I n i ≤ I n k := by
  classical
  have := Fintype.ofFinite ι
  have (s : Finset ι) : ∃ K : ℕ → L.Place → ℝ, Base atTop K ∧ ∀ i ∈ s, Base atTop fun n => K n - J i := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨_, ⟨_, .top⟩, by simp⟩
    | cons i s _ ih =>
      obtain ⟨K, a, b⟩ := ih
      obtain ⟨K', a', b'⟩ := h i
      exact ⟨_, a.add a', (Finset.forall_mem_cons ..).2 ⟨by simpa only [add_sub] using a.add b',
        fun k m => by simpa only [sub_add_eq_add_sub] using (b k m).add a'⟩⟩
  obtain ⟨K, a, b⟩ := this .univ
  choose I b using fun i => b i (Finset.mem_univ i)
  refine ⟨K, fun n i => I i n ⊓ Finset.inf {k | J i ≤ᵐ[volume] J k} (I · n), ⟨a, fun i => ?_⟩, fun n i k l => inf_le_right.trans
    (le_inf (Finset.inf_le (by simpa)) (Finset.inf_mono fun j m => by simp at m ⊢; exact l.trans m))⟩
  simp only [← Finset.inf_apply]
  refine Finset.inf_induction (p := fun B : ℕ → L.Sheaf Unit => Near atTop (fun n => I i n ⊓ B n) fun n => K n - J i) (by simpa using b i)
    (fun B h B' h' => by simpa [← inf_inf_distrib_left] using (h.sup_inf h').2) fun k m => ?_
  exact ((b i).sup_inf (b k)).2.congr fun n => Eventually.mono (Finset.mem_filter.1 m).2 (by simp; grind)

open Classical in
def twistDeg (J : ι → L.Place → ℝ) (X : L.Sub ι) : ℝ :=
  if h : ∃ (K : ℕ → _) (I : _), Frame atTop J K I then limUnder atTop fun n => boxDeg (h.choose n) (h.choose_spec.choose n) X else 0

namespace Frame

omit [Finite ι] in
theorem comp (h : Frame l J K I) {l' : Filter T'} {f : T' → T} (t : Tendsto f l' l) : Frame l' J (fun n => K (f n)) fun n => I (f n) :=
  ⟨h.1.elim fun _ b => ⟨_, b.comp t⟩, fun i => (h.2 i).comp t⟩

omit [Finite ι] [Finite κ] in
theorem pull (h : Frame l J K I) (e : κ → ι) : Frame l (fun k => J (e k)) K fun n k => I n (e k) := ⟨h.1, fun _ => h.2 _⟩

theorem sat (h : Frame l J K I) (n) : sat (box (I n)) = ⊤ := sat_box fun i => (h.2 i).2 n

theorem sat_inf (h : Frame l J K I) {X : L.Sub ι} (x : Bdl X) (n) : Sheaf.sat (sheaf X ⊓ box (I n)) = X := by
  rw [Hom.map_inf, h.sat]; simp [x]

theorem unique (h : Frame l J K I) (h' : Frame l J K' I') {X : T → L.Sub ι} (x : ∀ n, Bdl (X n)) :
    Tendsto (fun n => boxDeg (K n) (I n) (X n) - boxDeg (K' n) (I' n) (X n)) l (𝓝 0) := by
  choose B b using fun i => h.1.add ⟨_, h'.2 i⟩
  have t := (tendsto_shift h'.1 h.2 (I' := fun n i => B i n) (fun i => (b i).of_eq (by simp; grind)) x).sub
    (tendsto_shift h.1 h'.2 (I' := fun n i => B i n) b x)
  rw [sub_zero] at t
  exact t.congr fun n => by unfold boxDeg; ring

variable {K : ℕ → L.Place → ℝ} {I : ℕ → ι → L.Sheaf Unit} (h : Frame atTop J K I) {X : L.Sub ι}
include h

theorem cauchy : UniformCauchySeqOn (fun n => boxDeg (K n) (I n)) atTop {X | Bdl X} := fun u m => by
  obtain ⟨ε, p, k⟩ := Metric.mem_uniformity_dist.1 m
  have := (h.comp (l' := (atTop ×ˢ atTop) ×ˢ (⊤ : Filter {X : L.Sub ι // Bdl X})) tendsto_fst.fst).unique (h.comp tendsto_fst.snd) fun n => n.2.2
  exact (Metric.tendsto_nhds.1 this ε p).curry.mono fun n e X x => k (by simpa [Real.dist_eq] using e ⟨X, x⟩)

theorem tendsto (x : Bdl X) : Tendsto (fun n => boxDeg (K n) (I n) X) atTop (𝓝 (twistDeg J X)) := by
  have e : ∃ (K : ℕ → _) (I : _), Frame atTop J K I := ⟨K, I, h⟩
  have h' := e.choose_spec.choose_spec
  simpa [twistDeg, e] using (h.unique h' fun _ => x).add (h'.cauchy.cauchySeq x).tendsto_limUnder

theorem uniform {ε} (p : 0 < ε) : ∀ᶠ n in atTop, ∀ X, Bdl X → |twistDeg J X - boxDeg (K n) (I n) X| < ε :=
  Metric.tendstoUniformlyOn_iff.1 (h.cauchy.tendstoUniformlyOn_of_tendsto fun _ => h.tendsto) ε p

theorem eq (x : Bdl X) {u : ℕ → ℝ} {a} (t : Tendsto u atTop (𝓝 a)) (e : ∀ n, boxDeg (K n) (I n) X = u n) : twistDeg J X = a :=
  tendsto_nhds_unique ((h.tendsto x).congr e) t

omit [Finite ι] in
theorem off {S : Set Site} (c : S.Countable) : ∃ I, Frame atTop J K I ∧ ∀ n i, Lies Sᶜ (I n i) := by
  choose g o using fun n i => exists_off c (I n i)
  exact ⟨_, ⟨h.1, fun i => (h.2 i).move (g · i)⟩, o⟩

end Frame
end GaussianFoundations.Parts
