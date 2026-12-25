import Conjectures.RandomClusterRegular.Interpolation

/-!
# The range `q = (x - 1)(y - 1) ≥ 2`, through a ferromagnetic two-spin model

For `q ≥ 2` the random-cluster sum differs by a factor `q ^ o(|V|)` from the partition function of
a ferromagnetic Ising model with a uniform external field (`Ising`). The free energy of that model
converges on locally tree-like regular graphs: a Griffiths inequality gives the lower bound by the
tree with free boundary, the exact vertex-deletion recursion gives the upper bound, and the two
tree recursions have the same limit when the field is nonzero.
-/

set_option linter.unusedSectionVars false

open Filter SimpleGraph Finset
open scoped Classical Topology

namespace RandomClusterRegular

/-! ## The model -/

section Model

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The spin of `x` in the configuration with up set `S`. -/
def sg (S : Finset V) (x : V) : ℝ := if x ∈ S then 1 else -1

/-- The product of the spins at the two ends of an edge. -/
def chi (S : Finset V) (e : Sym2 V) : ℝ := ∏ x ∈ e.toFinset, sg S x

/-- The interaction: `K` on edges whose ends agree, `1` otherwise. -/
noncomputable def Jf (K : ℝ) (S : Finset V) (e : Sym2 V) : ℝ :=
  if chi S e = 1 then K else 1

/-- The weight of a configuration. -/
noncomputable def W (K : ℝ) (E : Finset (Sym2 V)) (h : V → ℝ) (S : Finset V) : ℝ :=
  (∏ e ∈ E, Jf K S e) * ∏ x ∈ S, h x

/-- The partition function. -/
noncomputable def Ising (K : ℝ) (E : Finset (Sym2 V)) (h : V → ℝ) : ℝ := ∑ S : Finset V, W K E h S

noncomputable def I0 (K : ℝ) (E : Finset (Sym2 V)) (h : V → ℝ) (v : V) : ℝ :=
  ∑ S ∈ (univ.erase v).powerset, W K E h S

noncomputable def I1 (K : ℝ) (E : Finset (Sym2 V)) (h : V → ℝ) (v : V) : ℝ :=
  ∑ S ∈ (univ.erase v).powerset, W K E h (insert v S)

/-- The ratio of the two spin values at `v`. -/
noncomputable def ratio (K : ℝ) (E : Finset (Sym2 V)) (h : V → ℝ) (v : V) : ℝ :=
  I1 K E h v / I0 K E h v

lemma sum_split (v : V) (F : Finset V → ℝ) :
    ∑ S : Finset V, F S = ∑ S ∈ (univ.erase v).powerset, F S
      + ∑ S ∈ (univ.erase v).powerset, F (insert v S) := by
  rw [← powerset_univ, ← sum_powerset_insert (notMem_erase v univ), insert_erase (mem_univ v)]

lemma Ising_eq (K : ℝ) (E : Finset (Sym2 V)) (h : V → ℝ) (v : V) :
    Ising K E h = I0 K E h v + I1 K E h v := sum_split v _

lemma W_nonneg {K : ℝ} (hK : 0 ≤ K) (E : Finset (Sym2 V)) {h : V → ℝ} (hh : ∀ x, 0 ≤ h x)
    (S : Finset V) : 0 ≤ W K E h S :=
  mul_nonneg (prod_nonneg fun e _ => by unfold Jf; split <;> linarith)
    (prod_nonneg fun x _ => hh x)

lemma I0_pos {K : ℝ} (hK : 0 < K) (E : Finset (Sym2 V)) {h : V → ℝ} (hh : ∀ x, 0 ≤ h x) (v : V) :
    0 < I0 K E h v := by
  refine sum_pos' (fun S _ => W_nonneg hK.le E hh S) ⟨∅, empty_mem_powerset _, ?_⟩
  unfold W
  rw [prod_empty, mul_one]
  exact prod_pos fun e _ => by unfold Jf; split <;> linarith

lemma I1_nonneg {K : ℝ} (hK : 0 ≤ K) (E : Finset (Sym2 V)) {h : V → ℝ} (hh : ∀ x, 0 ≤ h x)
    (v : V) : 0 ≤ I1 K E h v := sum_nonneg fun _ _ => W_nonneg hK E hh _

lemma ratio_nonneg {K : ℝ} (hK : 0 < K) (E : Finset (Sym2 V)) {h : V → ℝ} (hh : ∀ x, 0 ≤ h x)
    (v : V) : 0 ≤ ratio K E h v := div_nonneg (I1_nonneg hK.le E hh v) (I0_pos hK E hh v).le

lemma Ising_pos {K : ℝ} (hK : 0 < K) (E : Finset (Sym2 V)) {h : V → ℝ} (hh : ∀ x, 0 ≤ h x) :
    0 < Ising K E h := by
  refine sum_pos' (fun S _ => W_nonneg hK.le E hh S) ⟨∅, mem_univ _, ?_⟩
  unfold W
  rw [prod_empty, mul_one]
  exact prod_pos fun e _ => by unfold Jf; split <;> linarith

lemma chi_mk (S : Finset V) {a b : V} (hab : a ≠ b) : chi S s(a, b) = sg S a * sg S b := by
  unfold chi
  rw [Sym2.toFinset_mk_eq, prod_pair hab]

lemma Jf_edge (K : ℝ) (S : Finset V) {a b : V} (hab : a ≠ b) :
    Jf K S s(a, b) = if (a ∈ S ↔ b ∈ S) then K else 1 := by
  unfold Jf
  rw [chi_mk S hab]
  unfold sg
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> norm_num [ha, hb]

lemma Jf_insert_of_notMem (K : ℝ) (S : Finset V) {v : V} {e : Sym2 V} (hv : v ∉ e) :
    Jf K (insert v S) e = Jf K S e := by
  have : chi (insert v S) e = chi S e := by
    refine prod_congr rfl fun x hx => ?_
    have : x ≠ v := fun h => hv (h ▸ Sym2.mem_toFinset.1 hx)
    simp [sg, this]
  unfold Jf
  rw [this]

/-! ## Deleting a vertex -/

/-- The fields multiplied by `t` on `N`. -/
noncomputable def scale (h : V → ℝ) (N : Finset V) (t : ℝ) : V → ℝ :=
  fun x => if x ∈ N then t * h x else h x

lemma prod_scale (h : V → ℝ) (N S : Finset V) (t : ℝ) :
    ∏ x ∈ S, scale h N t x = t ^ (N ∩ S).card * ∏ x ∈ S, h x := by
  have : ∀ x ∈ S, scale h N t x = (if x ∈ N then t else 1) * h x := by
    intro x _
    unfold scale
    split <;> simp
  rw [prod_congr rfl this, prod_mul_distrib, prod_ite_mem, prod_const, inter_comm]

lemma prod_star {K : ℝ} {E : Finset (Sym2 V)} {v : V} (hloop : ∀ e ∈ E, ¬ e.IsDiag)
    (S : Finset V) :
    ∏ e ∈ E, Jf K S e = (∏ e ∈ del E v, Jf K S e) * ∏ u ∈ nbr E v, Jf K S s(v, u) := by
  rw [← prod_filter_mul_prod_filter_not E (fun e => v ∉ e)]
  congr 1
  have : E.filter (fun e => ¬ v ∉ e) = (nbr E v).image fun u => s(v, u) := by
    ext e
    simp only [mem_filter, not_not, mem_image, mem_nbr]
    constructor
    · rintro ⟨he, hv⟩
      obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.1 hv
      exact ⟨u, ⟨he, fun h => hloop _ he (Sym2.mk_isDiag_iff.2 h)⟩, rfl⟩
    · rintro ⟨u, ⟨he, _⟩, rfl⟩
      exact ⟨he, Sym2.mem_mk_left _ _⟩
  rw [this, prod_image]
  exact fun a _ b _ h => Sym2.congr_right.1 h

lemma sum_del {K : ℝ} {E : Finset (Sym2 V)} {h : V → ℝ} {v : V} (F : Finset V → ℝ) (c : ℝ)
    (hF : ∀ S ∈ (univ.erase v).powerset, F S = c * W K (del E v) h S) (hv : h v = 0) :
    ∑ S ∈ (univ.erase v).powerset, F S = c * Ising K (del E v) h := by
  rw [Ising, sum_split v, mul_add, sum_congr rfl hF, ← mul_sum]
  have : ∑ S ∈ (univ.erase v).powerset, W K (del E v) h (insert v S) = 0 := by
    refine sum_eq_zero fun S _ => ?_
    unfold W
    rw [prod_eq_zero (mem_insert_self v S) hv, mul_zero]
  rw [this, mul_zero, add_zero]

lemma I0_del {K : ℝ} (hK : 0 < K) {E : Finset (Sym2 V)} {h : V → ℝ} {v : V}
    (hloop : ∀ e ∈ E, ¬ e.IsDiag) :
    I0 K E h v = K ^ (nbr E v).card
      * Ising K (del E v) (Function.update (scale h (nbr E v) K⁻¹) v 0) := by
  refine sum_del _ _ (fun S hS => ?_) (Function.update_self _ _ _)
  rw [mem_powerset] at hS
  have hvS : v ∉ S := fun hc => (mem_erase.1 (hS hc)).1 rfl
  have h1 : ∏ x ∈ S, Function.update (scale h (nbr E v) K⁻¹) v 0 x
      = ∏ x ∈ S, scale h (nbr E v) K⁻¹ x :=
    prod_congr rfl fun x hx => Function.update_of_ne (fun c : x = v => hvS (c ▸ hx)) _ _
  have h2 : ∏ u ∈ nbr E v, Jf K S s(v, u)
      = K ^ (nbr E v).card * K⁻¹ ^ (nbr E v ∩ S).card := by
    have : ∀ u ∈ nbr E v, Jf K S s(v, u) = K * (if u ∈ S then K⁻¹ else 1) := by
      intro u hu
      rw [Jf_edge K S (mem_nbr.1 hu).2]
      by_cases huS : u ∈ S
      · simp [hvS, huS, hK.ne']
      · simp [hvS, huS]
    rw [prod_congr rfl this, prod_mul_distrib, prod_const, prod_ite_mem, prod_const]
  unfold W
  rw [prod_star hloop (v := v), h1, h2, prod_scale]
  ring

lemma I1_del {K : ℝ} {E : Finset (Sym2 V)} {h : V → ℝ} {v : V}
    (hloop : ∀ e ∈ E, ¬ e.IsDiag) :
    I1 K E h v = h v * Ising K (del E v) (Function.update (scale h (nbr E v) K) v 0) := by
  refine sum_del _ _ (fun S hS => ?_) (Function.update_self _ _ _)
  rw [mem_powerset] at hS
  have hvS : v ∉ S := fun hc => (mem_erase.1 (hS hc)).1 rfl
  have h1 : ∏ x ∈ S, Function.update (scale h (nbr E v) K) v 0 x
      = ∏ x ∈ S, scale h (nbr E v) K x :=
    prod_congr rfl fun x hx => Function.update_of_ne (fun c : x = v => hvS (c ▸ hx)) _ _
  have h2 : ∏ u ∈ nbr E v, Jf K (insert v S) s(v, u) = K ^ (nbr E v ∩ S).card := by
    have : ∀ u ∈ nbr E v, Jf K (insert v S) s(v, u) = if u ∈ S then K else 1 := by
      intro u hu
      have hne := (mem_nbr.1 hu).2
      rw [Jf_edge K _ hne]
      simp [hne.symm]
    rw [prod_congr rfl this, prod_ite_mem, prod_const]
  have h3 : ∏ e ∈ del E v, Jf K (insert v S) e = ∏ e ∈ del E v, Jf K S e :=
    prod_congr rfl fun e he => Jf_insert_of_notMem K S (mem_filter.1 he).2
  unfold W
  rw [prod_star hloop (v := v), h1, h2, h3, prod_insert hvS, prod_scale]
  ring

/-- The edge map of the tree recursion. -/
noncomputable def Gm (K t : ℝ) : ℝ := (1 + K * t) / (K + t)

/-- The exact recursion for the ratio at `v`. -/
lemma ratio_rec {K : ℝ} (hK : 0 < K) {E : Finset (Sym2 V)} {h : V → ℝ} {v : V}
    (hloop : ∀ e ∈ E, ¬ e.IsDiag) (hh : ∀ x, 0 ≤ h x) :
    ∃ g : V → V → ℝ, (∀ u x, 0 ≤ g u x) ∧
      (∀ u x, x ≠ v → (x ∈ nbr E v → x = u) → g u x = h x) ∧
      ratio K E h v = h v * ∏ u ∈ nbr E v, Gm K (ratio K (del E v) (g u) u) := by
  set N := nbr E v with hN
  have hvN : v ∉ N := fun c => (mem_nbr.1 c).2 rfl
  -- the fields when the neighbours in `T` have been switched
  set f : Finset V → V → ℝ := fun T x =>
    if x = v then 0 else if x ∈ N then (if x ∈ T then K else K⁻¹) * h x else h x with hf
  have hf0 : ∀ T x, 0 ≤ f T x := by
    intro T x
    simp only [hf]
    split_ifs
    exacts [le_rfl, mul_nonneg hK.le (hh x), mul_nonneg (inv_nonneg.2 hK.le) (hh x), hh x]
  set g : V → Finset V → V → ℝ := fun u T => Function.update (f T) u (h u) with hg
  have hg0 : ∀ u T x, 0 ≤ g u T x := by
    intro u T x
    simp only [hg, Function.update_apply]
    split
    · exact hh u
    · exact hf0 T x
  have one : ∀ (T : Finset V) (u : V), u ∈ N → u ∉ T →
      Ising K (del E v) (f (insert u T)) / K
        = Ising K (del E v) (f T) * Gm K (ratio K (del E v) (g u T) u) := by
    intro T u hu huT
    have huv : u ≠ v := fun c => hvN (c ▸ hu)
    have key : ∀ (h' : V → ℝ) (t : ℝ), h' u = t * h u → (∀ x, x ≠ u → h' x = g u T x) →
        Ising K (del E v) h' = I0 K (del E v) (g u T) u + t * I1 K (del E v) (g u T) u := by
      intro h' t h1 h2
      rw [Ising_eq K _ h' u]
      congr 1
      · refine sum_congr rfl fun S hS => ?_
        rw [mem_powerset] at hS
        unfold W
        congr 1
        exact prod_congr rfl fun x hx => h2 x (mem_erase.1 (hS hx)).1
      · rw [I1, I1, mul_sum]
        refine sum_congr rfl fun S hS => ?_
        rw [mem_powerset] at hS
        have huS : u ∉ S := fun c => (mem_erase.1 (hS c)).1 rfl
        unfold W
        rw [prod_insert huS, prod_insert huS, h1,
          prod_congr rfl (fun x hx => h2 x (mem_erase.1 (hS hx)).1),
          show g u T u = h u by simp [hg]]
        ring
    have e1 := key (f (insert u T)) K (by simp [hf, huv, hu]) (by
      intro x hx
      simp [hg, hf, hx])
    have e2 := key (f T) K⁻¹ (by simp [hf, huv, huT, hu]) (by
      intro x hx
      simp [hg, Function.update_of_ne hx])
    have h0 := I0_pos hK (del E v) (hg0 u T) u
    have h1 : I1 K (del E v) (g u T) u
        = ratio K (del E v) (g u T) u * I0 K (del E v) (g u T) u := by
      rw [ratio, div_mul_cancel₀ _ h0.ne']
    have hr := ratio_nonneg hK (del E v) (hg0 u T) u
    rw [e1, e2, h1, Gm]
    set r := ratio K (del E v) (g u T) u
    have : K + r ≠ 0 := by positivity
    have := hK.ne'
    field_simp
  have tel : ∀ T ⊆ N, ∃ T' : V → Finset V,
      Ising K (del E v) (f T) / K ^ T.card
        = Ising K (del E v) (f ∅) * ∏ u ∈ T, Gm K (ratio K (del E v) (g u (T' u)) u) := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨fun _ => ∅, by simp⟩
    | insert u T huT ih =>
      intro hsub
      obtain ⟨T', hT'⟩ := ih ((subset_insert _ _).trans hsub)
      refine ⟨Function.update T' u T, ?_⟩
      have huN := hsub (mem_insert_self _ _)
      have hprod : ∏ w ∈ T, Gm K (ratio K (del E v) (g w (Function.update T' u T w)) w)
          = ∏ w ∈ T, Gm K (ratio K (del E v) (g w (T' w)) w) :=
        prod_congr rfl fun w hw => by
          rw [Function.update_of_ne (fun c : w = u => huT (c ▸ hw))]
      rw [card_insert_of_notMem huT, prod_insert huT, Function.update_self, hprod, pow_succ,
        mul_comm (K ^ T.card), ← div_div, one T u huN huT, mul_div_right_comm, hT']
      ring
  obtain ⟨T', hT'⟩ := tel N Subset.rfl
  refine ⟨fun u => g u (T' u), fun u x => hg0 u _ x, fun u x hxv hx => ?_, ?_⟩
  · simp only [hg, Function.update_apply]
    split
    · next c => rw [c]
    · next c =>
      have hxN : x ∉ N := fun hc => c (hx hc)
      simp [hf, hxv, hxN]
  have hI1 : I1 K E h v = h v * Ising K (del E v) (f N) := by
    rw [I1_del hloop]
    congr 2
    funext x
    simp only [hf, Function.update_apply, scale, ← hN]
    by_cases hx : x = v
    · simp [hx]
    by_cases hxN : x ∈ N <;> simp [hx, hxN]
  have hI0 : I0 K E h v = K ^ N.card * Ising K (del E v) (f ∅) := by
    rw [I0_del hK hloop]
    congr 2
    funext x
    simp only [hf, Function.update_apply, scale, ← hN, notMem_empty, ite_false]
  have hpos : 0 < Ising K (del E v) (f ∅) := Ising_pos hK _ (hf0 ∅)
  have hKn : (0 : ℝ) < K ^ N.card := pow_pos hK _
  rw [ratio, hI1, hI0]
  rw [div_eq_iff hKn.ne'] at hT'
  rw [hT', div_eq_iff (mul_pos hKn hpos).ne']
  ring

end Model

/-! ## Locality -/

section Local

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The ratio at `u` depends only on the edges and fields of the connected component of `u`. -/
lemma ratio_local {K : ℝ} (hK : 0 < K) {E : Finset (Sym2 V)} (hloop : ∀ e ∈ E, ¬ e.IsDiag)
    {h h' : V → ℝ} (hh : ∀ x, 0 ≤ h x) (hh' : ∀ x, 0 ≤ h' x) {u : V}
    (hag : ∀ x, (gr E).Reachable u x → h x = h' x) : ratio K E h u = ratio K E h' u := by
  set C := comp E u with hC
  -- the weight splits over the component and its complement
  have split : ∀ (g : V → ℝ) (A B : Finset V), A ⊆ C → Disjoint B C →
      W K E g (A ∪ B) * W K E h' ∅ = W K E g A * W K E g B := by
    intro g A B hA hB
    have hAB : Disjoint A B := Finset.disjoint_left.2 fun x hx hx' =>
      Finset.disjoint_left.1 hB hx' (hA hx)
    have key : ∀ e ∈ E, Jf K (A ∪ B) e * Jf K ∅ e = Jf K A e * Jf K B e := by
      intro e he
      induction e using Sym2.ind with | _ a b =>
      have hab : a ≠ b := fun c => hloop _ he (Sym2.mk_isDiag_iff.2 c)
      have adj : (gr E).Adj a b := (fromEdgeSet_adj _).2 ⟨mem_coe.2 he, hab⟩
      have inC : a ∈ C ↔ b ∈ C := by
        rw [hC, mem_comp, mem_comp]
        exact ⟨fun h => h.trans adj.reachable, fun h => h.trans adj.symm.reachable⟩
      rw [Jf_edge K _ hab, Jf_edge K _ hab, Jf_edge K _ hab, Jf_edge K _ hab]
      simp only [notMem_empty, ite_true]
      by_cases haC : a ∈ C
      · have hbC := inC.1 haC
        have na : a ∉ B := fun c => Finset.disjoint_left.1 hB c haC
        have nb : b ∉ B := fun c => Finset.disjoint_left.1 hB c hbC
        simp [mem_union, na, nb]
      · have hbC := mt inC.2 haC
        have na : a ∉ A := fun c => haC (hA c)
        have nb : b ∉ A := fun c => hbC (hA c)
        simp [mem_union, na, nb, mul_comm]
    have he : (∏ e ∈ E, Jf K (A ∪ B) e) * (∏ e ∈ E, Jf K ∅ e)
        = (∏ e ∈ E, Jf K A e) * ∏ e ∈ E, Jf K B e := by
      rw [← prod_mul_distrib, ← prod_mul_distrib, prod_congr rfl key]
    unfold W
    rw [prod_union hAB, prod_empty, mul_one]
    linear_combination (∏ x ∈ A, g x) * (∏ x ∈ B, g x) * he
  have W0 : ∀ g : V → ℝ, W K E g ∅ = W K E h' ∅ := by
    intro g
    unfold W
    rw [prod_empty, prod_empty]
  have W0pos : 0 < W K E h' ∅ := by
    unfold W
    rw [prod_empty, mul_one]
    exact prod_pos fun e _ => by unfold Jf; split <;> linarith
  -- factorisation of the two halves
  set O := univ \ C with hO
  set Out := fun g : V → ℝ => ∑ B ∈ O.powerset, W K E g B with hOut
  set In1 := fun g : V → ℝ => ∑ A ∈ (C.erase u).powerset, W K E g (insert u A) with hIn1
  set In0 := fun g : V → ℝ => ∑ A ∈ (C.erase u).powerset, W K E g A with hIn0
  have huC : u ∈ C := self_mem_comp _ _
  have hun : univ.erase u = C.erase u ∪ O := by
    ext x
    simp only [hO, mem_erase, mem_univ, and_true, mem_union, Finset.mem_sdiff, true_and]
    constructor
    · intro hx
      by_cases hxC : x ∈ C
      · exact Or.inl ⟨hx, hxC⟩
      · exact Or.inr hxC
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · exact fun c => hx (c ▸ huC)
  have hdis : Disjoint (C.erase u) O := Finset.disjoint_left.2 fun x hx hx' =>
    (Finset.mem_sdiff.1 hx').2 (mem_erase.1 hx).2
  have hOd : ∀ B ∈ O.powerset, Disjoint B C := fun B hB =>
    Finset.disjoint_left.2 fun x hx hx' => (Finset.mem_sdiff.1 (mem_powerset.1 hB hx)).2 hx'
  have e0 : ∀ g : V → ℝ, I0 K E g u * W K E h' ∅ = In0 g * Out g := by
    intro g
    rw [I0, hun, sum_powerset_union' hdis, sum_mul]
    simp only [hIn0, hOut]
    rw [sum_mul_sum]
    refine sum_congr rfl fun A hA => ?_
    rw [sum_mul]
    refine sum_congr rfl fun B hB => ?_
    exact split g A B ((mem_powerset.1 hA).trans (erase_subset _ _)) (hOd B hB)
  have e1 : ∀ g : V → ℝ, I1 K E g u * W K E h' ∅ = In1 g * Out g := by
    intro g
    rw [I1, hun, sum_powerset_union' hdis, sum_mul]
    simp only [hIn1, hOut]
    rw [sum_mul_sum]
    refine sum_congr rfl fun A hA => ?_
    rw [sum_mul]
    refine sum_congr rfl fun B hB => ?_
    rw [← insert_union]
    exact split g (insert u A) B
      (insert_subset huC ((mem_powerset.1 hA).trans (erase_subset _ _))) (hOd B hB)
  have same : ∀ A ⊆ C, W K E h A = W K E h' A := by
    intro A hA
    unfold W
    rw [prod_congr rfl fun x hx => hag x (mem_comp.1 (hA hx))]
  have s1 : In1 h = In1 h' := sum_congr rfl fun A hA =>
    same _ (insert_subset huC ((mem_powerset.1 hA).trans (erase_subset _ _)))
  have s0 : In0 h = In0 h' := sum_congr rfl fun A hA =>
    same _ ((mem_powerset.1 hA).trans (erase_subset _ _))
  have Opos : ∀ g : V → ℝ, (∀ x, 0 ≤ g x) → 0 < Out g := by
    intro g hg
    refine sum_pos' (fun B _ => W_nonneg hK.le E hg B) ⟨∅, empty_mem_powerset _, ?_⟩
    rw [W0]
    exact W0pos
  have form : ∀ g : V → ℝ, (∀ x, 0 ≤ g x) → ratio K E g u = In1 g / In0 g := by
    intro g hg
    rw [ratio, ← mul_div_mul_right (I1 K E g u) (I0 K E g u) W0pos.ne', e1, e0,
      mul_div_mul_right _ _ (Opos g hg).ne']
  rw [form h hh, form h' hh', s1, s0]

end Local

/-! ## Griffiths' inequality -/

section GKS

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The product of the spins over `A`. -/
def pr (A S : Finset V) : ℝ := ∏ x ∈ A, sg S x

lemma sum_spin_nonneg (m : V → ℕ) : 0 ≤ ∑ S : Finset V, ∏ x, sg S x ^ m x := by
  have : ∑ S : Finset V, ∏ x, sg S x ^ m x = ∏ x : V, ((1 : ℝ) ^ m x + (-1) ^ m x) := by
    rw [prod_add, powerset_univ]
    refine sum_congr rfl fun S _ => ?_
    rw [← prod_sdiff (subset_univ S), mul_comm]
    congr 1
    · exact prod_congr rfl fun x hx => by rw [sg, ite_eq_left hx]
    · exact prod_congr rfl fun x hx => by rw [sg, ite_eq_right (Finset.mem_sdiff.1 hx).2]
  rw [this]
  refine prod_nonneg fun x _ => ?_
  rw [one_pow]
  rcases neg_one_pow_eq_or ℝ (m x) with h | h <;> rw [h] <;> norm_num

/-- First Griffiths inequality for products of ferromagnetic factors. -/
lemma gks1 {ι : Type*} [DecidableEq ι] (I : Finset ι) (s : ι → Finset V) (a b : ι → ℝ)
    (ha : ∀ i ∈ I, 0 ≤ a i) (hb : ∀ i ∈ I, 0 ≤ b i) (m : V → ℕ) :
    0 ≤ ∑ S : Finset V, (∏ x, sg S x ^ m x) * ∏ i ∈ I, (a i + b i * pr (s i) S) := by
  induction I using Finset.induction_on generalizing m with
  | empty => simpa using sum_spin_nonneg m
  | insert i I hi ih =>
    have ih' := ih (fun j hj => ha j (mem_insert_of_mem hj))
      (fun j hj => hb j (mem_insert_of_mem hj))
    have shift : ∀ S : Finset V, (∏ x, sg S x ^ m x) * pr (s i) S
        = ∏ x, sg S x ^ (m x + if x ∈ s i then 1 else 0) := by
      intro S
      simp only [pow_add, prod_mul_distrib]
      congr 1
      rw [pr]
      have : ∀ x, sg S x ^ (if x ∈ s i then 1 else 0) = if x ∈ s i then sg S x else 1 := by
        intro x
        split <;> simp
      simp only [this]
      rw [prod_ite_mem, univ_inter]
    have e : ∑ S : Finset V, (∏ x, sg S x ^ m x) * ∏ j ∈ insert i I, (a j + b j * pr (s j) S)
        = a i * ∑ S : Finset V, (∏ x, sg S x ^ m x) * ∏ j ∈ I, (a j + b j * pr (s j) S)
          + b i * ∑ S : Finset V, (∏ x, sg S x ^ (m x + if x ∈ s i then 1 else 0))
              * ∏ j ∈ I, (a j + b j * pr (s j) S) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun S _ => ?_
      rw [prod_insert hi, ← shift]
      ring
    rw [e]
    exact add_nonneg (mul_nonneg (ha i (mem_insert_self _ _)) (ih' _))
      (mul_nonneg (hb i (mem_insert_self _ _)) (ih' _))

lemma sg_symmDiff (S D : Finset V) (x : V) : sg (symmDiff S D) x = sg S x * sg D x * (-1) := by
  unfold sg
  by_cases hS : x ∈ S <;> by_cases hD : x ∈ D <;> simp [mem_symmDiff, hS, hD]

lemma pr_symmDiff (A S D : Finset V) :
    pr A (symmDiff S D) = pr A S * ∏ x ∈ A, (sg D x * (-1)) := by
  unfold pr
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun x _ => by rw [sg_symmDiff, mul_assoc]

lemma sg_sq (S : Finset V) (x : V) : sg S x * sg S x = 1 := by
  unfold sg
  split <;> norm_num

lemma pr_sq (A S : Finset V) : pr A S * pr A S = 1 := by
  unfold pr
  rw [← prod_mul_distrib]
  exact prod_eq_one fun x _ => sg_sq S x

lemma sum_symmDiff (F : Finset V → Finset V → ℝ) :
    ∑ S : Finset V, ∑ T : Finset V, F S T = ∑ D : Finset V, ∑ S : Finset V, F S (symmDiff S D) := by
  rw [sum_comm (f := fun D S => F S (symmDiff S D))]
  refine sum_congr rfl fun S _ => ?_
  have inv : ∀ T : Finset V, symmDiff S (symmDiff S T) = T := fun T => symmDiff_symmDiff_cancel_left _ _
  exact sum_nbij' (fun T => symmDiff S T) (fun D => symmDiff S D) (fun _ _ => mem_univ _)
    (fun _ _ => mem_univ _) (fun T _ => inv T) (fun D _ => inv D) (fun T _ => by rw [inv])

/-- Second Griffiths inequality, with `0 ≤ b i ≤ a i`. -/
lemma gks2 {ι : Type*} [DecidableEq ι] (I : Finset ι) (s : ι → Finset V) (a b : ι → ℝ)
    (hb : ∀ i ∈ I, 0 ≤ b i) (hab : ∀ i ∈ I, b i ≤ a i) (A B : Finset V) :
    (∑ S : Finset V, pr A S * ∏ i ∈ I, (a i + b i * pr (s i) S))
        * (∑ S : Finset V, pr B S * ∏ i ∈ I, (a i + b i * pr (s i) S))
      ≤ (∑ S : Finset V, pr A S * pr B S * ∏ i ∈ I, (a i + b i * pr (s i) S))
        * ∑ S : Finset V, ∏ i ∈ I, (a i + b i * pr (s i) S) := by
  set w := fun S : Finset V => ∏ i ∈ I, (a i + b i * pr (s i) S) with hw
  rw [← sub_nonneg, sum_mul_sum, sum_mul_sum]
  simp only [← sum_sub_distrib]
  rw [sum_symmDiff]
  refine sum_nonneg fun D _ => ?_
  set ε := fun C : Finset V => ∏ x ∈ C, (sg D x * (-1)) with hε
  have hε1 : ∀ C : Finset V, ε C = 1 ∨ ε C = -1 := by
    intro C
    refine mul_self_eq_one_iff.1 ?_
    simp only [hε]
    rw [← prod_mul_distrib]
    refine prod_eq_one fun x _ => ?_
    have := sg_sq D x
    linear_combination this
  -- the product of the two weights is again ferromagnetic
  set a' := fun i => if ε (s i) = 1 then a i ^ 2 + b i ^ 2 else a i ^ 2 - b i ^ 2 with ha'
  set b' := fun i => if ε (s i) = 1 then 2 * a i * b i else 0 with hb'
  have ww : ∀ S, w S * w (symmDiff S D) = ∏ i ∈ I, (a' i + b' i * pr (s i) S) := by
    intro S
    simp only [hw]
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have h2 := pr_sq (s i) S
    rw [pr_symmDiff]
    change _ * (a i + b i * (pr (s i) S * ε (s i))) = _
    simp only [ha', hb']
    rcases hε1 (s i) with h | h
    · rw [h, ite_eq_left rfl, ite_eq_left rfl]
      linear_combination (b i) ^ 2 * h2
    · have hne : ¬ (-1 : ℝ) = 1 := by norm_num
      rw [h, ite_eq_right hne, ite_eq_right hne]
      linear_combination -(b i) ^ 2 * h2
  have term : ∀ S, pr A S * pr B S * w S * w (symmDiff S D)
        - pr A S * w S * (pr B (symmDiff S D) * w (symmDiff S D))
      = (1 - ε B) * ((∏ x, sg S x ^ ((if x ∈ A then 1 else 0) + if x ∈ B then 1 else 0))
          * ∏ i ∈ I, (a' i + b' i * pr (s i) S)) := by
    intro S
    have hprod : ∏ x, sg S x ^ ((if x ∈ A then 1 else 0) + if x ∈ B then 1 else 0)
        = pr A S * pr B S := by
      have : ∀ (C : Finset V), ∏ x, sg S x ^ (if x ∈ C then 1 else 0) = pr C S := by
        intro C
        have : ∀ x, sg S x ^ (if x ∈ C then 1 else 0) = if x ∈ C then sg S x else 1 := by
          intro x
          split <;> simp
        simp only [this]
        rw [prod_ite_mem, univ_inter, pr]
      simp only [pow_add, prod_mul_distrib, this]
    rw [hprod, ← ww, pr_symmDiff B]
    change _ - pr A S * w S * (pr B S * ε B * _) = _
    ring
  rw [sum_congr rfl fun S _ => term S, ← mul_sum]
  refine mul_nonneg ?_ (gks1 I s a' b' (fun i hi => ?_) (fun i hi => ?_) _)
  · rcases hε1 B with h | h <;> rw [h] <;> norm_num
  · simp only [ha']
    split
    · positivity
    · have := pow_le_pow_left₀ (hb i hi) (hab i hi) 2
      linarith
  · simp only [hb']
    split
    · exact mul_nonneg (mul_nonneg zero_le_two ((hb i hi).trans (hab i hi))) (hb i hi)
    · exact le_rfl

/-- Adding an edge increases the ratio when all fields are at least `1`. -/
lemma ratio_insert {K : ℝ} (hK : 1 ≤ K) {E : Finset (Sym2 V)} (hloop : ∀ e ∈ E, ¬ e.IsDiag)
    {h : V → ℝ} (hh : ∀ x, 1 ≤ h x) (v : V) {e : Sym2 V} (he : ¬ e.IsDiag) (heE : e ∉ E) :
    ratio K E h v ≤ ratio K (insert e E) h v := by
  have K0 : 0 < K := by linarith
  have h0 : ∀ x, 0 ≤ h x := fun x => zero_le_one.trans (hh x)
  set α := (K + 1) / 2 with hα
  set β := (K - 1) / 2 with hβ
  have β0 : 0 ≤ β := by rw [hβ]; linarith
  have J : ∀ (f : Sym2 V), ¬ f.IsDiag → ∀ S : Finset V, Jf K S f = α + β * pr f.toFinset S := by
    intro f hf S
    induction f using Sym2.ind with | _ a b =>
    have hab : a ≠ b := fun c => hf (Sym2.mk_isDiag_iff.2 c)
    have : pr s(a, b).toFinset S = chi S s(a, b) := rfl
    rw [this, Jf_edge K S hab, chi_mk S hab, hα, hβ]
    unfold sg
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha, hb] <;> ring
  -- all factors of the weight
  set I : Finset (Sym2 V ⊕ V) := E.disjSum univ with hI
  set sI : Sym2 V ⊕ V → Finset V := Sum.elim (fun f => f.toFinset) (fun x => {x}) with hsI
  set aI : Sym2 V ⊕ V → ℝ := Sum.elim (fun _ => α) (fun x => (h x + 1) / 2) with haI
  set bI : Sym2 V ⊕ V → ℝ := Sum.elim (fun _ => β) (fun x => (h x - 1) / 2) with hbI
  have hW : ∀ S : Finset V, W K E h S = ∏ i ∈ I, (aI i + bI i * pr (sI i) S) := by
    intro S
    rw [hI, prod_disjSum]
    unfold W
    congr 1
    · exact prod_congr rfl fun f hf => J f (hloop f hf) S
    · have : ∀ x, aI (Sum.inr x) + bI (Sum.inr x) * pr (sI (Sum.inr x)) S
          = if x ∈ S then h x else 1 := by
        intro x
        simp only [haI, hbI, hsI, Sum.elim_inr, pr, prod_singleton, sg]
        split <;> ring
      simp only [this]
      rw [prod_ite_mem, univ_inter]
  have bI0 : ∀ i ∈ I, 0 ≤ bI i := by
    rintro (f | x) _
    · exact β0
    · simp only [hbI, Sum.elim_inr]
      linarith [hh x]
  have abI : ∀ i ∈ I, bI i ≤ aI i := by
    rintro (f | x) _
    · simp only [haI, hbI, Sum.elim_inl, hα, hβ]; linarith
    · simp only [haI, hbI, Sum.elim_inr]; linarith
  have g := gks2 I sI aI bI bI0 abI {v} e.toFinset
  simp only [← hW] at g
  simp only [pr, prod_singleton] at g
  change (∑ S, sg S v * W K E h S) * (∑ S, pr e.toFinset S * W K E h S)
    ≤ (∑ S, sg S v * pr e.toFinset S * W K E h S) * ∑ S, W K E h S at g
  set χ := fun S : Finset V => pr e.toFinset S with hχ
  have new : ∀ S, W K (insert e E) h S = α * W K E h S + β * (χ S * W K E h S) := by
    intro S
    unfold W
    rw [prod_insert heE, J e he]
    simp only [hχ]
    ring
  set P := ∑ S, W K E h S with hP
  set M := ∑ S, sg S v * W K E h S with hM
  set X := ∑ S, χ S * W K E h S with hX
  set Y := ∑ S, sg S v * χ S * W K E h S with hY
  have P' : Ising K (insert e E) h = α * P + β * X := by
    rw [Ising, sum_congr rfl fun S _ => new S, sum_add_distrib, ← mul_sum, ← mul_sum]
  have M' : ∑ S, sg S v * W K (insert e E) h S = α * M + β * Y := by
    rw [hM, hY, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun S _ => ?_
    rw [new]
    ring
  -- the ratio in terms of magnetisation and partition function
  have form : ∀ F : Finset (Sym2 V), ∑ S, sg S v * W K F h S = I1 K F h v - I0 K F h v := by
    intro F
    rw [sum_split v, I0, I1, sub_eq_neg_add, ← sum_neg_distrib]
    congr 1
    · refine sum_congr rfl fun S hS => ?_
      have : v ∉ S := fun c => (mem_erase.1 (mem_powerset.1 hS c)).1 rfl
      rw [sg, ite_eq_right this, neg_one_mul]
    · refine sum_congr rfl fun S _ => ?_
      rw [sg, ite_eq_left (mem_insert_self _ _), one_mul]
  have i0 := I0_pos K0 E h0 v
  have i0' := I0_pos K0 (insert e E) h0 v
  have hPI : P = I0 K E h v + I1 K E h v := Ising_eq K E h v
  have hPI' : α * P + β * X = I0 K (insert e E) h v + I1 K (insert e E) h v :=
    P' ▸ Ising_eq K _ h v
  have hMI : M = I1 K E h v - I0 K E h v := form E
  have hMI' : α * M + β * Y = I1 K (insert e E) h v - I0 K (insert e E) h v := by
    rw [← M']; exact form _
  have key : M * (α * P + β * X) ≤ (α * M + β * Y) * P := by
    have := mul_le_mul_of_nonneg_left g β0
    linear_combination this
  rw [hMI', hPI', hMI, hPI] at key
  unfold ratio
  rw [div_le_div_iff₀ i0 i0']
  linear_combination key / 2

lemma ratio_mono_edges {K : ℝ} (hK : 1 ≤ K) {E F : Finset (Sym2 V)} (hEF : E ⊆ F)
    (hloop : ∀ e ∈ F, ¬ e.IsDiag) {h : V → ℝ} (hh : ∀ x, 1 ≤ h x) (v : V) :
    ratio K E h v ≤ ratio K F h v := by
  have : ∀ D : Finset (Sym2 V), Disjoint E D → D ⊆ F → ratio K E h v ≤ ratio K (E ∪ D) h v := by
    intro D
    induction D using Finset.induction_on with
    | empty => simp
    | insert e D heD ih =>
      intro hd hsub
      rw [disjoint_insert_right] at hd
      refine (ih hd.2 ((subset_insert _ _).trans hsub)).trans ?_
      rw [union_insert]
      refine ratio_insert hK (fun f hf => ?_) hh v (hloop _ (hsub (mem_insert_self _ _)))
        (fun c => (mem_union.1 c).elim hd.1 heD)
      rcases mem_union.1 hf with hf | hf
      · exact hloop f (hEF hf)
      · exact hloop f (hsub (mem_insert_of_mem hf))
  have h1 := this (F \ E) disjoint_sdiff sdiff_subset
  rwa [union_sdiff_of_subset hEF] at h1

lemma ratio_empty (K : ℝ) (hK : 0 < K) (h : V → ℝ) (hh : ∀ x, 0 ≤ h x) (v : V) :
    ratio K ∅ h v = h v := by
  have : I1 K ∅ h v = h v * I0 K ∅ h v := by
    rw [I0, I1, mul_sum]
    refine sum_congr rfl fun S hS => ?_
    have : v ∉ S := fun c => (mem_erase.1 (mem_powerset.1 hS c)).1 rfl
    unfold W
    rw [prod_empty, prod_empty, one_mul, one_mul, prod_insert this]
  rw [ratio, this, mul_div_assoc, div_self (I0_pos hK ∅ hh v).ne', mul_one]

end GKS

/-! ## Tree bounds for the ratio -/

section Tree

variable {V : Type} [Fintype V] [DecidableEq V] {K lam : ℝ} {d : ℕ}

lemma Gm_le {t : ℝ} (hK : 1 ≤ K) (t0 : 0 ≤ t) : Gm K t ≤ K := by
  rw [Gm, div_le_iff₀ (by linarith)]
  nlinarith

lemma Gm_mono {s t : ℝ} (hK : 1 ≤ K) (s0 : 0 ≤ s) (h : s ≤ t) : Gm K s ≤ Gm K t := by
  have t0 : 0 ≤ t := s0.trans h
  rw [Gm, Gm, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.2 h) (show 0 ≤ K * K - 1 by nlinarith)]

lemma Gm_nonneg {t : ℝ} (hK : 1 ≤ K) (t0 : 0 ≤ t) : 0 ≤ Gm K t :=
  div_nonneg (add_nonneg zero_le_one (mul_nonneg (by linarith) t0)) (by linarith)

lemma one_le_Gm {t : ℝ} (hK : 1 ≤ K) (t1 : 1 ≤ t) : 1 ≤ Gm K t := by
  rw [Gm, le_div_iff₀ (by linarith), one_mul]
  nlinarith [mul_nonneg (sub_nonneg.2 hK) (sub_nonneg.2 t1)]

/-- The tree iteration of the edge map, started at `x0`. -/
noncomputable def itG (K lam : ℝ) (d : ℕ) (x0 : ℝ) : ℕ → ℝ
  | 0 => x0
  | R + 1 => Gm K (lam * itG K lam d x0 R ^ (d - 1))

lemma itG_nonneg (hK : 1 ≤ K) (hl : 0 ≤ lam) {x0 : ℝ} (h0 : 0 ≤ x0) (R : ℕ) :
    0 ≤ itG K lam d x0 R := by
  induction R with
  | zero => exact h0
  | succ R ih => exact Gm_nonneg hK (mul_nonneg hl (pow_nonneg ih _))

lemma Good.anti {G : SimpleGraph V} {d' k R R' : ℕ} {E : Finset (Sym2 V)} {U : Finset V} {v : V}
    (h : Good G d' E U v k R) (hR : R' ≤ R) : Good G d' E U v k R' :=
  ⟨h.sub, h.within, h.mem, h.deg_root, fun w hw q hq => h.deg w hw q (hq.trans hR),
    fun w q hq c hc => by
      have := h.cyc w q (hq.trans hR) c hc
      omega⟩

lemma loopless {G : SimpleGraph V} {E : Finset (Sym2 V)} (h : ∀ e ∈ E, e ∈ G.edgeSet) :
    ∀ e ∈ E, ¬ e.IsDiag := fun e he => G.not_isDiag_of_mem_edgeSet (h e he)

/-- Upper bound: the value of the tree with the largest boundary condition. -/
lemma ratio_upper {G : SimpleGraph V} (hK : 1 ≤ K) (hl : 0 ≤ lam) (R : ℕ) :
    ∀ (E : Finset (Sym2 V)) (U M : Finset V) (v : V) (k : ℕ) (h : V → ℝ),
      Good G d E U v k R → Far E M v (R + 1) → (∀ x, 0 ≤ h x) → (∀ x ∉ M, h x = lam) →
        ratio K E h v ≤ lam * itG K lam d K R ^ k := by
  have K0 : 0 < K := by linarith
  induction R with
  | zero =>
    intro E U M v k h hG hM hh hlam
    have hloop := loopless hG.sub
    have hv : h v = lam := hlam v fun c => by
      have := hM v c Walk.nil
      simp at this
    obtain ⟨g, g0, _, e⟩ := ratio_rec K0 hloop hh (v := v)
    rw [e, hv, itG, ← hG.deg_root, ← prod_const]
    refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun u _ => ?_) fun u _ => ?_) hl
    · exact Gm_nonneg hK (ratio_nonneg K0 _ (g0 u) _)
    · exact Gm_le hK (ratio_nonneg K0 _ (g0 u) _)
  | succ R ih =>
    intro E U M v k h hG hM hh hlam
    have hloop := loopless hG.sub
    have hv : h v = lam := hlam v fun c => by
      have := hM v c Walk.nil
      simp at this
    obtain ⟨g, g0, gag, e⟩ := ratio_rec K0 hloop hh (v := v)
    rw [e, hv, ← hG.deg_root, ← prod_const]
    refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun u _ => ?_) fun u hu => ?_) hl
    · exact Gm_nonneg hK (ratio_nonneg K0 _ (g0 u) _)
    have hGu := (Good.step (M := ∅) hG (fun m hm => absurd hm (notMem_empty m)) hu).1
    have hav := nbr_adj hu
    have huv : u ≠ v := hav.ne'
    have far : Far (del E v) (M ∪ (nbr E v).erase u) u (R + 1) := by
      intro m hm q
      rcases mem_union.1 hm with hm | hm
      · have := hM m hm (Walk.cons hav (q.mapLe (del_le E v)))
        rw [Walk.length_cons, Walk.length_map] at this
        omega
      · obtain ⟨hmu, hm⟩ := mem_erase.1 hm
        exact sep_nbr hG hu hm hmu.symm q
    have hg : ∀ x ∉ (M ∪ (nbr E v).erase u) ∪ {v}, g u x = lam := by
      intro x hx
      simp only [mem_union, mem_erase, mem_singleton, not_or, not_and] at hx
      rw [gag u x hx.2 (fun hxN => by_contra fun c => hx.1.2 c hxN)]
      exact hlam x hx.1.1
    have far' : Far (del E v) ((M ∪ (nbr E v).erase u) ∪ {v}) u (R + 1) := by
      intro m hm q
      rcases mem_union.1 hm with hm | hm
      · exact far m hm q
      · rw [mem_singleton] at hm
        subst hm
        have : ∀ e ∈ del E m, m ∉ e := fun e he => (mem_filter.1 he).2
        exact absurd (not_reach_iso this q.reverse.reachable) huv
    have := ih (del E v) (U.erase v) _ u (d - 1) (g u) hGu far' (g0 u) hg
    exact Gm_mono hK (ratio_nonneg K0 _ (g0 u) _) this

/-- The edges within distance `R` of `v`. -/
noncomputable def ballE (E : Finset (Sym2 V)) (v : V) (R : ℕ) : Finset (Sym2 V) :=
  E.filter fun e => ∃ x ∈ e, ∃ q : (gr E).Walk v x, q.length < R

lemma ballE_subset (E : Finset (Sym2 V)) (v : V) (R : ℕ) : ballE E v R ⊆ E := filter_subset _ _

lemma walk_del {E : Finset (Sym2 V)} {v a b : V} (q : (gr E).Walk a b) (h : v ∉ q.support) :
    ∃ q' : (gr (del E v)).Walk a b, q'.length = q.length := by
  induction q with
  | nil => exact ⟨Walk.nil, rfl⟩
  | @cons a c b hadj q ih =>
    rw [Walk.support_cons, List.mem_cons, not_or] at h
    obtain ⟨q', hq'⟩ := ih h.2
    have hc : c ≠ v := fun e => h.2 (e ▸ q.start_mem_support)
    exact ⟨Walk.cons (del_adj.2 ⟨hadj, Ne.symm h.1, hc⟩) q', by simp [hq']⟩

/-- Lower bound: the value of the tree with free boundary. -/
lemma ratio_lower {G : SimpleGraph V} (hK : 1 ≤ K) (hl : 1 ≤ lam) (R : ℕ) :
    ∀ (E : Finset (Sym2 V)) (U : Finset V) (v : V) (k : ℕ), Good G d E U v k (2 * R) →
      lam * itG K lam d 1 R ^ k ≤ ratio K (ballE E v R) (fun _ => lam) v := by
  have K0 : 0 < K := by linarith
  have l0 : 0 ≤ lam := by linarith
  induction R with
  | zero =>
    intro E U v k hG
    have : ballE E v 0 = ∅ := filter_eq_empty_iff.2 fun e _ ⟨_, _, _, h⟩ => by omega
    rw [this, ratio_empty K K0 _ (fun _ => l0), itG, one_pow, mul_one]
  | succ R ih =>
    intro E U v k hG
    set B := ballE E v (R + 1) with hB
    have hBE : B ⊆ E := filter_subset _ _
    have hloop := loopless hG.sub
    have hBloop : ∀ e ∈ B, ¬ e.IsDiag := fun e he => hloop e (hBE he)
    have hN : nbr B v = nbr E v := by
      ext u
      rw [mem_nbr, mem_nbr]
      refine and_congr_left fun _ => ⟨fun h => hBE h, fun h => ?_⟩
      exact mem_filter.2 ⟨h, v, Sym2.mem_mk_left _ _, Walk.nil, by simp⟩
    obtain ⟨g, g0, gag, e⟩ := ratio_rec K0 hBloop (v := v) (h := fun _ => lam) (fun _ => l0)
    rw [e, hN, ← hG.deg_root, ← prod_const]
    have gnn : ∀ _u : V, 0 ≤ lam * itG K lam d 1 R ^ (d - 1) := fun _ =>
      mul_nonneg l0 (pow_nonneg (itG_nonneg hK l0 zero_le_one _) _)
    refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun u _ => ?_) fun u hu => ?_) l0
    · exact itG_nonneg hK l0 zero_le_one _
    refine Gm_mono hK (gnn u) ?_
    have hGu := (Good.step (M := ∅) (R := 2 * R + 1) hG
      (fun m hm => absurd hm (notMem_empty m)) hu).1
    have hav := nbr_adj hu
    have huv : u ≠ v := hav.ne'
    -- the branch at a neighbour
    set Br : V → V → Prop := fun u x => ∃ q : (gr (del E v)).Walk u x, q.length ≤ R with hBr
    have inBr : ∀ z, z ≠ v → (∃ q : (gr E).Walk v z, q.length ≤ R) →
        ∃ u' ∈ nbr E v, ∃ q : (gr (del E v)).Walk u' z, q.length + 1 ≤ R := by
      rintro z hz ⟨q, hq⟩
      have hp := q.bypass_isPath
      have hl' := q.length_bypass_le_length
      revert hp hl'
      generalize q.bypass = p
      intro hp hl'
      cases p with
      | nil => exact absurd rfl hz
      | @cons _ c _ hadj s =>
        rw [Walk.cons_isPath_iff] at hp
        rw [Walk.length_cons] at hl'
        obtain ⟨s', hs'⟩ := walk_del s hp.2
        refine ⟨c, mem_filter.2 ⟨mem_univ _, hadj⟩, s', by omega⟩
    have uniq : ∀ u1 ∈ nbr E v, ∀ u2 ∈ nbr E v, ∀ x, Br u1 x → Br u2 x → u1 = u2 := by
      intro u1 h1 u2 h2 x ⟨q1, l1⟩ ⟨q2, l2⟩
      by_contra hne
      have := sep_nbr hG h1 h2 hne (q1.append q2.reverse)
      rw [Walk.length_append, Walk.length_reverse] at this
      omega
    have closed : ∀ x y, (gr (del B v)).Adj x y → Br u x → Br u y := by
      intro x y hxy hx
      rw [del_adj] at hxy
      obtain ⟨hxy, hxv, hyv⟩ := hxy
      rw [fromEdgeSet_adj] at hxy
      obtain ⟨hmem, hne⟩ := hxy
      obtain ⟨hxyE, z, hz, hq⟩ := mem_filter.1 (mem_coe.1 hmem)
      have adjD : (gr (del E v)).Adj x y :=
        del_adj.2 ⟨(fromEdgeSet_adj _).2 ⟨mem_coe.2 hxyE, hne⟩, hxv, hyv⟩
      have zv : z ≠ v := by
        rcases Sym2.mem_iff.1 hz with rfl | rfl
        · exact hxv
        · exact hyv
      obtain ⟨q, hq⟩ := hq
      obtain ⟨u', hu', s, hs⟩ := inBr z zv ⟨q, by omega⟩
      have both : Br u' x ∧ Br u' y := by
        rcases Sym2.mem_iff.1 hz with rfl | rfl
        · exact ⟨⟨s, by omega⟩, s.concat adjD, by rw [Walk.length_concat]; omega⟩
        · exact ⟨⟨s.concat adjD.symm, by rw [Walk.length_concat]; omega⟩, s, by omega⟩
      rw [uniq u hu u' hu' x hx both.1]
      exact both.2
    have comp_sub : ∀ x, (gr (del B v)).Reachable u x → Br u x := by
      intro x hx
      rw [reachable_iff_reflTransGen] at hx
      induction hx with
      | refl => exact ⟨Walk.nil, by simp⟩
      | tail _ hadj ih => exact closed _ _ hadj ih
    have hdl : ∀ e ∈ del B v, ¬ e.IsDiag := fun e he => hBloop e (mem_filter.1 he).1
    have loc : ratio K (del B v) (g u) u = ratio K (del B v) (fun _ => lam) u := by
      refine ratio_local K0 hdl (g0 u) (fun _ => l0) fun x hx => ?_
      refine gag u x ?_ fun hxN => ?_
      · intro c
        have : ∀ e ∈ del B v, v ∉ e := fun e he => (mem_filter.1 he).2
        exact huv (not_reach_iso this (c ▸ hx.symm))
      · rw [hN] at hxN
        exact (uniq u hu x hxN x (comp_sub x hx) ⟨Walk.nil, by simp⟩).symm
    have sub : ballE (del E v) u R ⊆ del B v := by
      intro f hf
      obtain ⟨hfD, z, hz, q, hq⟩ := mem_filter.1 hf
      obtain ⟨hfE, hvf⟩ := mem_filter.1 hfD
      refine mem_filter.2 ⟨mem_filter.2 ⟨hfE, z, hz, Walk.cons hav (q.mapLe (del_le E v)), ?_⟩, hvf⟩
      rw [Walk.length_cons, Walk.length_map]
      omega
    rw [loc]
    refine (ih (del E v) (U.erase v) u (d - 1) (hGu.anti (by omega))).trans ?_
    exact ratio_mono_edges hK sub hdl (fun _ => hl) u

end Tree

end RandomClusterRegular
