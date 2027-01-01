import Category.Book

/-! The elementary category section argument. The exceptional
coordinates and sections both have explicit internal covers. -/
namespace UniversalDet.Stronger.Category
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary
variable {D F G p q i j k n c x y z A B : Z}
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def Often (D n x : Z) (P : Z → Prop) :=
  ∃ A, Meager D A ∧ ∀ y ∈ Cantor D, prefixEq n x y → y ∉ A → P y

def Dense (D : Z) (P : Z → Z → Prop) :=
  ∀ n ∈ omegaZ, ∀ x ∈ Cantor D, ∀ y ∈ Cantor D,
    ∃ k ∈ omegaZ, ∃ a ∈ Cantor D, ∃ b ∈ Cantor D,
      n ⊆ k ∧ prefixEq n x a ∧ prefixEq n y b ∧
        ∀ u ∈ Cantor D, prefixEq k a u → ∀ v ∈ Cantor D, prefixEq k b v → P u v

namespace CylinderSection

def Good (D : Z) (P : Z → Z → Z → Prop) (i n y u : Z) :=
  ∃ k ∈ omegaZ, ∃ b ∈ Cantor D, (∀ j ∈ n, j ∈ k) ∧ prefixEq n y b ∧
    ∀ v ∈ Cantor D, prefixEq k b v → P i u v

def bad (D : Z) (P : Z → Z → Z → Prop) (r : Z) :=
  (Cantor D).sep fun u =>
    ¬ Good D P (hd D r) (width D (tl D r)) (sample D (tl D r)) u

def exceptAt (D : Z) (P : Z → Z → Z → Prop) (u i : Z) :=
  (Cantor D).sep fun v => ¬ P i u v

variable {P : Z → Z → Z → Prop} {ι : Type} {a b f : (ι → Z) → Z}

theorem applyThree (h : Boundary.Rel D (fun v : Fin 3 → Z => P (v 0) (v 1) (v 2)))
    (g : Tm D f) (s : Tm D a) (t : Tm D b) :
    Boundary.Rel D (fun v => P (f v) (a v) (b v)) := by
  apply g.subst (P := fun v i => P i (a v) (b v))
  apply (s.lift some).subst (P := fun v u => P (v none) u (b (v ∘ some)))
  apply ((t.lift some).lift some).subst (P := fun v w => P (v (some none)) (v none) w)
  exact h.lift ![some (some none),some none,none]

theorem prefix_rel (m : ModelsZF D) (g : Tm D f) (s : Tm D a) (t : Tm D b) :
    Boundary.Rel D (fun v => prefixEq (f v) (a v) (b v)) := by
  unfold prefixEq
  apply Boundary.Rel.ball m g
  exact ((Tm.var none).mem (s.lift some)).iff ((Tm.var none).mem (t.lift some))

theorem bad_fn (m : ModelsZF D) (h : Boundary.Rel D (fun v : Fin 3 → Z =>
    P (v 0) (v 1) (v 2))) : Fn D (bad D P) := by
  have w := m.omega_mem
  have r := cantor_mem m
  have len : Fn D (fun a => width D (tl D a)) := (hd_fn m).use (tl_fn m)
  have point : Fn D (fun a => sample D (tl D a)) := (sample_fn m).use (tl_fn m)
  unfold bad
  apply Tm.sep m (Tm.const r)
  apply Boundary.Rel.neg
  unfold Good
  apply Boundary.Rel.bex m (Tm.const w)
  apply Boundary.Rel.bex m (Tm.const r)
  apply Boundary.Rel.conj
  · apply Boundary.Rel.ball m (len.lift (fun _ => some (some (some ()))))
    exact Boundary.Rel.varMem none (some (some none))
  apply Boundary.Rel.conj
  · exact prefix_rel m (len.lift (fun _ => some (some (some ()))))
      (point.lift (fun _ => some (some (some ())))) (Tm.var none)
  apply Boundary.Rel.ball m (Tm.const r)
  apply Boundary.Rel.imp
  · exact prefix_rel m (Tm.var (some (some none))) (Tm.var (some none)) (Tm.var none)
  exact applyThree h ((hd_fn m).lift (fun _ => some (some (some (some ())))))
    (Tm.var (some (some (some none)))) (Tm.var none)

theorem except_fn (m : ModelsZF D) (h : Boundary.Rel D (fun v : Fin 3 → Z =>
    P (v 0) (v 1) (v 2))) (u : Z) (hu : u ∈ Cantor D) : Fn D (exceptAt D P u) := by
  unfold exceptAt
  apply Tm.sep m (Tm.const (cantor_mem m))
  exact (applyThree h (Tm.var (some ())) (Tm.const (mem_powers.mp hu).1) (Tm.var none)).neg

theorem bad_nowhere (m : ModelsZF D) (d : ∀ i ∈ omegaZ, Dense D (P i))
    (r : Z) (hr : r ∈ omegaZ) : Nowhere D (bad D P r) := by
  intro n hn x hx
  have i := hd_mem m hr
  have c := tl_mem m hr
  have len : width D (tl D r) ∈ omegaZ := hd_mem m c
  obtain ⟨l,hl,a,b⟩ : ∃ l ∈ omegaZ, n ⊆ l ∧ width D (tl D r) ⊆ l := by
    have o := isOrdinal_toZFSet Ordinal.omega0
    rcases (o.mem hn).mem_trichotomous (o.mem len) with t|t|t
    · exact ⟨_,len,(o.mem len).subset_of_mem t,fun _ h => h⟩
    · subst n
      exact ⟨_,len,fun _ h => h,fun _ h => h⟩
    exact ⟨_,hn,fun _ h => h,(o.mem hn).subset_of_mem t⟩
  obtain ⟨k,hk,p,hp,q,hq,lk,px,qy,dense⟩ := d _ i l hl x hx _ (sample_mem m c)
  refine ⟨k,hk,p,hp,fun _ h => lk (a h),fun _ h => px _ (a h),?_⟩
  intro u hu pre
  obtain ⟨h,neg⟩ := mem_sep.mp hu
  exact neg ⟨k,hk,q,hq,fun _ t => lk (b t),fun _ t => qy _ (b t),dense _ h pre⟩

theorem except_nowhere (m : ModelsZF D) (u : Z)
    (hu : u ∈ Cantor D) (good : ∀ r ∈ omegaZ, u ∉ bad D P r)
    (i : Z) (hi : i ∈ omegaZ) : Nowhere D (exceptAt D P u i) := by
  intro n hn y hy
  obtain ⟨c,hc,len,px,_⟩ := code m hn hy hy
  have h : Good D P i n (sample D c) u := by
    by_contra neg
    apply good _ (num_mem m hi hc)
    apply mem_sep.mpr
    rw [hd_num m hi hc,tl_num m hi hc,len]
    exact ⟨hu,neg⟩
  obtain ⟨k,hk,b,hb,t,pre,yes⟩ := h
  refine ⟨k,hk,b,hb,fun _ a => t _ a,fun j hj => (px j hj).trans (pre j hj),?_⟩
  intro v hv s
  obtain ⟨w,neg⟩ := mem_sep.mp hv
  exact neg (yes _ w s)

theorem often_of_cover {f : Z → Z} (m : ModelsZF D) (g : Fn D f)
    (sub : ∀ i ∈ omegaZ, f i ⊆ Cantor D)
    (nw : ∀ i ∈ omegaZ, Nowhere D (f i))
    {Q : Z → Prop} (holds : ∀ u ∈ Cantor D, (∀ i ∈ omegaZ, u ∉ f i) → Q u) :
    Often D n x Q := by
  let A := (Cantor D).sep fun u => ∃ i ∈ omegaZ, u ∈ f i
  have maps (i) (hi : i ∈ omegaZ) : f i ∈ powers D (Cantor D) :=
    mem_powers.mpr ⟨g.val (m.trans _ m.omega_mem hi),sub _ hi⟩
  refine ⟨A,⟨_,graph_mem (q := f) m m.omega_mem g,graph_fn maps,?_,?_⟩,?_⟩
  · intro i hi
    rw [ev_graph hi]
    exact nw _ hi
  · intro u hu
    obtain ⟨_,i,a,h⟩ := mem_sep.mp hu
    exact ⟨i,a,by rwa [ev_graph a]⟩
  exact fun u hu _ out => holds u hu (fun i hi h => out (mem_sep.mpr ⟨hu,i,hi,h⟩))

end CylinderSection
open CylinderSection

/-- Each cylinder in the second variable and each index gives one
nowhere dense exceptional first-coordinate set. Its code uses the
fixed natural pairing function. Off their union the sections have
themselves an explicitly indexed nowhere dense cover of exceptions. -/
theorem sections (m : ModelsZF D) (P : Z → Z → Z → Prop)
    (h : Boundary.Rel D (fun v : Fin 3 → Z => P (v 0) (v 1) (v 2)))
    (d : ∀ i ∈ omegaZ, Dense D (P i)) (n x y : Z) :
    Often D n x fun u => Often D n y fun v => ∀ i ∈ omegaZ, P i u v := by
  apply often_of_cover m (bad_fn m h) (fun _ _ => sep_subset) (bad_nowhere m d)
  intro u hu good
  apply often_of_cover m (except_fn m h u hu) (fun _ _ => sep_subset)
    (except_nowhere m u hu good)
  intro v hv yes i hi
  by_contra neg
  exact yes i hi (mem_sep.mpr ⟨hv,neg⟩)

end
end UniversalDet.Stronger.Category
