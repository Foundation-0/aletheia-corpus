import SmallRange.Filter

namespace VerificationMaster.SmallRange.Prefix
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Foundations
open Classical Forcing Iteration
variable {D H A B P R T I U X Y W N E F p q r s t k n u g z y x : Z} {ι : Type}
set_option maxHeartbeats 1500000

/- These names use only old parameters. Evaluation will be exact under the special generics. -/

theorem dynamic {β : Type} (m : ModelsZF H) {Q : Z → (ι → Z) → Prop} (r : Expressible Q)
    (f : ι → (β → Z) → Z) (h : ∀ i, Tm H (f i)) :
    Boundary.Rel H fun v => Q H (fun i => f i v) := by
  obtain ⟨φ,k⟩ := r
  exact (holds_rel φ f h).iff_of fun _ u =>
    k H m.trans (fun _ => False) _ (fun i => (h i).closed _ u)

theorem checked (m : ModelsZF H) (d : t ∈ H) : Fn H (check t) := by
  refine ⟨fun _ h => check_mem m d (h ()),?_⟩
  let f : Fin 3 → (Option Unit → Z) → Z := ![fun _ => t,fun v => v (some ()),fun v => v none]
  have b (i) : Tm H (f i) := by
    fin_cases i
    · exact Tm.const d
    · exact Tm.var (some ())
    exact Tm.var none
  exact (dynamic m (trace_code collects_code (0 : Fin 3) 1 2) f b).iff_of fun v h =>
    check_iff m d (h (some ())) (h none)

def column (P T t k : Z) := (prod (im omegaZ (check t)) P).sep fun x =>
  ∃ n ∈ omegaZ, ∃ p ∈ P, x = pair (check t n) p ∧ pair (pair k n) p ∈ T

theorem column_fn (m : ModelsZF H) (a : t ∈ H) (b : P ∈ H) (h : T ∈ H) :
    Fn H (column P T t) := by
  have w := m.omega_mem
  have c := checked m a
  have d := im_mem m w c
  unfold column
  model

theorem column_iff : pair x p ∈ column P T t k ↔
    ∃ n ∈ omegaZ, p ∈ P ∧ x = check t n ∧ pair (pair k n) p ∈ T := by
  constructor
  · intro u
    obtain ⟨_,n,h,_,l,e,c⟩ := mem_sep.mp u
    obtain ⟨r,rfl⟩ := pair_inj.mp e
    exact ⟨_,h,l,r,c⟩
  rintro ⟨n,h,l,rfl,c⟩
  exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨im_iff.mpr ⟨_,h,rfl⟩,l⟩,n,h,_,l,rfl,c⟩

def allReals (P T t : Z) := im omegaZ (fun k => pair (column P T t k) t)

theorem all_mem (m : ModelsZF H) (a : t ∈ H) (b : P ∈ H) (h : T ∈ H) :
    allReals P T t ∈ H := im_mem m m.omega_mem (Tm.ordered m (column_fn m a b h) (Tm.const a))

theorem all_iff (a : t ∈ g) : y ∈ val g (allReals P T t) ↔
    ∃ k ∈ omegaZ, val g (column P T t k) = y := by
  rw [mem_val]
  constructor
  · rintro ⟨u,p,_,e,rfl⟩
    obtain ⟨k,b,d⟩ := im_iff.mp e
    obtain ⟨rfl,_⟩ := pair_inj.mp d
    exact ⟨_,b,rfl⟩
  rintro ⟨k,b,rfl⟩
  exact ⟨_,_,a,im_iff.mpr ⟨k,b,rfl⟩,rfl⟩

theorem column_val (a : t ∈ g) (h : g ⊆ P) :
    n ∈ val g (column P T t k) ↔ n ∈ omegaZ ∧ ∃ p ∈ g, pair (pair k n) p ∈ T := by
  rw [mem_val]
  constructor
  · rintro ⟨u,p,m,e,rfl⟩
    obtain ⟨i,c,_,rfl,q⟩ := column_iff.mp e
    rw [val_check a]
    exact ⟨c,_,m,q⟩
  rintro ⟨c,p,m,q⟩
  exact ⟨_,p,m,column_iff.mpr ⟨_,c,h m,rfl,q⟩,val_check a n⟩

end
end VerificationMaster.SmallRange.Prefix
