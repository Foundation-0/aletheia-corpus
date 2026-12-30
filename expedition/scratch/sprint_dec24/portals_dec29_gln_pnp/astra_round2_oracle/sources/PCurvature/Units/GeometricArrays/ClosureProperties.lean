import PCurvature.Units.GeometricArrays.AffineMaps
import PCurvature.Units.Fredholm.Main
import PCurvature.Units.GaussDworkTraceFormula.Main
import PCurvature.Units.Automata.Main

namespace PCurvatureTheory.Diag
open Finset
variable {p : ℕ} [Fact p.Prime] {X Y ι σ τ : Type} [Index X] [Index Y] [Fintype ι] [Fintype σ] [Fintype τ] {J : Type*}

theorem Automatic.of_eq {f g : (σ → ℕ) → ℂ_[p]} (hf : Automatic f) (h : ∀ x, f x = g x) : Automatic g := funext h ▸ hf

namespace Array

variable (p) in
def Graph (a : (σ → ℕ) → ℕ) : Prop :=
  ∀ {τ : Type} [Fintype τ] (r : σ → τ) (t : τ), Automatic fun N : τ → ℕ => if a (N ∘ r) = N t then (1 : ℂ_[p]) else 0

theorem subst {f : (σ ⊕ τ → ℕ) → ℂ_[p]} (hf : Automatic f) (φ : τ → (σ → ℕ) → ℕ) (h : ∀ t, Graph p (φ t)) :
    Automatic fun N => f (Sum.elim N (φ · N)) := by
  classical
  have h1 := prod_induction (s := univ) _ Automatic (fun _ _ => Automatic.mul) (.const 1) fun t _ => h t Sum.inl (Sum.inr t)
  have h2 : Automatic fun N => if N ∘ Sum.inr = (φ · (N ∘ Sum.inl)) then f N else 0 :=
    (h1.mul hf).of_eq fun N => by simp [prod_boole, funext_iff, eq_comm]
  refine (h2.finsum fun N => (Set.finite_singleton (φ · N)).subset fun M hM => (ite_ne_right_iff.1 hM).1).of_eq fun N => ?_
  exact (finsum_eq_single _ (φ · N) fun M hM => by simp [hM]).trans (by simp)

theorem graph_const (c : ℕ) : Graph p fun _ : σ → ℕ => c := fun r t => by
  refine Automatic.rename (geo_decay (p := p) (f := fun n => if c = n then 1 else 0) (C := 2 ^ c) (r := 2⁻¹)
    (by norm_num) (by norm_num) fun n => ?_) fun _ => t
  split_ifs with h <;> simp [h]

theorem graph_coord (s : σ) : Graph p fun N : σ → ℕ => N s := fun r t =>
  subst (Automatic.adder (.inl (r s)) (.inr ()) (.inl t)) (fun _ _ => 0) fun _ => graph_const 0

theorem graph_add {a b : (σ → ℕ) → ℕ} (ha : Graph p a) (hb : Graph p b) : Graph p fun N => a N + b N := by
  intro τ _ r t
  have := subst (Automatic.adder (p := p) (.inr true) (.inr false) (.inl t)) (fun i N => cond i a b (N ∘ r)) fun i _ _ r' => by
    cases i; exacts [hb (r' ∘ r), ha (r' ∘ r)]
  exact this

end Array

namespace Geo
variable {f g : X → ℂ_[p]}

theorem congr (hf : Geo f) (h : ∀ x, f x = g x) : Geo g := funext h ▸ hf
@[fun_prop] theorem const (c : ℂ_[p]) : Geo fun _ : X => c := Automatic.const c
@[fun_prop] theorem add (hf : Geo f) (hg : Geo g) : Geo fun x => f x + g x := Automatic.add hf hg
@[fun_prop] theorem mul (hf : Geo f) (hg : Geo g) : Geo fun x => f x * g x := Automatic.mul hf hg
@[fun_prop] theorem neg (hf : Geo f) : Geo fun x => -f x := by simpa using (const (-1)).mul hf
@[fun_prop] theorem sub (hf : Geo f) (hg : Geo g) : Geo fun x => f x - g x := by simpa only [sub_eq_add_neg] using hf.add hg.neg
@[fun_prop] theorem div_const (hf : Geo f) (c : ℂ_[p]) : Geo fun x => f x / c := by simpa only [div_eq_mul_inv] using hf.mul (const c⁻¹)

@[fun_prop] theorem comp {f : Y → ℂ_[p]} {φ : X → Y} (hf : Geo f) (hφ : Lin φ) : Geo fun x => f (φ x) := by
  refine (Array.subst (Automatic.rename hf Sum.inr) (fun t N => Index.e (φ (Index.e.symm N)) t) fun t => ?_).of_eq (by simp)
  refine (lin_iff.1 hφ t).induction (P := fun a => Array.Graph p fun N => a (Index.e.symm N)) Array.graph_const (fun s => ?_)
    fun _ _ => Array.graph_add
  simp only [Equiv.apply_symm_apply]
  exact Array.graph_coord s

@[fun_prop] theorem finset_sum (s : Finset J) {f : J → X → ℂ_[p]} (hf : ∀ i, Geo (f i)) : Geo fun x => ∑ i ∈ s, f i x :=
  (sum_induction (s := s) f Geo (fun _ _ => add) (const 0) fun i _ => hf i).congr (by simp)

@[fun_prop] theorem finset_prod (s : Finset J) {f : J → X → ℂ_[p]} (hf : ∀ i, Geo (f i)) : Geo fun x => ∏ i ∈ s, f i x :=
  (prod_induction (s := s) f Geo (fun _ _ => mul) (const 1) fun i _ => hf i).congr (by simp)

@[fun_prop] theorem pow (hf : Geo f) (n : ℕ) : Geo fun x => f x ^ n := by simpa using finset_prod (range n) fun _ => hf

theorem finsum {f : X → Y → ℂ_[p]} (hf : Geo fun z : X × Y => f z.1 z.2) (h : ∀ x, (Function.support (f x)).Finite) :
    Geo fun x => ∑ᶠ y, f x y :=
  (Automatic.finsum (σ := Index.σ X) (τ := Index.σ Y) hf fun N => (h (Index.e.symm N)).preimage Index.e.symm.injective.injOn).of_eq fun N =>
    finsum_comp_equiv (f := f (Index.e.symm N)) Index.e.symm

theorem sum_of_support {f : X → Y → ℂ_[p]} (hf : Geo fun z : X × Y => f z.1 z.2) (s : X → Finset Y) (h : ∀ x, ∀ y ∉ s x, f x y = 0) :
    Geo fun x => ∑ y ∈ s x, f x y :=
  have h (x) : Function.support (f x) ⊆ s x := Function.support_subset_iff'.2 (h x)
  (hf.finsum fun x => (s x).finite_toSet.subset (h x)).congr fun x => finsum_eq_sum_of_support_subset _ (h x)

end Geo

variable (p) in
open scoped Classical in
@[fun_prop] def GeoPred (P : X → Prop) : Prop := Geo fun x => if P x then (1 : ℂ_[p]) else 0

variable {P Q : X → Prop} {a b : X → ℕ}

@[fun_prop] theorem Geo.ite [DecidablePred P] {f g : X → ℂ_[p]} (hP : GeoPred p P) (hf : Geo f) (hg : Geo g) :
    Geo fun x => if P x then f x else g x := ((mul hP (hf.sub hg)).add hg).congr fun x => by split_ifs <;> simp

namespace GeoPred

theorem congr (hP : GeoPred p P) (h : ∀ x, P x ↔ Q x) : GeoPred p Q := funext (fun x => propext (h x)) ▸ hP
@[fun_prop] theorem const (P : Prop) : GeoPred p fun _ : X => P := Geo.const _
@[fun_prop] theorem comp {P : Y → Prop} {φ : X → Y} (hP : GeoPred p P) (hφ : Lin φ) : GeoPred p fun x => P (φ x) := by
  unfold GeoPred at *; exact hP.comp hφ

@[fun_prop] theorem not (hP : GeoPred p P) : GeoPred p fun x => ¬P x :=
  ((Geo.const 1).sub hP).congr fun x => by by_cases P x <;> simp [*]

@[fun_prop] theorem and (hP : GeoPred p P) (hQ : GeoPred p Q) : GeoPred p fun x => P x ∧ Q x :=
  (Geo.mul hP hQ).congr fun x => by split_ifs <;> simp_all

@[fun_prop] theorem or (hP : GeoPred p P) (hQ : GeoPred p Q) : GeoPred p fun x => P x ∨ Q x := (hP.not.and hQ.not).not.congr fun x => by tauto

theorem all {P : ι → X → Prop} (hP : ∀ i, GeoPred p (P i)) : GeoPred p fun x => ∀ i, P i x :=
  (Geo.finset_prod univ hP).congr fun x => by classical rw [prod_boole]; split_ifs <;> simp_all

theorem exists_unique {P : X → Y → Prop} (hP : GeoPred p fun z : X × Y => P z.1 z.2) (h : ∀ x y z, P x y → P x z → y = z) :
    GeoPred p fun x => ∃ y, P x y := by
  classical
  refine (Geo.finsum (f := fun x y => if P x y then 1 else 0) hP fun x =>
    Set.Subsingleton.finite fun y hy z hz => h x y z (by simpa using hy) (by simpa using hz)).congr fun x => ?_
  split_ifs with hx
  · obtain ⟨y, hy⟩ := hx
    exact (finsum_eq_single _ y fun z hz => by simpa using fun k => hz (h x z y k hy)).trans (by simp [hy])
  · simp [not_exists.1 hx]

@[fun_prop] theorem eq {φ ψ : X → Y} (hφ : Lin φ) (hψ : Lin ψ) : GeoPred p fun x => φ x = ψ x := by
  have : GeoPred p fun z : ℕ × ℕ => z.1 = z.2 :=
    (Array.graph_coord (p := p) () (τ := Unit ⊕ Unit) .inl (.inr ())).of_eq fun N => by dsimp only [Function.comp]; congr
  exact (all fun t => this.comp ((lin_iff.1 hφ t).prodMk (lin_iff.1 hψ t))).congr fun x => by simp [← funext_iff]

@[fun_prop] theorem le (ha : Lin a) (hb : Lin b) : GeoPred p fun x => a x ≤ b x :=
  (exists_unique (P := fun x c => b x = a x + c) (eq (by fun_prop) (by fun_prop)) (by omega)).congr fun _ => le_iff_exists_add.symm

@[fun_prop] theorem lt (ha : Lin a) (hb : Lin b) : GeoPred p fun x => a x < b x := (le hb ha).not.congr fun _ => not_le

@[fun_prop] theorem finsupp_le {a b : X → ι →₀ ℕ} (ha : Lin a) (hb : Lin b) : GeoPred p fun x => a x ≤ b x :=
  all fun i => le (ha.finsupp_apply i) (hb.finsupp_apply i)

theorem dvd {c : ℕ} (hc : c ≠ 0) (ha : Lin a) : GeoPred p fun x => c ∣ a x :=
  exists_unique (P := fun x d => a x = c * d) (eq (by fun_prop) (by fun_prop)) fun _ _ _ h k => mul_left_cancel₀ hc (h.symm.trans k)

theorem eq_tsub {c : X → ℕ} (hc : Lin c) (ha : Lin a) (hb : Lin b) : GeoPred p fun x => c x = a x - b x :=
  ((eq (hc.add hb) ha).or ((eq hc (.const 0)).and (le ha hb))).congr fun x => by omega

theorem eq_div {c : ℕ} (hc : c ≠ 0) (hb : Lin b) (ha : Lin a) : GeoPred p fun x => b x = a x / c :=
  ((le (hb.mul_const c) ha).and (lt ha ((hb.mul_const c).add (.const c)))).congr fun x => by
    rw [eq_comm, Nat.div_eq_iff hc.bot_lt]; omega

theorem mem_range (ha : Lin a) : GeoPred p fun z : X × ℕ => z.2 ∈ range (a z.1) := by
  simp only [Finset.mem_range]; exact lt (by fun_prop) (by fun_prop)

theorem mem_antidiagonal [AddCommMonoid Y] [AddIndex Y] [HasAntidiagonal Y] {a : X → Y} (ha : Lin a) :
    GeoPred p fun z : X × Y × Y => z.2 ∈ antidiagonal (a z.1) := by
  simp only [HasAntidiagonal.mem_antidiagonal]; exact eq (by fun_prop) (by fun_prop)

end GeoPred

namespace Geo

theorem sum {s : X → Finset Y} {f : X → Y → ℂ_[p]} (hs : GeoPred p fun z : X × Y => z.2 ∈ s z.1) (hf : Geo fun z : X × Y => f z.1 z.2) :
    Geo fun x => ∑ y ∈ s x, f x y := by
  classical
  exact (sum_of_support (f := fun x y => if y ∈ s x then f x y else 0) (ite hs hf (const 0)) s (by simp +contextual)).congr (by simp)

theorem sum_range {f : X → ℕ → ℂ_[p]} (ha : Lin a) (hf : Geo fun z : X × ℕ => f z.1 z.2) : Geo fun x => ∑ n ∈ range (a x), f x n :=
  sum (s := fun x => range (a x)) (.mem_range ha) hf

theorem sum_antidiagonal [AddCommMonoid Y] [AddIndex Y] [HasAntidiagonal Y] {a : X → Y} {f : X → Y × Y → ℂ_[p]} (ha : Lin a)
    (hf : Geo fun z : X × Y × Y => f z.1 z.2) : Geo fun x => ∑ y ∈ antidiagonal (a x), f x y :=
  sum (s := fun x => antidiagonal (a x)) (.mem_antidiagonal ha) hf

theorem subst (f : X → Y → ℂ_[p]) (φ : X → Y) (hφ : GeoPred p fun z : X × Y => z.2 = φ z.1) (hf : Geo fun z : X × Y => f z.1 z.2) :
    Geo fun x => f x (φ x) := by simpa using sum (s := fun x => {φ x}) (by simpa using hφ) hf

theorem comp_tsub {f : ℕ → ℂ_[p]} (hf : Geo f) (ha : Lin a) (hb : Lin b) : Geo fun x => f (a x - b x) :=
  subst (fun _ => f) (fun x => a x - b x) (.eq_tsub Lin.id.snd (ha.comp Lin.id.fst) (hb.comp Lin.id.fst)) (hf.comp Lin.id.snd)

theorem comp_finsupp_tsub {f : (ι →₀ ℕ) → ℂ_[p]} {a b : X → ι →₀ ℕ} (hf : Geo f) (ha : Lin a) (hb : Lin b) : Geo fun x => f (a x - b x) :=
  subst (fun _ => f) (fun x => a x - b x) ((GeoPred.all fun i => .eq_tsub (Lin.id.snd.finsupp_apply i) ((ha.comp Lin.id.fst).finsupp_apply i)
    ((hb.comp Lin.id.fst).finsupp_apply i)).congr fun z => by simp [Finsupp.ext_iff]) (hf.comp Lin.id.snd)

end Geo
end PCurvatureTheory.Diag
