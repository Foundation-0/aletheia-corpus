import GaussianModel.AllRanks.ShtukaField.IndependentCopies

noncomputable section
namespace Grand
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Equiv Function

variable {k Ω Ω' : Lin} {B B' Λ Λ' ι κ : Type} [Finite ι] [Finite κ] {S : Set Site}

variable (B Λ) in
structure Layout where
  Slots : Type
  Frames : Type
  [slots : Fintype Slots]
  [frames : Fintype Frames]
  frame : Slots → Frames
  kind : Frames → B
  label : Slots → Λ

attribute [instance] Layout.slots Layout.frames

variable (k B Λ) in
structure RankTest extends Layout B Λ where
  coeff : k.Sub Slots

variable (k B Λ ι) in
structure Formula extends Layout B Λ where
  rel : k.Sub (Slots ⊕ ι)

namespace Layout
variable (P Q : Layout B Λ)

abbrev kernels (T : B → Λ → Ω.Sub Unit) (s : P.Slots) : Ω.Sub Unit := T (P.kind (P.frame s)) (P.label s)

abbrev input [Sited Ω] (T : B → Λ → Ω.Sub Unit) (g : P.Frames → Perm Site) : Ω.Sub P.Slots := spread P.frame (P.kernels T) g

@[reducible] def sum : Layout B Λ := ⟨P.Slots ⊕ Q.Slots, P.Frames ⊕ Q.Frames, Sum.map P.frame Q.frame, Sum.elim P.kind Q.kind, Sum.elim P.label Q.label⟩

@[reducible] def relabel (f : B → B') (h : B → Λ → Λ') : Layout B' Λ' :=
  ⟨P.Slots, P.Frames, P.frame, fun a => f (P.kind a), fun s => h (P.kind (P.frame s)) (P.label s)⟩

theorem input_sum [Sited Ω] (T : B → Λ → Ω.Sub Unit) (g) :
    (P.sum Q).input T g = (P.input T fun a => g (.inl a)).prod (Q.input T fun a => g (.inr a)) := directSum_sum_eq_prod _

end Layout

variable [Sited k] [Sited Ω] [Sited Ω']

namespace RankTest
variable (t t' : RankTest k B Λ) (j : SitedFieldEmbedding k Ω) (T : B → Λ → Ω.Sub Unit)

def value : ℝ := solCount t.frame (j t.coeff) (t.kernels T)

def weight : ℝ := weightOf t.coeff

@[reducible] def relabel (f : B → B') (h : B → Λ → Λ') : RankTest k B' Λ' := ⟨t.toLayout.relabel f h, t.coeff⟩

@[reducible] def sum : RankTest k B Λ := ⟨t.toLayout.sum t'.toLayout, t.coeff.prod t'.coeff⟩

theorem eventually_value : ∀ᶠ g in fresh t.Frames, rk (t.input T g ⊓ j t.coeff) = t.value j T := eventually_solCount ..
theorem value_nonneg : 0 ≤ t.value j T := solCount_nonneg ..
theorem value_le_rk : t.value j T ≤ rk t.coeff := (solCount_le_rk ..).trans_eq (j.rk_eq _)
theorem weight_nonneg : 0 ≤ t.weight := weightOf_nonneg _
theorem value_map (i : SitedFieldEmbedding Ω Ω') : t.value (i.comp j) (fun b l => i (T b l)) = t.value j T := solCount_map _ (j t.coeff) _ i

theorem value_relabel (f : B → B') (h : B → Λ → Λ') (T : B' → Λ' → Ω.Sub Unit) :
    (t.relabel f h).value j T = t.value j fun b l => T (f b) (h b l) := rfl

theorem value_sum : (t.sum t').value j T = t.value j T + t'.value j T := by
  obtain ⟨g, a, b, c⟩ := (((t.sum t').eventually_value j T).and ((t.eventually_value j T).fresh_inl.and (t'.eventually_value j T).fresh_inr)).exists
  rw [← a, ← b, ← c, ← rk_prod, t.toLayout.input_sum t'.toLayout]
  congr 1; ext; simp; tauto

end RankTest

namespace Formula
variable (e e' : Formula k B Λ ι) (j : SitedFieldEmbedding k Ω) (T : B → Λ → Ω.Sub Unit)

def eval (g : e.Frames → Perm Site) : Ω.Sub ι := (j e.rel).relImage (e.input T g)

def gap (X : Ω.Sub ι) : ℝ := atFresh e.frame (e.kernels T) fun Z => dist X ((j e.rel).relImage Z)

@[reducible] def domain : RankTest k B Λ := ⟨e.toLayout, e.rel.map .fst⟩
@[reducible, inherit_doc domain] def kernel : RankTest k B Λ := ⟨e.toLayout, e.rel.comap .inl⟩

def rank : ℝ := e.domain.value j T - e.kernel.value j T + rk (e.rel.comap .inr)
def weight : ℝ := e.domain.weight

@[reducible] def const (X : k.Sub ι) : Formula k B Λ ι := ⟨⟨Empty, Empty, id, Empty.elim, Empty.elim⟩, X.comap .snd⟩
@[reducible] def image (R : k.Sub (ι ⊕ κ)) : Formula k B Λ κ := ⟨e.toLayout, R.relComp e.rel⟩
@[reducible] protected def map (f : Mat ι κ) : Formula k B Λ κ := e.image (relOfMat f)
@[reducible] protected def comap (f : Mat κ ι) : Formula k B Λ κ := e.image (relOfMat f).relSymm
@[reducible] protected def prod (e' : Formula k B Λ κ) : Formula k B Λ (ι ⊕ κ) := ⟨e.toLayout.sum e'.toLayout, e.rel.relProd e'.rel⟩
@[reducible] protected def inf : Formula k B Λ ι := (e.prod e').comap (.pair 1 1)
@[reducible] protected def sup : Formula k B Λ ι := (e.prod e').map (.fst + .snd)
@[reducible] def move (π : Perm Site) : Formula k B Λ ι := ⟨e.toLayout, perm π e.rel⟩
@[reducible] def relabel (f : B → B') (h : B → Λ → Λ') : Formula k B' Λ' ι := ⟨e.toLayout.relabel f h, e.rel⟩

def apart : ℝ := e.rank j T + e'.rank j T - 2 * (e.inf e').rank j T

@[simp] theorem eval_const (X : k.Sub ι) (g) : (const X : Formula k B Λ ι).eval j T g = j X := by
  ext; simpa [eval] using fun _ => ⟨0, zero_mem _⟩

theorem eval_image (R : k.Sub (ι ⊕ κ)) (g) : (e.image R).eval j T g = (j R).relImage (e.eval j T g) := by simp [eval]
theorem eval_map (f : Mat ι κ) (g) : (e.map f).eval j T g = (e.eval j T g).map f := by simp [eval]
theorem eval_comap (f : Mat κ ι) (g) : (e.comap f).eval j T g = (e.eval j T g).comap f := by simp [eval]

theorem eval_prod (e' : Formula k B Λ κ) (g) :
    (e.prod e').eval j T g = (e.eval j T fun a => g (.inl a)).prod (e'.eval j T fun a => g (.inr a)) := by
  simp only [eval, Layout.input_sum, Hom.map_relProd, relImage_relProd]

theorem eval_inf (g) : (e.inf e').eval j T g = (e.eval j T fun a => g (.inl a)) ⊓ e'.eval j T fun a => g (.inr a) := by
  rw [eval_comap, eval_prod]; ext; simp

theorem eval_sup (g) : (e.sup e').eval j T g = (e.eval j T fun a => g (.inl a)) ⊔ e'.eval j T fun a => g (.inr a) := by
  rw [eval_map, eval_prod, Lin.Sub.sup_eq_map]

theorem eval_move (π : Perm Site) (g : e.Frames → Perm Site) : (e.move π).eval j T g = perm π (e.eval j T fun a => π⁻¹ * g a) := by
  simp [eval, spread, Layout.input, perm_mul]

theorem map_eval (i : SitedFieldEmbedding Ω Ω') (g) : i (e.eval j T g) = e.eval (i.comp j) (fun b l => i (T b l)) g := by simp [eval, spread, Layout.input]

theorem eval_relabel (f : B → B') (h : B → Λ → Λ') (T : B' → Λ' → Ω.Sub Unit) (g) :
    (e.relabel f h).eval j T g = e.eval j (fun b l => T (f b) (h b l)) g := rfl

theorem gap_relabel (f : B → B') (h : B → Λ → Λ') (T : B' → Λ' → Ω.Sub Unit) :
    (e.relabel f h).gap j T = e.gap j fun b l => T (f b) (h b l) := rfl

theorem eventually_rank : ∀ᶠ g in fresh e.Frames, rk (e.eval j T g) = e.rank j T := by
  filter_upwards [e.domain.eventually_value j T, e.kernel.eventually_value j T] with g a b
  rw [rank, ← a, ← b, eval, rk_relImage, ← j.rk_eq (e.rel.comap .inr)]; simp only [Hom.map_map, Hom.map_comap]

theorem eventually_apart : ∀ᶠ g in fresh (e.Frames ⊕ e'.Frames),
    dist (e.eval j T fun a => g (.inl a)) (e'.eval j T fun a => g (.inr a)) = e.apart e' j T := by
  filter_upwards [(e.eventually_rank j T).fresh_inl, (e'.eventually_rank j T).fresh_inr, (e.inf e').eventually_rank j T] with g a b c
  rw [apart, ← a, ← b, ← c, eval_inf, rk_inf_eq_dist]; ring

theorem dist_relImage_perm {X : Ω.Sub ι} {R : Ω.Sub (κ ⊕ ι)} (x : On S X) (r : On S R) (π : Perm Site) (f : ∀ s ∈ S, π s = s) (Z : Ω.Sub κ) :
    dist X (R.relImage (perm π Z)) = dist X (R.relImage Z) := by
  rw [← (perm π).dist_eq X (R.relImage Z), Hom.map_relImage, On.fixed x f, On.fixed r f]

variable (X Y : Ω.Sub ι)

theorem eventually_gap : ∀ᶠ g in fresh e.Frames, dist X (e.eval j T g) = e.gap j T X :=
  let ⟨_, c, x, r⟩ := Site.exists_large ((eventually_on X).and (eventually_on (j e.rel)))
  eventually_atFresh (Φ := fun Z => dist X ((j e.rel).relImage Z)) _ _ c (dist_relImage_perm x r)

variable {e j T X} in
theorem gap_eq_of_placed {g : e.Frames → Perm Site} (h : Placed S e.frame fun s => perm (g (e.frame s)) (e.kernels T s)) (c : S.Countable)
    (x : On S X) (r : On S e.rel) : e.gap j T X = dist X (e.eval j T g) := atFresh_eq <| by
  simpa [spread, eval, Layout.input, perm_mul] using (tendsto_fresh_mul 1 g⁻¹).eventually
    (h.eventually_eq (Φ := fun Z => dist X ((j e.rel).relImage Z)) c (dist_relImage_perm x (j.on r)))

theorem gap_nonneg : 0 ≤ e.gap j T X := let ⟨_, h⟩ := (e.eventually_gap j T X).exists; h ▸ dist_nonneg

theorem dist_le_gap : dist X Y ≤ e.gap j T X + e.gap j T Y := by
  obtain ⟨g, a, b⟩ := ((e.eventually_gap j T X).and (e.eventually_gap j T Y)).exists
  rw [← a, ← b]; apply dist_triangle_right

theorem gap_le_dist : e.gap j T X ≤ dist X Y + e.gap j T Y := by
  obtain ⟨g, a, b⟩ := ((e.eventually_gap j T X).and (e.eventually_gap j T Y)).exists
  rw [← a, ← b]; apply dist_triangle

theorem apart_le_gap : e.apart e' j T ≤ e.gap j T X + e'.gap j T X := by
  obtain ⟨g, a, b, c⟩ := ((e.eventually_gap j T X).fresh_inl.and ((e'.eventually_gap j T X).fresh_inr.and (e.eventually_apart e' j T))).exists
  rw [← a, ← b, ← c]; apply dist_triangle_left

theorem gap_le_apart : e'.gap j T X ≤ e.gap j T X + e.apart e' j T := by
  obtain ⟨g, a, b, c⟩ := ((e.eventually_gap j T X).fresh_inl.and ((e'.eventually_gap j T X).fresh_inr.and (e.eventually_apart e' j T))).exists
  rw [← a, ← b, ← c]; apply dist_triangle

theorem abs_rank_sub_le : |rk X - e.rank j T| ≤ e.gap j T X := by
  obtain ⟨g, a, b⟩ := ((e.eventually_gap j T X).and (e.eventually_rank j T)).exists
  rw [← a, ← b]; apply abs_rk_sub_le

@[simp] theorem gap_const (Y : k.Sub ι) : (const Y : Formula k B Λ ι).gap j T X = dist X (j Y) := by
  obtain ⟨g, a⟩ := ((const Y).eventually_gap j T X).exists
  rw [← a, eval_const]

theorem gap_inf_le : (e.inf e').gap j T (X ⊓ Y) ≤ e.gap j T X + e'.gap j T Y := by
  obtain ⟨g, a, b, c⟩ := ((e.eventually_gap j T X).fresh_inl.and ((e'.eventually_gap j T Y).fresh_inr.and ((e.inf e').eventually_gap j T (X ⊓ Y)))).exists
  rw [← a, ← b, ← c, eval_inf]; apply dist_inf_inf

theorem gap_map_le (f : Mat ι κ) : (e.map f).gap j T (X.map f) ≤ e.gap j T X := by
  obtain ⟨g, a, b⟩ := ((e.eventually_gap j T X).and ((e.map f).eventually_gap j T (X.map f))).exists
  rw [← a, ← b, eval_map]; apply dist_map_le

theorem gap_comap_le (f : Mat κ ι) : (e.comap f).gap j T (X.comap f) ≤ e.gap j T X := by
  obtain ⟨g, a, b⟩ := ((e.eventually_gap j T X).and ((e.comap f).eventually_gap j T (X.comap f))).exists
  rw [← a, ← b, eval_comap]; apply dist_comap_le

theorem gap_move (π : Perm Site) : (e.move π).gap j T (perm π X) = e.gap j T X := by
  obtain ⟨g, a, b⟩ := (((tendsto_fresh_mul π⁻¹ 1).eventually (e.eventually_gap j T X)).and ((e.move π).eventually_gap j T (perm π X))).exists
  rw [← a, ← b, eval_move]; simp

theorem gap_emb (i : SitedFieldEmbedding Ω Ω') : e.gap (i.comp j) (fun b l => i (T b l)) (i X) = e.gap j T X := by
  obtain ⟨g, a, b⟩ := ((e.eventually_gap j T X).and (e.eventually_gap (i.comp j) (fun b l => i (T b l)) (i X))).exists
  rw [← a, ← b, ← map_eval, Emb.dist_eq]

theorem gap_perm (h : B → Perm Site) : e.gap j (fun b l => perm (h b) (T b l)) X = e.gap j T X := atFresh_eq <| by
  simpa [spread, eval, Layout.input, perm_mul] using (tendsto_fresh_mul 1 fun a => h (e.kind a)).eventually (e.eventually_gap j T X)

end Formula

def invariants (j : SitedFieldEmbedding k Ω) (T : B → Λ → Ω.Sub Unit) : SubField Ω where
  Mem {ι} _ X := ∀ ε > 0, ∃ e : Formula k B Λ ι, e.gap j T X < ε
  top ε p := ⟨.const ⊤, by simpa⟩
  inf h h' ε p := let ⟨e, a⟩ := h _ (half_pos p); let ⟨e', b⟩ := h' _ (half_pos p)
    ⟨e.inf e', (e.gap_inf_le ..).trans_lt (by linarith)⟩
  map h ε p := let ⟨e, a⟩ := h ε p; ⟨_, (e.gap_map_le ..).trans_lt a⟩
  comap h ε p := let ⟨e, a⟩ := h ε p; ⟨_, (e.gap_comap_le ..).trans_lt a⟩
  closed ι _ := isClosed_of_closure_subset fun X h ε p => by
    obtain ⟨Y, y, d⟩ := Metric.mem_closure_iff.1 h _ (half_pos p)
    obtain ⟨e, a⟩ := y _ (half_pos p)
    exact ⟨e, by linarith [e.gap_le_dist j T X Y]⟩
  perm_mem π _ h ε p := let ⟨e, a⟩ := h ε p; ⟨e.move π, by rwa [e.gap_move]⟩

theorem invariants_iff {j : SitedFieldEmbedding k Ω} {T : B → Λ → Ω.Sub Unit} {X : Ω.Sub ι} : invariants j T X ↔ ∀ ε > 0, ∃ e : Formula k B Λ ι, e.gap j T X < ε := .rfl

end Grand
