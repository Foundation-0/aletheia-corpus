import UniversalDet.SeedSupply
import UniversalDet.LimitOrder

/-! Choosing the least successful ordinal for the actual first-order
successor rule, uniformly over all generics of the earlier prefix. -/
namespace UniversalDet.Seed
open ZFSet Iteration Limit Forcing
noncomputable section
variable {D M N P R t g K B : Z} {δ θ γ : Ord} {j : Z → Z} {α : Type}

theorem Link.permit (a : Link D M N δ θ j) (cnt : (D : Set Z).Countable)
    (b : Base D P R) (hp : P.rank < δ) (hr : R.rank < δ)
    (gen : Generic D P R g) (hg : γ.toZFSet ∈ D) (lt : γ < δ)
    (level : Rows.Level (extension D g) γ) :
    Permit (extension D g) γ.toZFSet δ.toZFSet := by
  have p := a.low b.order.conditions hp
  have r := a.low b.order.order hr
  have small : Base M P R := ⟨a.critical.source,(laws b.order).order p r⟩
  have s := a.prepared
  have sub := a.outer.trans _ a.left
  have u := down_generic sub gen
  have hsub := small.ground u
  have g' : Generic N P R g := down_generic (a.outer.trans _ a.right) gen
  have c : (N : Set Z).Countable := cnt.mono (a.outer.trans _ a.right)
  have e := same_order a.leftCut small b gen
  have h := a.low hg ((Ordinal.rank_toZFSet _).trans_lt lt)
  have l := (Rows.elementary (small.zf u) (b.zf gen) e (hsub h)).mpr level
  have next := s.next c small hp hr g' lt l
  have hd := hsub a.critical.high
  have ok := (permit_iff (small.zf u) (extension_countable (cnt.mono sub) g)
    (hsub h) (Ordinal.omega0_pos.trans level.infinite) hd).mpr ⟨lt,next⟩
  exact ((permit_code 0 1).transfer e (small.zf u).trans (b.zf gen).trans
    ![γ.toZFSet,δ.toZFSet] (by intro i; fin_cases i; exact hsub h; exact hd)).mp ok

def permitForm : Form (Fin 2) := (permit_code (0 : Fin 2) 1).choose

def Eligible (D P R t K B : Z) := Rows.Two permitForm D P R t K B

def Chosen (D P R t K B : Z) :=
  Eligible D P R t K B ∧ ∀ C ∈ B, ¬ Eligible D P R t K C

theorem eligible_code (p r t k b : α) :
    Expressible (fun M v => Eligible M (v p) (v r) (v t) (v k) (v b)) :=
  Rows.two_code permitForm p r t k b

theorem chosen_code (p r t k b : α) :
    Expressible (fun M v => Chosen M (v p) (v r) (v t) (v k) (v b)) := by
  apply Expressible.conj (eligible_code p r t k b)
  apply Expressible.boundedAll
  apply Expressible.neg
  apply eligible_code

theorem eligible_iff (b : Base D P R) (ht : IsTop P R t)
    (hom : RelativeHomogeneous D P R {t}) (gen : Generic D P R g)
    (hk : K ∈ D) (hb : B ∈ D) : Eligible D P R t K B ↔ Permit (extension D g) K B := by
  have v : InModel (extension D g) ![K,B] := by
    intro i; fin_cases i; exact b.ground gen hk; exact b.ground gen hb
  exact (Rows.two_iff b ht hom gen hk hb permitForm).trans
    ((permit_code (0 : Fin 2) 1).choose_spec _ (b.zf gen).trans _ _ v)

theorem choose (s : Supply D) (cnt : (D : Set Z).Countable)
    (b : Base D P R) (ht : IsTop P R t) (hom : RelativeHomogeneous D P R {t})
    (gen : Generic D P R g) (hg : γ.toZFSet ∈ D) (level : Rows.Level (extension D g) γ) :
    ∃! B, B ∈ D ∧ Chosen D P R t γ.toZFSet B := by
  have m := b.model
  have mx {a b : Ord} (ha : a.toZFSet ∈ D) (hb : b.toZFSet ∈ D) :
      (max a b).toZFSet ∈ D := by
    rcases le_total a b with le|le
    · rwa [max_eq_right le]
    · rwa [max_eq_left le]
  obtain ⟨δ,high,M,N,θ,j,a⟩ := s _ (mx hg (mx (m.rankOrdinal b.order.conditions)
    (m.rankOrdinal b.order.order)))
  obtain ⟨lt,h⟩ := max_lt_iff.mp high
  obtain ⟨hp,hr⟩ := max_lt_iff.mp h
  have e := a.permit cnt b hp hr gen hg lt level
  have hd := m.trans _ a.left a.critical.high
  have ok := (eligible_iff b ht hom gen hg hd).mpr e
  obtain ⟨B,⟨hb,k⟩,min⟩ := ZFSet.mem_wf.has_min {B | B ∈ D ∧ Eligible D P R t γ.toZFSet B}
    ⟨_,hd,ok⟩
  refine ⟨B,⟨hb,k,fun C hc d => min C ⟨m.trans _ hb hc,d⟩ hc⟩,?_⟩
  rintro C ⟨hc,q,r⟩
  have ob := Search.Code.Listing.ordinal_iff.mp ((eligible_iff b ht hom gen hg hb).mp k).1
  have oc := Search.Code.Listing.ordinal_iff.mp ((eligible_iff b ht hom gen hg hc).mp q).1
  rcases oc.mem_trichotomous ob with h|h|h
  · exact (min C ⟨hc,q⟩ h).elim
  · exact h
  · exact (r _ h k).elim

theorem Chosen.result (s : Chosen D P R t γ.toZFSet B) (cnt : (D : Set Z).Countable)
    (b : Base D P R) (ht : IsTop P R t) (hom : RelativeHomogeneous D P R {t})
    (gen : Generic D P R g) (hg : γ.toZFSet ∈ D) (pos : 0 < γ) (hb : B ∈ D) :
    B.rank.toZFSet = B ∧ γ < B.rank ∧ CardinalIn (extension D g) B.rank ∧
      RegularBound (extension D g) B.rank ∧
      ∀ h, Generic (extension D g) (Columns.order (extension D g) γ B.rank)
        (Search.Code.Collapse.reverse (Columns.order (extension D g) γ B.rank)) h →
        Rows.Level (extension (extension D g) h) B.rank := by
  have e := (eligible_iff b ht hom gen hg hb).mp s.1
  have eq := (Search.Code.Listing.ordinal_iff.mp e.1).toZFSet_rank_eq
  refine ⟨eq,(permit_iff (b.zf gen) (extension_countable cnt g)
    (b.ground gen hg) pos (b.ground gen (b.model.rankOrdinal hb))).mp ?_⟩
  rwa [eq]

end
end UniversalDet.Seed
