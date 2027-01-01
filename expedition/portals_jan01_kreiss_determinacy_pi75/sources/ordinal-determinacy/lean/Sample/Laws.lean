import Sample.Test

namespace VerificationMaster.Sample
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Propagation
variable {W D K L I J N U V T F G H A B C X Y S Q P R E M Z' i j a b x y z r s t p q u v w : Z}
set_option maxHeartbeats 1700000
open Exclusion Classical
open Descent

namespace Copy
variable (h : Copy D T K x M F)
include h

theorem check_eq (n : ℕ) (u : a ∈ Cantor D) (v : b ∈ Cantor D)
    (c : y ∈ Cantor D) (t : s ∈ CountableIn D (Cantor D)) :
    AE M fun i => (check (ev F i) (natZ n) a b y s ↔ check x (natZ n) a b y s) :=
  (h.eq _ (asked h.zf n u v c t)).mono h.m fun _ _ e => (test_ask n).symm.trans (e.trans (test_ask n))

theorem order (u : a ∈ Cantor D) (v : b ∈ Cantor D) :
    AE M fun i => (pt (ev F i) a ∈ pt (ev F i) b ↔ pt x a ∈ pt x b) := by
  simpa [check,lt,natZ_inj] using h.check_eq 0 u v u (empty_small h.zf)

theorem opposite (u : a ∈ Cantor D) (v : b ∈ Cantor D) 
    (e : neg x a b) : AE M fun i => neg (ev F i) a b := by
  have t : AE M fun i => (neg (ev F i) a b ↔ neg x a b) := by
    simpa [check,natZ_inj] using h.check_eq 1 u v u (empty_small h.zf)
  exact t.mono h.m fun _ _ r => r.mpr e

theorem across_ok (u : a ∈ Cantor D) (v : b ∈ Cantor D) (c : y ∈ Cantor D) 
    (e : across x a b y) : AE M fun i => across (ev F i) a b y := by
  have t : AE M fun i => (across (ev F i) a b y ↔ across x a b y) := by
    simpa [check,natZ_inj] using h.check_eq 3 u v c (empty_small h.zf)
  exact t.mono h.m fun _ _ r => r.mpr e

theorem down_ok (u : a ∈ Cantor D) (v : b ∈ Cantor D) (c : y ∈ Cantor D) 
    (e : down x a b y) : AE M fun i => down (ev F i) a b y := by
  have t : AE M fun i => (down (ev F i) a b y ↔ down x a b y) := by
    simpa [check,natZ_inj] using h.check_eq 4 u v c (empty_small h.zf)
  exact t.mono h.m fun _ _ r => r.mpr e

theorem void_ok (t : s ∈ CountableIn D (Cantor D)) (e : void x s) :
    AE M fun i => void (ev F i) s := by
  have w : (∅ : Z) ∈ Cantor D := mem_powers.mpr ⟨h.zf.empty,fun _ v => (notMem_empty _ v).elim⟩
  have u : AE M fun i => (void (ev F i) s ↔ void x s) := by
    simpa [check,natZ_inj] using h.check_eq 2 w w w t
  exact u.mono h.m fun _ _ r => r.mpr e

theorem agree (u : a ∈ Cantor D) (v : b ∈ Cantor D) (e : pt x a = pt x b) :
    AE M fun i => pt (ev F i) a = pt (ev F i) b := by
  refine ((h.good.and h.m (h.order u v)).and h.m (h.order v u)).mono h.m ?_
  rintro i _ ⟨⟨⟨k,_⟩,l⟩,r⟩
  have o := h.theta.2.1.mem (size_mem k)
  have a := (mem_sep.mp k).2
  exact (((o.mem (a _ u)).mem_trichotomous (o.mem (a _ v))).resolve_left
    (fun b => mem_irrefl _ (e ▸ (l.mp b)))).resolve_right fun b => mem_irrefl _ (e ▸ (r.mp b))

end Copy

end
end VerificationMaster.Sample
