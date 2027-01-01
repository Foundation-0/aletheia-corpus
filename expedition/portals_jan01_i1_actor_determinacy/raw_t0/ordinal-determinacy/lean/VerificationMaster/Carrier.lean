import VerificationMaster.Predicate
import TransportZF

namespace VerificationMaster
noncomputable section
open ZFSet UniversalDet SieveTransport
open scoped Cardinal
variable {Ω : Cardinal.{0}} {D W K : Z}

theorem countable_iff : Sieve.countable World W ↔ (W : Set Z).Countable := by
  rw [countable,←Set.countable_coe_iff,←Cardinal.mk_le_aleph0_iff]
  change W.card ≤ ℵ₀ ↔ Cardinal.mk W ≤ _
  rw [cardinalMk_coe_sort,←Cardinal.lift_le.{1} (a := W.card),Cardinal.lift_aleph0]

theorem ctm_iff :
    Sieve.ctm World W ↔ (W : Set Z).Countable ∧ ModelsZFC W := by
  rw [Sieve.ctm,countable_iff,zfc_iff]
  exact and_congr_right fun _ => ⟨And.right,fun m => ⟨m.1.trans,m⟩⟩

theorem both (j : Integration.Joint Ω D K W) :
    Sieve.ctm World W ∧ Sieve.countable World D ∧
    Sieve.ZF (Sieve.inside D) ∧ Sieve.DC (Sieve.inside D) ∧
    Sieve.listClosure (Sieve.inside W) (Sieve.inside D) :=
  ⟨ctm_iff.mpr ⟨j.countable,j.zfc⟩,countable_iff.mpr j.innerCountable,
    zf_iff.mpr j.zf,(dc_iff j.zf).mpr j.dc,lists j⟩

end
end VerificationMaster
