import Lean
open Lean Elab Command
elab "#ax " ids:ident* : command => do
  for i in ids do
    let some n := (← getEnv).find? i.getId | logInfo m!"MISSING {i.getId}"; continue
    let ax ← liftCoreM (collectAxioms n.name)
    IO.println s!"{if ax.contains ``Classical.choice then "TAINT" else "ok   "} {n.name} {ax}"
#ax List.Pairwise.map List.pairwise_map List.Pairwise.filter List.filter_filter List.filter_congr List.append_of_mem List.mem_iff_append List.mem_append List.mem_map List.mem_filter List.mem_flatMap List.length_flatMap List.sum_append_nat List.sum_append List.Perm.length_eq List.Perm.map List.Perm.sum_nat List.perm_middle List.length_filter_add_length_filter_not List.length_eq_length_filter_add List.nodup_append List.pairwise_append List.pairwise_flatMap List.filter_eq_self List.mem_range List.nodup_range List.pairwise_lt_range List.length_range
#ax Nat.gcd_dvd_left Nat.gcd_dvd_right Nat.gcd.induction Nat.gcd_rec Nat.Coprime.dvd_of_dvd_mul_left Nat.le_of_dvd Nat.mod_add_div Nat.div_add_mod Nat.mod_add_mod Nat.add_mod_mod Nat.add_mod_right Nat.mod_eq_of_lt Nat.mod_mod Nat.add_mul_mod_self_left Nat.sub_add_cancel Nat.pow_succ Nat.pow_mul Nat.pow_add Nat.mul_pow Nat.add_mod Nat.mul_mod Nat.mod_lt Nat.add_mul_div_left Nat.dvd_mul Nat.add_sub_cancel Nat.sub_sub Nat.mul_sub Nat.sub_add_comm
#ax Fin.add_comm Fin.add_assoc Fin.sub_add_cancel Fin.add_sub_cancel Fin.sub_self Fin.zero_add Fin.add_zero Fin.sub_eq_zero_iff Fin.pred_succ Fin.succ_pred Fin.sub_sub_self Fin.exists_succ_eq Fin.cases Fin.sub_def Fin.add_def Fin.succ_ne_zero Fin.succ_inj
#ax Int.add_mul Int.mul_add Int.sub_mul Int.mul_sub Int.dvd_add Int.dvd_sub Int.dvd_mul_right Int.natCast_dvd_natCast Int.natAbs_dvd_natAbs Int.natAbs_mul Int.natAbs_natCast Int.emod_emod_of_dvd Int.sub_add_cancel Int.add_sub_cancel Int.dvd_trans Int.dvd_mul_left Int.pow_succ Int.natCast_pow Int.natCast_mul Int.natCast_add Int.add_left_comm Int.mul_left_comm Int.mul_assoc Int.neg_mul Int.dvd_neg Int.emod_emod_of_dvd Int.natCast_dvd Int.natAbs_pow Int.neg_add_cancel Int.add_right_cancel Int.add_neg_cancel_right Int.sub_self Int.sub_eq_add_neg Int.decidable_dvd Int.decEq Int.instDecidableDvd Int.dvd_iff_emod_eq_zero Int.emod_emod Int.neg_pow Int.pow_mul Int.mul_pow Int.emod_eq_zero_of_dvd
example (a b : Int) : Decidable (a ∣ b) := by infer_instance
set_option pp.explicit true in
#synth ∀ a b : Int, Decidable (a ∣ b)
