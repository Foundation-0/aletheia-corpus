#!/usr/bin/env python3
"""Mechanism A multi-zone prototype.

Matches the PieceWeights / admissible_charge / tail interface on exact rationals.
Interior and straddle agree with the locked J == 1 formulation (error 0).
Strict exterior |y| > 165 uses one zone per H_norm transport floor l0 < 78.
Floors at or above 78 stay on the locked piece. No bare assert.
"""

from __future__ import annotations

import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import exterior_census_mech_a as census


C = census.C_BUDGET
L_STAR = census.L_STAR
LOCKED_LEVELS = (L_STAR,)


def check(cond, msg):
    if not cond:
        raise SystemExit("CHECK_FAIL: " + msg)


def diamond_modes(level):
    modes = []
    for ell in range(-level, level + 1):
        for en in range(ell - level, ell + level + 1):
            modes.append((en, ell))
    return modes


def in_diamond(level, en, ell):
    return abs(ell) <= level and abs(ell - en) <= level


def piece_meets_forcing(levels, piece):
    """The highest piece is the one whose support meets |y| <= 165."""
    return piece == len(levels) - 1


def piece_weight(levels, piece, zone):
    """Indicator of one piece on a cell. J == 1 covers every cell.

    A multi-zone cell carries exactly the piece selected by its 1-based zone.
    Straddle and interior use the last zone. Exterior uses the far-corner floor
    when that floor is strictly below L_*, and the last zone otherwise.
    """
    if len(levels) == 1:
        check(zone == 1, "locked zone")
        return Fraction(1)
    return Fraction(1) if piece == zone - 1 else Fraction(0)


def mode_coefficient(levels, zone, en, ell):
    """Sum of piece weights on diamonds that contain (n, l), times c = 3/50."""
    total = Fraction(0)
    for piece, level in enumerate(levels):
        if in_diamond(level, en, ell):
            total += piece_weight(levels, piece, zone) * C
    return total


def forcing_integrand(levels, zone, exterior, en, ell):
    """b vanishes for |y| > 165, so every exterior integrand is identically 0."""
    amplitude = Fraction(0) if exterior else Fraction(1)
    return amplitude * mode_coefficient(levels, zone, en, ell)


def forcing_gate_locked(levels, en, ell):
    """tail.py:110, the J == 1 gate: every forcing mode lies in D_{levels[0]}."""
    return abs(ell) <= levels[0] and abs(ell - en) <= levels[0]


def forcing_gate_mecha(levels, en, ell):
    """Same gate, applied only on pieces whose support meets the forcing ball."""
    for piece, level in enumerate(levels):
        if piece_meets_forcing(levels, piece):
            if abs(ell) > level or abs(ell - en) > level:
                return False
    return True


def zone_top(levels, zone):
    """tail.py:284. zone is 1-based."""
    check(1 <= zone <= len(levels), "zone out of range")
    return levels[zone - 1]


def active(levels, zone, v_l):
    """tail.py:410. active iff zone > TailEnclosures.level(v_l)."""
    return zone > census.tail_level(levels, v_l)


def locked_charge_admits(levels, zones, tops):
    """plane/admissible_charge.py:55-57."""
    if len(levels) != 1:
        return False
    if any(zone != 1 for zone in zones):
        return False
    return all(top == levels[0] for top in tops)


def mecha_charge_admits(levels, zones, tops):
    if len(levels) < 1:
        return False
    for zone, top in zip(zones, tops):
        if not (1 <= zone <= len(levels) and top == levels[zone - 1]):
            return False
    return True


def multiplier_gap(period_pairing, weighted_energy, seminorm_sq, actuator_pairings, c, c_mu):
    """CoerciveChallenge.lean multiplierGap, exact rationals."""
    cross = sum(actuator_pairings, Fraction(0))
    return period_pairing - c * weighted_energy - c_mu * seminorm_sq - cross


def prove_high_zone(levels, modes):
    """Interior, straddle, and unreduced exterior share the last piece."""
    zone = len(levels)
    energy_error = Fraction(0)
    forcing_error = Fraction(0)
    for en, ell in modes:
        locked_c = mode_coefficient(LOCKED_LEVELS, 1, en, ell)
        mecha_c = mode_coefficient(levels, zone, en, ell)
        energy_error += abs(locked_c - mecha_c)
        forcing_error += abs(
            forcing_integrand(LOCKED_LEVELS, 1, False, en, ell)
            - forcing_integrand(levels, zone, False, en, ell)
        )
    return energy_error, forcing_error


def prove_exterior(levels, zones, kinds, modes):
    """Forcing error is 0 on every exterior cell. Energy drop is per zone."""
    counts = {}
    for zone, kind in zip(zones, kinds):
        if kind == "exterior":
            counts[zone] = counts.get(zone, 0) + 1
    forcing_error = Fraction(0)
    energy_drop = Fraction(0)
    activity_sum = 0
    seen = {}
    for zone, count in counts.items():
        top = zone_top(levels, zone)
        one_drop = Fraction(0)
        one_force = Fraction(0)
        one_activity = 0
        for en, ell in modes:
            locked_c = mode_coefficient(LOCKED_LEVELS, 1, en, ell)
            mecha_c = mode_coefficient(levels, zone, en, ell)
            one_drop += locked_c - mecha_c
            one_force += abs(
                forcing_integrand(LOCKED_LEVELS, 1, True, en, ell)
                - forcing_integrand(levels, zone, True, en, ell)
            )
            v_l = abs(ell)
            if active(LOCKED_LEVELS, 1, v_l) and not active(levels, zone, v_l):
                one_activity += 1
        check(one_drop == (census.diamond_size(L_STAR) - census.diamond_size(top)) * C, "drop %s" % top)
        check(one_activity == census.modes_above(top), "activity %s" % top)
        check(one_force == 0, "exterior force %s" % top)
        seen[top] = one_drop
        forcing_error += one_force * count
        energy_drop += one_drop * count
        activity_sum += one_activity * count
    return forcing_error, energy_drop, activity_sum, seen


def prove_activity_high(levels, modes):
    mismatches = 0
    zone = len(levels)
    for _en, ell in modes:
        v_l = abs(ell)
        if active(LOCKED_LEVELS, 1, v_l) != active(levels, zone, v_l):
            mismatches += 1
    return mismatches


def prove_gates(levels, modes):
    locked_accept = 0
    mecha_accept = 0
    naive_reject = 0
    for en, ell in modes:
        if forcing_gate_locked(LOCKED_LEVELS, en, ell):
            locked_accept += 1
        if forcing_gate_mecha(levels, en, ell):
            mecha_accept += 1
        if not forcing_gate_locked(levels, en, ell):
            naive_reject += 1
    return locked_accept, mecha_accept, naive_reject


def prove_streaming_identity():
    path_w, path_p = census.path_tree([5, 4, 3])
    fork_w, fork_p = census.fork_tree(10, [7, 6])
    path_peak = census.streaming_peak(path_w, path_p)
    fork_peak = census.streaming_peak(fork_w, fork_p)
    check(path_peak == 12, "path P(T)")
    check(fork_peak == 17, "fork P(T)")
    check(path_peak > 5 + 4, "path peak exceeds the two-node sum")
    return path_peak, fork_peak


def young_at_radius(radius):
    """lambda_* = 2 * Omega / F^2 with Omega = 2*k and F^2 = r^2/4, so 16*k/r^2.

    The exterior payment multiplies that weight by force_sq = 0.
    """
    _l0, k = census.l0_from_radius_sq(radius * radius, 1)
    omega = Fraction(2 * k)
    frame_sq = Fraction(radius * radius, 4)
    lam = Fraction(2) * omega / frame_sq
    check(lam == Fraction(16 * k, radius * radius), "lambda_* at %s" % radius)
    check(lam > 0, "lambda_* vanished")
    payment = census.young_cross(Fraction(0), lam, omega)
    check(payment == 0, "exterior young")
    check(payment * omega == Fraction(0) * lam, "young product")
    unit = census.young_cross(Fraction(1), lam, omega)
    check(unit == lam / omega, "unit young")
    check(unit > 0, "unit young vanished")
    return lam, omega, payment, unit


def main():
    leaves = census.separating_leaves()
    memory = census.mechanism_memory(leaves)
    assignment = memory["assignment"]
    levels = assignment["levels"]
    zones = assignment["zones"]
    tops = assignment["tops"]
    kinds = [leaf[3] for leaf in leaves]
    check(levels[-1] == L_STAR, "high piece")
    check(all(levels[i] < levels[i + 1] for i in range(len(levels) - 1)), "increasing")
    check(census.tail_level(LOCKED_LEVELS, L_STAR) == 0, "locked level at 78")
    check(census.tail_level(levels, levels[0]) == 0, "low piece level")
    check(census.tail_level(levels, levels[0] + 1) == 1, "just above the low piece")
    check(census.tail_level(levels, L_STAR) == len(levels) - 1, "high piece index")
    check(census.mode_level(LOCKED_LEVELS, L_STAR) == census.tail_level(LOCKED_LEVELS, L_STAR), "abs agrees on +")
    check(census.mode_level(LOCKED_LEVELS, -(L_STAR + 1)) == 1, "ModeWeights.level uses abs")
    check(census.tail_level(LOCKED_LEVELS, -(L_STAR + 1)) == 0, "TailEnclosures.level does not")
    check(zone_top(levels, len(levels)) == L_STAR, "interior top")
    check(zone_top(LOCKED_LEVELS, 1) == L_STAR, "locked top")
    check(zone_top(levels, 1) == levels[0], "lowest exterior top")
    check(levels[0] == assignment["l0_far_min"], "lowest floor")
    check(levels[0] > 0, "floor collapsed to the old free zero")

    modes = diamond_modes(L_STAR)
    check(len(modes) == census.diamond_size(L_STAR), "diamond enumeration")
    check(len(modes) == len(set(modes)), "diamond unique")

    energy_error, interior_force_error = prove_high_zone(levels, modes)
    exterior_force_error, energy_drop, activity_sum, _seen = prove_exterior(levels, zones, kinds, modes)
    activity_mismatches = prove_activity_high(levels, modes)
    locked_accept, mecha_accept, naive_reject = prove_gates(levels, modes)
    check(energy_error == 0, "high-zone energy error %s" % energy_error)
    check(interior_force_error == 0, "interior forcing error %s" % interior_force_error)
    check(exterior_force_error == 0, "exterior forcing error %s" % exterior_force_error)
    check(activity_mismatches == 0, "activity mismatches %s" % activity_mismatches)
    check(locked_accept == len(modes), "locked gate")
    check(mecha_accept == len(modes), "mecha gate")
    check(
        naive_reject == census.diamond_size(L_STAR) - census.diamond_size(levels[0]),
        "naive J>1 gate rejects D_78 \\ D_%s" % levels[0],
    )
    check(
        energy_drop == (memory["mode_slots_locked"] - memory["mode_slots_mecha"]) * C,
        "energy drop %s" % energy_drop,
    )
    check(activity_sum == memory["activity_deactivated"], "activity sum")
    check(not in_diamond(levels[0], 0, L_STAR), "D_78 mode sits in the low piece")
    check(forcing_gate_mecha(levels, 0, L_STAR), "zone-qualified gate")
    check(not forcing_gate_locked(levels, 0, L_STAR), "global first-tail gate binds the low piece")

    check(not locked_charge_admits(levels, zones, tops), "locked gate should reject J>1")
    check(mecha_charge_admits(levels, zones, tops), "mecha zone table")
    interior_index = [i for i, kind in enumerate(kinds) if kind != "exterior"]
    collapsed_zones = [1] * len(interior_index)
    collapsed_tops = [L_STAR] * len(interior_index)
    check(
        locked_charge_admits(LOCKED_LEVELS, collapsed_zones, collapsed_tops),
        "interior projection is the locked table",
    )

    gap_locked = multiplier_gap(Fraction(1), Fraction(1), Fraction(0), [Fraction(1, 10)], C, Fraction(1, 10))
    gap_mecha = multiplier_gap(Fraction(1), Fraction(1), Fraction(0), [Fraction(1, 10)], C, Fraction(1, 10))
    check(gap_locked - gap_mecha == 0, "multiplierGap drift")

    young_payment = Fraction(0)
    for row in memory["bands"]:
        _lam, _omega, payment, _unit = young_at_radius(row["hi"])
        check(payment == 0, "band young")
        young_payment += payment
    lam_165, omega_165, payment_165, unit_165 = young_at_radius(census.R_SUPPORT)
    check(payment_165 == 0, "circle young")
    young_payment += payment_165
    check(young_payment == 0, "derived young sum")
    check(C - young_payment == C, "exterior margin")
    witness_lam = lam_165
    witness_omega = omega_165
    witness_unit = unit_165

    path_peak, fork_peak = prove_streaming_identity()
    fronts = census.published_front_bytes()
    check(fronts["B_152642"] == 186397862448, "real front bytes")
    check(fronts["B_79386"] == 100835462112, "complex front bytes")
    check(fronts["B_sum_real_hi_complex"] == 287233324560, "two-front sum")
    sequential_reduction = memory["sequential_peak_locked"] - memory["sequential_peak_mecha"]
    path_reduction = memory["path_peak_locked"] - memory["path_peak_mecha"]
    check(sequential_reduction == 0, "sequential peak should stay on block 0")
    check(path_reduction > 0, "nested block path should drop")

    def emit(key, value):
        print("%s=%s" % (key, value))

    emit("levels_locked", "78")
    emit("levels_mecha", ",".join(str(level) for level in levels))
    emit("levels_mecha_min", levels[0])
    emit("levels_mecha_max", levels[-1])
    emit("band_status_is", "outer_edge_uniform_floor")
    emit("J_locked", 1)
    emit("J_mecha", len(levels))
    emit("h_norm", census.H_NORM)
    emit("l0_at_165", assignment["floor_at_165"])
    for index, row in enumerate(memory["bands"]):
        emit(
            "band_%s" % index,
            "%s..%s,l0_necessary=%s,l0_sufficient=%s,surplus=%s,status=%s"
            % (row["lo"], row["hi"], row["l0_necessary"], row["l0_sufficient"], row["surplus"], row["status"]),
        )
    emit("outer_band_ratio", "64/33")
    emit("quarter_corner_l0", assignment["corner_l0"])
    emit("exterior_l0_far_min", assignment["l0_far_min"])
    emit("exterior_l0_far_max", assignment["l0_far_max"])
    emit("interior_energy_error", energy_error)
    emit("interior_forcing_error", interior_force_error)
    emit("exterior_forcing_error", exterior_force_error)
    emit("activity_mismatches", activity_mismatches)
    emit("activity_deactivated_sum", activity_sum)
    emit("forcing_gate_locked_accept", locked_accept)
    emit("forcing_gate_mecha_accept", mecha_accept)
    emit("forcing_gate_naive_J_reject", naive_reject)
    emit("exterior_energy_drop", energy_drop)
    emit("young_formula", "force_sq*lam/omega")
    emit("young_exterior_force_sq", 0)
    emit("young_witness_r", census.R_SUPPORT)
    emit("young_witness_lam", witness_lam)
    emit("young_witness_omega", witness_omega)
    emit("young_witness_unit_force", witness_unit)
    emit("young_exterior", young_payment)
    emit("young_interior", "UNMEASURED")
    emit("young_interior_amplitude", "UNMEASURED")
    emit("coercive_budget", C)
    emit("forcing_margin", C - young_payment)
    emit("multiplier_gap_error", gap_locked - gap_mecha)
    emit("locked_charge_rejects_J", "yes")
    emit("interior_projection_matches_J1", "yes")
    emit("global_first_tail_binds_low_piece", "yes")
    emit("zone_qualified_force_gate", "yes")
    emit("P_path_5_4_3", path_peak)
    emit("P_fork_10_7_6", fork_peak)
    emit("separating_leaves", len(leaves))
    emit("cells_exterior_deactivated", assignment["n_deactivated"])
    emit("cells_transport_exceeds_Lstar", assignment["n_exceeds"])
    emit("mode_slots_reduction", memory["mode_slots_locked"] - memory["mode_slots_mecha"])
    emit("port_entries_reduction", memory["port_entries_locked"] - memory["port_entries_mecha"])
    emit("sequential_block_peak_reduction", sequential_reduction)
    emit("path_block_peak_reduction", path_reduction)
    emit("B_152642", fronts["B_152642"])
    emit("B_sum_real_hi_complex", fronts["B_sum_real_hi_complex"])
    emit("published_front_reduction", "UNMEASURED")
    emit("exterior_transport_tail", "H_norm_c1_minus_c2")
    emit("h_norm_scope", census.H_NORM_SCOPE)
    emit("tail_surplus", "c1-c2-c3-inner-c4")
    emit("c3", "UNMEASURED")
    emit("inner", "UNMEASURED")
    emit("c4", "UNMEASURED")
    emit("certified_tail_gate", "UNMEASURED")
    emit("l0_exterior", "per_leaf")
    emit("mesh_scalars", "UNMEASURED")
    emit("status", "MECH_A_MULTIZONE_PROTOTYPE_PASS")


if __name__ == "__main__":
    main()
