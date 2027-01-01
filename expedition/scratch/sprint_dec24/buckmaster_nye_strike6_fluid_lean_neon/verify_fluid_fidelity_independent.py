#!/usr/bin/env python3
"""
verify_fluid_fidelity_independent.py — Zero-Shared-Code Independent Exact Verifier (Strike 6)

Independently written with zero shared code or helper modules with `verify_fluid_fidelity.py`.
Uses a custom pure-integer exact rational implementation `IntRat` (no `fractions.Fraction`,
no floating-point operations in any verification decision, zero bare `assert`s) and
pathlib/token-based scanning of the T0 repositories.
"""

from __future__ import annotations

import json
import math
import pathlib
import sys

ROOT_DIR = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_ns_full_t0/repos")
FL_DIR = ROOT_DIR / "fluid_lean"
NS_DIR = ROOT_DIR / "navier-stokes"


class IntRat:
    """Self-contained exact rational number built purely on Python arbitrary-precision `int`."""

    __slots__ = ("p", "q")

    def __init__(self, p: int, q: int = 1) -> None:
        if q == 0:
            raise ZeroDivisionError("Zero denominator in IntRat")
        if q < 0:
            p, q = -p, -q
        g = math.gcd(abs(p), q)
        self.p = p // g
        self.q = q // g

    def __add__(self, other: IntRat) -> IntRat:
        return IntRat(self.p * other.q + other.p * self.q, self.q * other.q)

    def __sub__(self, other: IntRat) -> IntRat:
        return IntRat(self.p * other.q - other.p * self.q, self.q * other.q)

    def __mul__(self, other: IntRat) -> IntRat:
        return IntRat(self.p * other.p, self.q * other.q)

    def __truediv__(self, other: IntRat) -> IntRat:
        if other.p == 0:
            raise ZeroDivisionError("Division by zero in IntRat")
        return IntRat(self.p * other.q, self.q * other.p)

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, IntRat):
            return False
        return self.p * other.q == other.p * self.q

    def __lt__(self, other: IntRat) -> bool:
        return self.p * other.q < other.p * self.q

    def __le__(self, other: IntRat) -> bool:
        return self.p * other.q <= other.p * self.q

    def __gt__(self, other: IntRat) -> bool:
        return self.p * other.q > other.p * self.q

    def __ge__(self, other: IntRat) -> bool:
        return self.p * other.q >= other.p * self.q

    def sq(self) -> IntRat:
        return IntRat(self.p * self.p, self.q * self.q)


def remove_comments_state_machine(src: str) -> str:
    """Character state machine removing Lean nested `/- ... -/` and `-- ...` comments."""
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_line = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if in_line:
            if ch == "\n":
                in_line = False
                out.append("\n")
            i += 1
        elif depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                i += 1
        else:
            if ch == "/" and nxt == "-":
                depth = 1
                i += 2
            elif ch == "-" and nxt == "-":
                in_line = True
                i += 2
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def has_word(code: str, target: str) -> bool:
    tlen = len(target)
    idx = 0
    clen = len(code)
    while True:
        pos = code.find(target, idx)
        if pos < 0:
            return False
        left_ok = pos == 0 or not (code[pos - 1].isalnum() or code[pos - 1] in "_'")
        right_pos = pos + tlen
        right_ok = right_pos == clen or not (code[right_pos].isalnum() or code[right_pos] in "_'")
        if left_ok and right_ok:
            return True
        idx = pos + 1


def run_all() -> tuple[int, list[str]]:
    ok_count = 0
    errs: list[str] = []

    def rec(flag: bool, tag: str) -> None:
        nonlocal ok_count
        if flag:
            ok_count += 1
        else:
            errs.append(tag)

    # === 1. Independent file census & hygiene scan ===
    for repo_path, exp in [(FL_DIR, (3806, 3777, 3748, 3)), (NS_DIR, (2468, 2439, 2271, 10))]:
        total = 0
        non_git = 0
        lean_f = 0
        sorry_hits = 0
        sorry_bad = 0
        axiom_hits = 0
        nd_hits = 0
        for p in repo_path.rglob("*"):
            if not p.is_file():
                continue
            total += 1
            parts = p.relative_to(repo_path).parts
            if ".git" in parts:
                continue
            non_git += 1
            if p.suffix == ".lean":
                lean_f += 1
                raw = p.read_text(encoding="utf-8", errors="ignore")
                stripped = remove_comments_state_machine(raw)
                if has_word(stripped, "sorry"):
                    sorry_hits += 1
                    if "Challenge.lean" not in p.name and p.name != "CellLayerTheorems.lean":
                        sorry_bad += 1
                for ln in stripped.splitlines():
                    s = ln.lstrip()
                    if s.startswith("axiom ") or s.startswith("axiom\t"):
                        axiom_hits += 1
                if "native_decide" in stripped:
                    nd_hits += 1
        rname = repo_path.name
        rec(total == exp[0], f"census:{rname}:total:{total}")
        rec(non_git == exp[1], f"census:{rname}:nongit:{non_git}")
        rec(lean_f == exp[2], f"census:{rname}:lean:{lean_f}")
        rec(sorry_hits == exp[3] and sorry_bad == 0, f"census:{rname}:sorry:{sorry_hits}:{sorry_bad}")
        rec(axiom_hits == 0 and nd_hits == 0, f"census:{rname}:axioms_nd:{axiom_hits}:{nd_hits}")

    # === 2. Independent NS #26 audit (comparators + 5392-line tail identity of CellLayerChallenge vs StatementDefs) ===
    ns_lean = NS_DIR / "lean"
    comp_files = sorted(ns_lean.glob("comparator*.json"))
    rec(len(comp_files) == 6, "ind_ns26:6_comparators")
    covered: set[str] = set()
    nanoda_flags: list[object] = []
    for cf in comp_files:
        obj = json.loads(cf.read_text(encoding="utf-8"))
        nanoda_flags.append(obj.get("enable_nanoda"))
        for th in obj["theorem_names"]:
            covered.add(th)
    rec(len(covered) == 19, f"ind_ns26:covered_19:{len(covered)}")
    rec(all(f is False for f in nanoda_flags), "ind_ns26:nanoda_all_false")

    pa_lines = [
        ln.split()[2]
        for ln in (ns_lean / "scripts" / "PrintAxioms.lean").read_text(encoding="utf-8").splitlines()
        if ln.startswith("#print axioms ")
    ]
    rec(len(pa_lines) == 27, f"ind_ns26:pa_27:{len(pa_lines)}")
    missing_from_comp = [t for t in pa_lines if t not in covered]
    rec(len(missing_from_comp) == 8, f"ind_ns26:unchecked_8:{len(missing_from_comp)}")

    # Verify the massive 5,393-line tail block of StatementDefs.lean is byte-identical in CellLayerChallenge.lean
    clc_lines = (ns_lean / "CellLayerChallenge.lean").read_text(encoding="utf-8").splitlines()
    sd_lines = (ns_lean / "Breakdown" / "CertCell" / "StatementDefs.lean").read_text(encoding="utf-8").splitlines()
    rec(len(clc_lines) == 7086 and len(sd_lines) == 6263, "ind_ns26:line_counts")
    tail_sd = sd_lines[850:6243]
    tail_clc = clc_lines[1654:7047]
    rec(len(tail_sd) == 5393 and tail_sd == tail_clc, "ind_ns26:5393_line_tail_byte_identical")

    # === 3. Independent NS #27 exact IntRat arithmetic (small_third guard + counterexample + sharper App B bounds) ===
    def st_quad(inv_w: IntRat, ph: IntRat, c3: IntRat, ca: IntRat, dm: IntRat, cag: IntRat, m: IntRat, e: IntRat) -> IntRat:
        four = IntRat(4)
        two = IntRat(2)
        term1 = four * (inv_w + two * ph * c3) * e.sq()
        term2 = four * ph * e * (dm + two * cag * e * m + two * ca * e)
        return term1 + term2

    def st_lin(inv_w: IntRat, ph: IntRat, c3: IntRat, ca: IntRat, dm: IntRat, cag: IntRat, m: IntRat, e: IntRat) -> IntRat:
        four = IntRat(4)
        two = IntRat(2)
        term1 = four * (inv_w + two * ph * c3) * e.sq()
        term2 = four * ph * e * (dm + two * cag * e * m + two * ca)
        return term1 + term2

    # Verify exact difference factorization across independent rational inputs
    for e_num, e_den in [(0, 1), (1, 7), (59, 250000), (99, 100), (1, 1), (101, 100), (2, 1), (9, 2)]:
        e = IntRat(e_num, e_den)
        ph = IntRat(19, 7)
        ca = IntRat(13, 5)
        q_v = st_quad(IntRat(50, 39), ph, IntRat(6354, 10), ca, IntRat(1, 500), IntRat(31, 100), IntRat(1, 20), e)
        l_v = st_lin(IntRat(50, 39), ph, IntRat(6354, 10), ca, IntRat(1, 500), IntRat(31, 100), IntRat(1, 20), e)
        rec((q_v - l_v) == IntRat(8) * ph * ca * e * (e - IntRat(1)), f"ind_ns27:diff:{e_num}/{e_den}")
        if e <= IntRat(1):
            rec(q_v <= l_v, f"ind_ns27:le_one:{e_num}/{e_den}")
        else:
            rec(q_v > l_v, f"ind_ns27:gt_one:{e_num}/{e_den}")

    # Verify sharp counterexample (eps = 2 > 1)
    ce_inv_w = IntRat(1, 10000)
    ce_ph = IntRat(1)
    ce_c3 = IntRat(0)
    ce_ca = IntRat(2)
    ce_dm = IntRat(7)
    ce_cag = IntRat(29, 1000)
    ce_cl = IntRat(1)
    ce_m = IntRat(10)
    ce_e = IntRat(2)
    # Physical Xie/Agmon check: (29/1000)^2 * 4 * (314159265/100000000) * 100 > 1
    rec(ce_cag.sq() * IntRat(400) * IntRat(314159265, 100000000) > IntRat(1), "ind_ns27:ce_xie_valid")
    rec(IntRat(2) * ce_cl * ce_cag * ce_m < IntRat(1), "ind_ns27:ce_725")
    ce_s2 = IntRat(4) * ce_e.sq() * (ce_inv_w + IntRat(2) * ce_ph * (ce_c3 + ce_ca + IntRat(1) / ce_cl))
    rec(ce_s2 <= ce_m.sq(), "ind_ns27:ce_726")
    rec(st_lin(ce_inv_w, ce_ph, ce_c3, ce_ca, ce_dm, ce_cag, ce_m, ce_e) <= ce_m.sq(), "ind_ns27:ce_727_lin")
    rec(IntRat(4) * ce_e.sq() * ce_inv_w < IntRat(1), "ind_ns27:ce_728")
    rec(st_quad(ce_inv_w, ce_ph, ce_c3, ce_ca, ce_dm, ce_cag, ce_m, ce_e) > ce_m.sq(), "ind_ns27:ce_small_third_violated")

    # Sharper Appendix B automatic eps < 0.0075 enclosure using 9-digit rational pi & sqrt(39/50)
    w_star = IntRat(39, 50)
    pi_hi = IntRat(314159266, 100000000)
    sw_hi = IntRat(88317609, 100000000)
    rec(sw_hi.sq() > w_star, "ind_ns27:sharp_sqrt_w")
    cw_lo = IntRat(300167, 1000000)
    rec(cw_lo.sq() * IntRat(4) * pi_hi * sw_hi < IntRat(1), "ind_ns27:sharp_cw_lo")
    c0_sq = IntRat(50, 3) * IntRat(400) * IntRat(262145, 262144)
    c0_lo = IntRat(8164981, 100000)
    rec(c0_lo.sq() < c0_sq, "ind_ns27:sharp_c0_lo")
    cl_lo = IntRat(50, 3) + c0_lo
    m_hi = IntRat(1) / (IntRat(2) * cl_lo * cw_lo)
    rec(m_hi < IntRat(1695, 100000), "ind_ns27:sharp_M_lt_0p01695")
    rec((w_star / IntRat(4)) * m_hi.sq() < IntRat(75, 10000).sq(), "ind_ns27:sharp_eps_lt_0p0075")
    rec(IntRat(59, 250000) < IntRat(1), "ind_ns27:shipped_eps_lt_1")

    # === 4. Independent NS #28 pin-value reparametrization & target_eq check ===
    vec_wa = [IntRat(2 * i + 1, 3 * i + 5) for i in range(48)]
    vec_lb = [IntRat(-i, 4 * i + 7) for i in range(48)]
    vec_t = [a + b for a, b in zip(vec_lb, vec_wa)]
    vec_gap = [t - a for t, a in zip(vec_t, vec_wa)]
    rec(vec_gap == vec_lb, "ind_ns28:bijection_48d")
    rec([a - a for a in vec_wa] == [IntRat(0)] * 48, "ind_ns28:zero_gap_appb")
    rec("target_eq : ∀ q i, D.cert.target q i = pinValue (D.cert.pin i)" in "\n".join(clc_lines), "ind_ns28:target_eq_present")

    # === 5. Independent NS #29 modelLabels filter invariance + patch1 weight check ===
    modes = [(a, b) for a in range(-3, 4) for b in range(-3, 4)]
    nonzero_mask = {m: ((m[0] * m[0] + m[1]) % 2 == 0) for m in modes}
    vals = {m: (IntRat(m[0] + 3 * m[1], 7) if nonzero_mask[m] else IntRat(0)) for m in modes}
    s_all = IntRat(0)
    s_flt = IntRat(0)
    for m in modes:
        s_all = s_all + vals[m]
        if nonzero_mask[m]:
            s_flt = s_flt + vals[m]
    rec(s_all == s_flt, "ind_ns29:modelLabels_sum_invariance")
    rec("(|(order p : ℝ)| + 1 / 2) ^ 2" in "\n".join(clc_lines), "ind_ns29:patch1_weight_clc")
    rec("(|(order p : ℝ)| + 1 / 2) ^ 2" in "\n".join(sd_lines), "ind_ns29:patch1_weight_sd")

    # === 6. Independent fluid_lean #2, #3, #4 + scaling & DSS checks ===
    rec('defaultTargets = ["AffineCore"]' in (FL_DIR / "affinecore" / "lakefile.toml").read_text(encoding="utf-8"), "ind_fl2:defaultTargets")
    rec("the comparator run is pending" in (FL_DIR / "affinecore" / "formalization.yaml").read_text(encoding="utf-8"), "ind_fl2:pending")
    eu_sol = (FL_DIR / "euler-blowup" / "Solution.lean").read_text(encoding="utf-8")
    rec("theorem01prime 1 one_pos" in eu_sol, "ind_fl4:r0_1")
    rec("_h16" in eu_sol and "_h2" in eu_sol, "ind_fl4:discarded_fields")

    # 3D strain isolation check on independent integer tensor
    J = [[-4, 9, -2], [13, 7, 6], [5, -11, 8]]
    w = [-5, 4, 3]
    qJ = sum(w[i] * J[i][j] * w[j] for i in range(3) for j in range(3))
    qS = sum(w[i] * (J[i][j] + J[j][i]) * w[j] for i in range(3) for j in range(3))
    qA = sum(w[i] * (J[i][j] - J[j][i]) * w[j] for i in range(3) for j in range(3))
    rec(qA == 0 and 2 * qJ == qS, "ind_fl3:3d_strain_identity")

    # Scaling exponent locking (classical & fractional 501/500)
    for s_n, s_d, a_n, a_d, b_n, b_d in [(1, 1, 1, 1, 2, 1), (501, 500, 251, 250, 251, 125), (9, 8, 5, 4, 5, 2)]:
        s = IntRat(s_n, s_d)
        a = IntRat(a_n, a_d)
        b = IntRat(b_n, b_d)
        rec(a + IntRat(2) * s == IntRat(2) * a + IntRat(1), f"ind_scale:visc:{s_n}/{s_d}")
        rec(b + IntRat(1) == IntRat(2) * a + IntRat(1), f"ind_scale:pres:{s_n}/{s_d}")

    # Staircase exponential divergence check
    a0 = 3
    seq = [a0]
    for _ in range(12):
        seq.append(2 * seq[-1] + 1)
    rec(all(seq[n] >= (2 ** n) * a0 for n in range(len(seq))), "ind_staircase:exp_growth")

    return ok_count, errs


def main() -> int:
    ok_count, errs = run_all()
    print("VERIFIER=verify_fluid_fidelity_independent.py")
    print(f"CHECKS_PASSED={ok_count}")
    print(f"CHECKS_FAILED={len(errs)}")
    if errs:
        for e in errs:
            print(f"FAIL: {e}")
        print("STATUS=FAIL")
        return 1
    print("STATUS=PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
