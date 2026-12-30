#!/usr/bin/env python3
"""Generate the Lean certificate module CertData.lean from the verified sweep data.

Selects every sweep cell that (a) strictly improves the live codetables.de upper
bound and (b) whose exclusions are ALL pure Hermitian-rank-split ("hsplit")
certificates, i.e. unconditional (no extension-lemma dependency on external
table cells).  Emits one `cellOK ... = true` theorem per excluded distance,
kernel-checked by `decide +kernel`, plus the semantic corollary via
`cellOK_semantic`.

Run from the lean/ directory:  python3 gen_certs.py [outfile]
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)


def load():
    rows = [json.loads(l) for l in open(os.path.join(ROOT, "trackB/hsplit_sweep_results.jsonl"))]
    live = json.load(open(os.path.join(ROOT, "trackB/live_codetables_all.json")))
    return rows, live


def fmt_xs(n, d, xs):
    full = list(range(d, n + 1))
    even = [x for x in full if x % 2 == 0]
    if xs == full:
        return f"fullXs {n} {d}"
    if xs == even:
        return f"evenXs {n} {d}"
    return "[" + ", ".join(str(x) for x in xs) + "]"


def gen_case(n, k, d, idx, c):
    cert = c["cert"]
    ic = cert["int"]
    M = 4 ** k
    xs = cert["xs"]
    js = sorted((int(j), v) for j, v in ic["Z"].items())
    Y, P, Q = ic["Y"], ic["P"], ic["Q"]
    if "h" in c:
        s = c["S"]
        slo = shi = s
        # faithfulness checks against the verified sweep semantics
        if cert["B0"] is None:
            assert P == 0 and Q == 0, "all-even case must have P=Q=0"
            assert xs == [x for x in range(d, n + 1) if x % 2 == 0], "all-even xs"
            assert s == M - 1, "all-even S = M-1"
        else:
            assert cert["B0"] == s and cert["B1"] == M - 1 - s, "equality form bounds"
            assert xs == list(range(d, n + 1)), "equality form xs"
    else:
        slo, shi = c["S_lo"], c["S_hi"]
        assert cert["B0"] == shi and cert["B1"] == M - 1 - slo, "interval form bounds"
        assert xs == list(range(d, n + 1)), "interval form xs"
    assert c["status"] == "infeasible", f"unexpected status {c['status']}"
    js_s = ", ".join(f"({j}, {v})" for j, v in js)
    return (
        f"def case_{n}_{k}_d{d}_{idx} : LP := {{\n"
        f"  n := {n}, M := {M}, xs := {fmt_xs(n, d, xs)},\n"
        f"  slo := {slo}, shi := {shi},\n"
        f"  js := [{js_s}],\n"
        f"  Y := {Y}, P := {P}, Q := {Q} }}\n"
    )


def main():
    out_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "CertData.lean")
    only = set()
    if len(sys.argv) > 2:
        only = {tuple(map(int, a.split(","))) for a in sys.argv[2].split(";")}
    rows, live = load()
    cells = []
    for r in sorted(rows, key=lambda r: (r["n"], r["k"])):
        if not r.get("improved"):
            continue
        key = (r["n"], r["k"])
        if only and key not in only:
            continue
        meths = {e["method"] for e in r["exclusions"]}
        if meths != {"hsplit"}:
            continue  # extension-dependent cells are not unconditional
        L = live[f"{r['n']},{r['k']}"]
        assert r["new_hi"] < L["hi"], "must strictly beat live"
        cells.append((r, L))
    lines = []
    lines.append("import LPPart\n")
    lines.append("/-!")
    lines.append("Exact integer Farkas certificates for quaternary Hermitian-rank-split")
    lines.append("LP exclusions, generated from the independently verified sweep data.")
    lines.append("Each theorem `cell_n_k_d<d>` is kernel-checked by `decide +kernel`:")
    lines.append("every case certificate satisfies `certOK` (dual feasibility with")
    lines.append("strictly negative objective) and the cases cover every Hermitian")
    lines.append("rank `h` in `[k - n/2, k]`.  The corollary `noCode_n_k_d<d>` applies")
    lines.append("`cellOK_semantic`: no weight distribution of a linear `[n,k,>=d]_4`")
    lines.append("code of any Hermitian rank in range can exist.")
    lines.append("-/\n")
    lines.append("set_option maxHeartbeats 0\n")
    ncells = 0
    nexcl = 0
    for r, L in cells:
        n, k = r["n"], r["k"]
        tag = "N0 (already known in prior art)" if (n, k) == (116, 7) else "N1 unconditional"
        lines.append(f"/-! Cell [{n},{k}]_4: live d_UB = {L['hi']}, certified d_UB <= {r['new_hi']} ({tag}). -/")
        for e in r["exclusions"]:
            d = e["d"]
            assert e["method"] == "hsplit"
            # skip superseded/non-infeasible LP attempts (no certificate; they cover
            # no rank — exactly as the independent Python verifier treats them)
            cases = [c for c in e["cases"] if c["status"] == "infeasible"]
            assert cases, f"no infeasible cases at ({n},{k},{d})"
            for i, c in enumerate(cases):
                lines.append(gen_case(n, k, d, i, c))
            cname = f"cases_{n}_{k}_d{d}"
            lines.append(f"def {cname} : List LP := [" +
                         ", ".join(f"case_{n}_{k}_d{d}_{i}" for i in range(len(cases))) + "]\n")
            lines.append(f"theorem cell_{n}_{k}_d{d} : cellOK {n} {k} {d} {cname} = true := by")
            lines.append("  decide +kernel\n")
            lines.append(f"theorem noCode_{n}_{k}_d{d} : ∀ h, {k} - {n} / 2 ≤ h → h ≤ {k} → "
                         f"∀ A, ¬ DelsarteH {n} {k} {d} h A :=")
            lines.append(f"  cellOK_semantic {n} {k} {d} {cname} cell_{n}_{k}_d{d}\n")
            nexcl += 1
        ncells += 1
    with open(out_path, "w") as f:
        f.write("\n".join(lines))
    print(f"wrote {out_path}: {ncells} cells, {nexcl} exclusions")

    # Supplementary: the standalone [197,7] d=144 exclusion run.  This is NOT an
    # improvement over the live table (live d_UB is already 143); it is emitted
    # as an independent confirmation of the live bound, clearly labeled as such.
    supp_path = os.path.join(ROOT, "trackB/hsplit_197_7_144.json")
    if os.path.exists(supp_path) and not only:
        supp = json.load(open(supp_path))[0]
        n, k, d = supp["n"], supp["k"], supp["d"]
        assert (n, k, d) == (197, 7, 144) and supp["verdict"] == "EXCLUDED"
        extra = []
        extra.append(f"/-! Supplementary cell [{n},{k}]_4 at d = {d}: independent confirmation")
        extra.append("of the LIVE upper bound d_UB = 143 (NOT an improvement over the live")
        extra.append("table; the live bound already excludes d = 144). -/")
        cases = [c for c in supp["cases"] if c["status"] == "infeasible"]
        for i, c in enumerate(cases):
            extra.append(gen_case(n, k, d, i, c))
        cname = f"cases_{n}_{k}_d{d}"
        extra.append(f"def {cname} : List LP := [" +
                     ", ".join(f"case_{n}_{k}_d{d}_{i}" for i in range(len(cases))) + "]\n")
        extra.append(f"theorem cell_{n}_{k}_d{d} : cellOK {n} {k} {d} {cname} = true := by")
        extra.append("  decide +kernel\n")
        extra.append(f"theorem noCode_{n}_{k}_d{d} : ∀ h, {k} - {n} / 2 ≤ h → h ≤ {k} → "
                     f"∀ A, ¬ DelsarteH {n} {k} {d} h A :=")
        extra.append(f"  cellOK_semantic {n} {k} {d} {cname} cell_{n}_{k}_d{d}\n")
        with open(out_path, "a") as f:
            f.write("\n".join(extra))
        print(f"appended supplementary cell ({n},{k}) d={d}")


if __name__ == "__main__":
    main()
