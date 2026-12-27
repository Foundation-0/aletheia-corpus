from pathlib import Path
s=Path('combined.py').read_text()
def sub(a,b):
 global s
 if s.count(a)!=1: raise RuntimeError(a)
 s=s.replace(a,b)
sub('def histogram(values):', '''def optimize_s8_embedding(s8, hist64, lam_opt=4):
    """Original entry point for the isolated eight-wire fit."""
    require(len(s8) == 68, "expected the S8 codebook")
    return optimize_embedding(s8, hist64, 8, lam_opt)


def histogram(values):''')
sub('optimize_embedding(s8, DORY_L3_DOWN_HIST64, 8)','optimize_s8_embedding(s8, DORY_L3_DOWN_HIST64)')
sub('    traces = {}','    traces = {}\n    boundary_traces = {}')
sub('                if label == "L3" and baseline == "sign_gray" and c == 4:', '''                if label == "L3" and baseline == "six_edge" and c in (3, 4):
                    expected = ["1.3860", "1.0780"] if c == 3 else ["1.0599", "0.7949"]
                    require(row[baseline] == expected, "matched boundary control")
                if label == "L3" and baseline == "sign_gray" and c == 4:''')
sub('        gray_ids = [i for j in range(64) for i in [j ^ (j >> 1)] for _ in range(hist[i])]', '''        gray_order = (j ^ (j >> 1) for j in range(64))
        gray_ids = [i for i in gray_order for _ in range(hist[i])]''')
i=s.index('            def trace_cost(');j=s.index('    require(traces[',i)
s=s[:i]+'''            key = f"{label}_{order}"
            traces[key] = {}
            boundary_traces[key] = {}
            for name in ("offset", "six", "eight"):
                w, width = arms[name]
                energy = 0
                ends = []
                for i, j in zip(ids, ids[1:]):
                    u, v = w[i], w[j]
                    es, ec, _ = pair_capacitive_metrics(u, v, width)
                    energy += es + 4 * ec
                    ends.append(((v & 1) - (u & 1), (v >> (width - 1)) - (u >> (width - 1))))
                # For c=4, tile the trace across groups with a fixed phase
                # shift in the transition sequence. Charge each seam once.
                shield = sum(l*l + r*r for l, r in ends)
                seam = sum((r - ends[(t + 127) % len(ends)][0]) ** 2 for t, (_, r) in enumerate(ends))
                traces[key][name] = energy * (17 if width == 6 else 9)
                boundary_traces[key][name] = [(energy + 4 * shield) * (17 if width == 6 else 13),
                                              (energy + 4 * seam) * 17]
''' +s[j:]
sub('"isolated_trace_totals": traces, "six_passes": six_passes}', '''"isolated_trace_totals": traces,
            "shield_and_adjacent_trace_totals": boundary_traces, "six_passes": six_passes}''')
sub('    return {\n        "s8_size": len(s8),', '''    require(fmt_dec(table_l3[4]["8w_s8_opt"]["AreaEDP"], 3) == "171.223", "area rounding")
    per_wire = table_l3[4]["6w_sgray"]["EDP_per_wire"] / table_l3[4]["8w_s8_opt"]["EDP_per_wire"]
    require(fmt_dec(per_wire, 4) == "3.3006", "per-wire rounding")
    return {
        "s8_size": len(s8),''')
sub('    results: Dict[str, Dict[str, int]] = {}','    results: Dict[str, Any] = {}')
sub('    # For M2, adding 1024 words rotates all banks by the same amount.', '''    # For M2, adding 1024 words rotates all banks by the same amount.''')
sub('    require(bank_ways(m2_skew, range(64, 64 * 33, 64)) == 2, "s=64 b=64 witness")','''    require(bank_ways(m2_skew, range(64, 64 * 33, 64)) == 2, "s=64 b=64 witness")
    require(bank_ways(m2_skew, range(0, 33 * 32, 33)) > 1, "arbitrary stride claim")''')
sub('    # B2. Verify linear O(L * r) scaling across L in {8, 52, 128, 256} at fixed rank r=8:', '    # B2. Count merge and condensation visits at fixed rank r=8.')
sub('    # Confirm strict O(L * r) linear bound: ops(256) <= 4 * ops(64-equiv) and <= 256 * (3 * 8 + 4)', '    # Sorting comparisons and rational bit complexity are not counted.')
sub('    # PART' if False else '# PART B: EXACT-Q RANK-r AFFINE / DiffEdge ZONOTOPE VERIFIER (0 FLOATS, O(L*r))','# PART B: EXACT-Q RANK-r AFFINE / DiffEdge ZONOTOPE VERIFIER')
sub('    # Separate pass-0 subspace probe z_pass0 = 1*eps_2 + (1/2)*eps_3 (2D pass-0 trunk)\n    # and orthogonal pass-1/2 thinking component z_think = 1*eps_4:', '    # Probe the supplied pass-0 leakage coefficient on a nonzero affine input.')
sub('    if len(layers) != 52:', '    if len(layers) != 52:')
sub('        require(zono_radius(z) == zono_radius(z) == 1, "lost generator")','        require((zono_radius(z), zono_radius(z)) == (1, 1), "lost generator")')
sub('    require(scaling_ops == {8: 88, 52: 880, 128: 2248, 256: 4552}, "operation counts")', '''    require(scaling_ops == {8: 88, 52: 880, 128: 2248, 256: 4552}, "operation counts")
    require(all(dory_pre_drift(i, False) + q(12288, 1 << 17) > 32768
                and dory_pre_drift(i, True) + q(12286, 1 << 17) < 32767
                for i in DORY_RAW_CENTS), "down projection limits")''')
sub('    print("WIRE_CONTROLS="', '''    print("CHECKER_REGRESSIONS=PASS ops_r8=" + json.dumps(pb["O_Lr_ops_r8"], sort_keys=True))
    print("WIRE_CONTROLS="''')
s=s.replace('l*l + r*r for l, r','left * left + right * right for left, right')
s=s.replace(' -69 weight in 8,192 -> lossless CTRL_0 SPIKE_ESCAPE',' -69 weight in 8,192 -> CTRL_0 SPIKE_ESCAPE')
for target in ('repo12/studies/tfp6-s8-weight-to-wire','repo57/studies/exact-q-zonotope-verifier'):
 Path(target,'verify_tfp6_s8_codesign.py').write_text(s)
