from pathlib import Path
import re
s=Path('original.py').read_text()
s=s.replace("import hashlib","import hashlib\nimport math")
def sub(a,b):
 global s
 if s.count(a)!=1: raise RuntimeError(a)
 s=s.replace(a,b)
def section(a,b,new):
 global s
 i=s.index(a); j=s.index(b,i)
 s=s[:i]+new+s[j:]
sub("from dataclasses import dataclass","from dataclasses import dataclass, replace")
i=s.index('# All 23 real cached')
j=s.index('# ===',i)
raw=re.findall(r"    \((\d+), (\d+), (\d+)\),",s[i:j])
if len(raw)!=23: raise RuntimeError(raw)
s=s[:i]+'''# Unpeeled S_l1 from the BF16 source certificate, rounded to cents.
# Each value already includes K/2^17 at K=12288 and amplitude 160.
DORY_RAW_CENTS = {
'''+''.join(f'    {l}: {v},\n' for l,v,_ in raw)+'''}
DORY_FULL_ATTENTION = (5, 12, 19, 26, 33, 42)


def dory_pre_drift(layer: int, peeled: bool) -> Fraction:
    if layer in DORY_RAW_CENTS:
        # Upper end of the rounding bin, then undo the original drift.
        # Retain the full row norm even when two terms are removed.
        raw = Fraction(DORY_RAW_CENTS[layer], 100) + Fraction(1, 200)
        return (raw - Fraction(12288, 1 << 17)) * Fraction(24 if peeled else 160, 160)
    # Family envelopes from the peer audit, padded by one display unit.
    # Both include the smaller RMSNorm control (1240.402).
    return Fraction(538898 if layer in DORY_FULL_ATTENTION else 640144, 100)


'''+s[j:]
section('    """Fail-closed bounded difference','    for _ in range(max_passes):','''    """Classify feasibility separately from the budget for tightening spans."""
    require(type(max_passes) is int and max_passes >= 1, "max_passes must be >= 1")
    cur = list(spans)
    edges = tuple(edges)  # repeated passes must see the same constraints
    n = len(cur)
    if any(not isinstance(iv, QInterval) for iv in cur):
        return ("CONFLICT", cur)
    if any(not isinstance(e, DiffEdge) or type(e.src) is not int or type(e.dst) is not int
           or not (0 <= e.src < n and 0 <= e.dst < n) or not isinstance(e.bound_q, Fraction)
           for e in edges):
        return ("CONFLICT", cur)

    # Bellman-Ford with a zero reference node for both interval endpoints.
    # A relaxation on pass |V| proves infeasibility, even for very wide spans.
    arcs = [(e.dst, e.src, e.bound_q) for e in edges]
    arcs.extend((n, i, iv.hi) for i, iv in enumerate(cur))
    arcs.extend((i, n, -iv.lo) for i, iv in enumerate(cur))
    distance = [Fraction(0)] * (n + 1)
    for _ in range(n + 1):
        changed = False
        for u, v, cost in arcs:
            candidate = distance[u] + cost
            if candidate < distance[v]:
                distance[v] = candidate
                changed = True
        if not changed:
            break
    else:
        return ("CONFLICT", cur)

''')
sub('''            if not (0 <= e.src < len(cur) and 0 <= e.dst < len(cur)):
                return ("CONFLICT", cur)
''','')
sub('''        prev_id = -1
        for sid, coeff in self.terms:
            if not isinstance(sid, int)''','''        # Freeze both levels. Validation must not consume a one-shot iterator
        # or retain a caller's mutable terms after checking them.
        object.__setattr__(self, "terms", tuple((sid, g) for sid, g in self.terms))
        prev_id = -1
        for sid, coeff in self.terms:
            if type(sid) is not int''')
sub('    tx, ty = x.terms, y.terms','''    tx, ty = x.terms, y.terms
    if noise_amp > 0 and noise_sym is not None:
        # Test before zero slopes or cancellation remove an input symbol.
        if type(noise_sym) is not int or noise_sym < 0 or any(sid == noise_sym for sid, _ in tx + ty):
            raise ValueError("noise symbol must be fresh")''')
sub('    diff_z, _ = zono_affine_comb','''    if not isinstance(bound_q, Fraction):
        raise TypeError("difference bound must be a Fraction")
    diff_z, _ = zono_affine_comb''')
sub('    iv = zono_interval(x)\n    a, b', '''    if type(fresh_sym) is not int or fresh_sym < 0:
        raise ValueError("invalid fresh symbol")
    iv = zono_interval(x)
    a, b''')
sub('    VALID = "Valid"','''    VALID = "Valid"
    INVALID_STACK = "InvalidStack"
    INVALID_SPEC = "InvalidSpec"''')
sub('    """Zero-search O(L * r) end-to-end verifier across all 52 layers of Dory 2.0 4B."""','''    """Check an ordered 52-layer certificate against the supplied profile."""
    layers = tuple(layers)
    if len(layers) != 52:
        return False, ZonoCertErr.INVALID_STACK, {"count": len(layers)}
    if (type(max_rank) is not int or max_rank < 0
            or not isinstance(gamma_t3_q, Fraction) or not isinstance(lam_h_t3_q, Fraction)
            or gamma_t3_q <= 0 or lam_h_t3_q < 0):
        return False, ZonoCertErr.INVALID_SPEC, {}''')
sub('    for spec in layers:\n        if spec.layer_idx in seen_layers:', '''    for pos, spec in enumerate(layers):
        if not isinstance(spec, DoryLayerCertSpec) or type(spec.layer_idx) is not int:
            return False, ZonoCertErr.INVALID_SPEC, {"position": pos}
        if spec.layer_idx in seen_layers:''')
sub('        seen_layers.add(spec.layer_idx)','''        if spec.layer_idx != pos:
            return False, ZonoCertErr.INVALID_STACK, {"position": pos}
        seen_layers.add(pos)
        down = pos in DORY_RAW_CENTS
        scalars = (spec.step_scale_q, spec.quant_eta_l2_q, spec.ane_dot_bound_q,
                   spec.pass0_leak_coeff_q, spec.claimed_diff_bound_q)
        if (spec.is_mlp_down is not down or spec.in_recurrent_loop is not (14 <= pos <= 37)
                or type(spec.peel2_enabled) is not bool or type(spec.in_dead_branch) is not bool
                or type(spec.k_acc_dim) is not int or spec.k_acc_dim != (12288 if down else 3072)
                or not all(isinstance(q, Fraction) for q in scalars)
                or not isinstance(spec.claimed_stream_iv, QInterval)
                or spec.quant_eta_l2_q < 0
                or spec.ane_dot_bound_q < dory_pre_drift(pos, spec.peel2_enabled)):
            return False, ZonoCertErr.INVALID_SPEC, {"layer": pos}''')
sub('''        # 4. Recurrent loop core (L14..L37) pass-0 zero-leakage invariant:
        if spec.in_recurrent_loop:''','''        # 4. A pass-0 leak is invalid even outside the recurrent core.
        if spec.in_recurrent_loop or spec.pass0_leak_coeff_q != 0:''')
sub('            "max_ane_q15_16_acc": fmt_dec(max_ane_acc, 2),','''            "max_ane_q15_16_acc": fmt_dec(max_ane_acc, 2),
            "max_ane_q15_16_acc_exact": str(max_ane_acc),''')
section('    # B4.', '    eta_tfp6 =', '''    # B4. The input profile consists of 23 down projections and 29 attention layers.
    require(len(DORY_RAW_CENTS) == 23, "expected 23 MLP down_proj layers")
''')
sub('is_down = l_idx in down_map','is_down = l_idx in DORY_RAW_CENTS')
section('            if is_down:\n                raw_x100', '            specs.append(','''            dot_b = dory_pre_drift(l_idx, use_peel2)
            k_dim = 12288 if is_down else 3072
''')
sub('        loop_leak_q: Fraction = Fraction(0),\n','')
sub('pass0_leak_coeff_q=loop_leak_q if in_loop else Fraction(0)','pass0_leak_coeff_q=Fraction(0)')
section('    # KG4:', '    kills += 1', '''    # KG4: Inject the reported leak at L11 alone, outside the loop.
    bad_s4 = make_dory52_specs()
    bad_s4[11] = replace(bad_s4[11], pass0_leak_coeff_q=Fraction(2121, 10000))
    ok_k, err_k, detail = verify_dory_52_layer_stack(bad_s4)
    require(not ok_k and err_k is ZonoCertErr.PASS0_LEAKAGE_DETECTED and detail["layer"] == 11,
            "KG4 ridge pass-0 leak escaped")
''')
section('    # Exact range of x^2', '    z_asym =', '''    require(zono_interval(z_sq1) == QInterval(Fraction(0), Fraction(1)), "unit square")
''')
sub('    # B5.', '''    verify_checker_regressions(make_dory52_specs(), cert52, scaling_ops)

    # B5.''')
sub('def verify_part_b_zonotope_and_dory52()', Path('regress_b.txt').read_text()+'def verify_part_b_zonotope_and_dory52()')
Path('with_b.py').write_text(s)
