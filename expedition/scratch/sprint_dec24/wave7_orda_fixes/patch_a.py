from pathlib import Path
s=Path('with_b.py').read_text()
def sub(a,b):
 global s
 if s.count(a)!=1: raise RuntimeError(a)
 s=s.replace(a,b)
def section(a,b,new):
 global s
 i=s.index(a); j=s.index(b,i)
 s=s[:i]+new+s[j:]
section('"""Exact-Q Weight', 'from __future__', '''"""CPU checks of wire coding, shared memory and exact rational affine bounds.

Wire results depend on the transition order, code assignment and neighbours.
The bank simulation checks address offsets over a full period. The 52-step
certificate checks the supplied profile and assumptions without loading weights.
"""
''')
section('def optimize_s8_embedding(', '    order = sorted', '''def optimize_embedding(
    words: Sequence[int], hist64: Sequence[int], width: int, lam_opt: int = 4, *, boundary: bool = False,
) -> Tuple[List[int], List[int], int]:
    """Same greedy start and bounded pair-swap search for either bus width."""
    size = len(words)
    require(size in (64, 68) and len(set(words)) == size and len(hist64) == 64, "codebook size")
    e_mat = [[0] * size for _ in range(size)]
    for a, u in enumerate(words):
        for b, v in enumerate(words):
            es, ec, _ = pair_capacitive_metrics(u, v, width)
            if boundary:
                ec += boundary_switches(u, v, width)
            e_mat[a][b] = es + lam_opt * ec

''')
i=s.index('    order = sorted');j=s.index('def verify_part_a1')
s=s[:i]+s[i:j].replace('68','size').replace('len(spares) == 4','len(spares) == size - 64').replace("invalid S_8 bijection","invalid assignment")+Path("wire_helpers.txt").read_text()+s[j:]
sub('optimize_s8_embedding(s8, DORY_L3_DOWN_HIST64, lam_opt=4)','optimize_embedding(s8, DORY_L3_DOWN_HIST64, 8)')
sub('    def eval_stateless(words: Sequence[int], width: int, c_max: int, hist: Sequence[int], lam: int) -> Dict[str, Fraction]:','''    def eval_stateless(words, width, c_max, hist, lam, *, boundary=False, shield=False):
'''.rstrip())
sub('                es, ec, _ = pair_capacitive_metrics(ui, words[j], width)','''                es, ec, _ = pair_capacitive_metrics(ui, words[j], width)
                if boundary:
                    ec += boundary_switches(ui, words[j], width)''')
sub('"AreaEDP": edp * Fraction(width, 6)','"AreaEDP": edp * Fraction(width + int(shield), 6)')
sub('        "s8_size": len(s8),','''        "s8_size": len(s8),
        "controls": wire_controls(s8, w8_s8_opt, w6_offset, w6_sgray, [s8[i] for i in spares_l3], eval_stateless),''')
section('    # Verify that across ALL', '    for lam in (1, 2, 4, 6):','''    # Isolated, IID, fixed baseline mappings only.
''')
section('    # Optimize TFP6', '    assign_l3,', '''    # Fit on L3 only and transfer the same codebook to L5.
''')
s=s.replace("parametric discrete-Laplace","a synthetic tent").replace("tent/Laplace","tent")
sub('    # 1. Verify M2 achieves 1-way (0 bank conflicts!) across ALL SoA WD-CSD v6 & TFP6 IH-4 64x64 tile patterns:', '    # These fixtures use base zero only.')
sub('    # 3D-XOR hits 32-way, and M2 hits 8-way (> 2-way raw)! Proves WD-CSD v6 MUST stay SoA (256B + 4B + 4B)!','    # At base zero, 3D-XOR hits 32-way and M2 hits 8-way.')
sub('    return results\n',Path("bases.txt").read_text())
sub('    print(f"PAYLOAD_SHA256={digest}")','''    print("WIRE_CONTROLS=" + json.dumps(a1["controls"], sort_keys=True))
    print("BANK_BASES=" + json.dumps(a2["base_sweep"], sort_keys=True))
    print(f"PAYLOAD_SHA256={digest}")''')
s=s.replace('PART_A1_WIRE s8=', 'PART_A1_ISOLATED_IID_FIXED_BASELINES s8=').replace('PART_A2_SMEM v6_', 'PART_A2_SMEM_BASE_ZERO v6_').replace('honest_kill_aos', 'aos')
s=s.replace(' — HONEST KILL CASE for row-shift swizzles!', ', base zero')
Path('combined.py').write_text(s)
