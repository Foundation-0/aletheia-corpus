from pathlib import Path
p=Path('verify_cdqi_v4.py')
s=p.read_text()
s=s.replace('    """Native 4-bit symmetric group-64 Walsh-Hadamard quantizer (0 Peel2 repair)."""','    """Simulate symmetric four-bit weights, with optional rotation of each group."""')
s=s.replace('    """Align one input with each up row. Compare with the FP64 map before operand rounding."""\n    u = radius * F.normalize(model.w_up.weight, dim=1)','''    """Use FP32 projections and an FP64 reference before rounding the operands to half."""
    directions = F.normalize(model.w_up.weight, dim=1)
    if radius == 16:
        # Also stress the product. The signed bisector maximises the absolute
        # product of the two linear forms while keeping the gate positive.
        g = F.normalize(model.w_gate.weight, dim=1)
        sign = torch.where((g * directions).sum(1, keepdim=True) < 0, -1.0, 1.0)
        bisectors = F.normalize(g + sign * directions, dim=1)
        directions = torch.cat((directions, bisectors))
    u = radius * directions
    _require((u.norm(dim=1) - radius).abs().max() < 1e-4, "incorrect stress radius")''')
s=s.replace('    _require(len(ref) == 256 and', '    _require(len(ref) == (256 if radius == 436 else 512) and')
s=s.replace('            "naive_nan":', '            "naive_zeros": int((naive.abs().amax(1) == 0).sum()),\n            "naive_nan":')
s=s.replace('    # Gate checks on Suite 3 OOD extrapolation','    # Keep the original reference recall checks alongside the paired study.')
s=s.replace('    _require(v4_acc["8x_256"] >= 94.0 and v4_acc["16x_512"] >= 92.0, f"v4 8x/16x OOD acc too low: {v4_acc}")','    _require(v4_acc["8x_256"] >= 94.0, f"v4 8x OOD acc too low: {v4_acc}")')
s=s.replace('    _require(v4_acc["8x_256"] >= 94.0, f"v4 8x OOD acc too low: {v4_acc}")','    _require(v4_acc["8x_256"] >= 94.0 and v4_acc["16x_512"] >= 92.0, f"v4 8x/16x OOD acc too low: {v4_acc}")')
s=s.replace('        peaks = []\n        def measure_norm','        peaks = []\n\n        def measure_norm')
s=s.replace('    accuracy = {}\n    for n in batches:', '''    accuracy = {}
    for n in batches:''')
s=s.replace('    return {"checkpoints": checkpoints, "eight_seed_routing": summary, "quantized_correct": accuracy}', '''    screens = [stats for c in checkpoints for run in c["routing"].values()
               for stats in run["screens"].values()]
    return {
        "checkpoints": checkpoints,
        "eight_seed_routing": summary,
        "quantized_correct": accuracy,
        "clusters_checked": sum(s["clusters"] for s in screens),
        "bound_violations": sum(s["violations"] for s in screens),
    }''')
s=s.replace('    def forward(\n        self, keys: torch.Tensor, vals: torch.Tensor, sparse_v6: bool = False, repds_shrink: float = 1.0, *, control_gen=None, last_only=False','    def forward(\n        self, keys: torch.Tensor, vals: torch.Tensor, sparse_v6: bool = False,\n        repds_shrink: float = 1.0, *, control_gen=None, last_only=False')
s=s.replace('    # 2. Cert-2:', '    # Cert-2:')
s=s.replace('    return {"first_win": first,', '    return {"first_win": first,')
s=s.replace('    for seed in range(20261226, 20261235):','    for seed in range(20261226, 20261235):')
s=s.replace('        # The original seed is a separate replication of the audit case.', '        # Keep the audited initialisation separate from the eight fresh seeds.')
s=s.replace('    canonical_json = json.dumps(payload, sort_keys=True, separators=(",", ":"))','    canonical_json = json.dumps(payload, sort_keys=True, separators=(",", ":"), allow_nan=False)')
p.write_text(s)
