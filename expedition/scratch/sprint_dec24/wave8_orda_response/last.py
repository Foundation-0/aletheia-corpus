from pathlib import Path
p=Path("verify_cdqi_v4.py")
s=p.read_text().replace('Baselines must steelman-grok 1x(32) >=75%:', 'Recall at 32 must reach 75% for RoPE and HD and 80% for ALiBi:')
s=s.replace('(u.norm(dim=1) - radius).abs().max() < 1e-4','(u.norm(dim=1) - radius).abs().max() < 1e-6 * radius')
s=s.replace('    """Use FP32 projections and an FP64 reference before rounding the operands to half."""','    """Use FP32 projections and an FP64 reference before rounding the operands to half."""')
s=s.replace('def checkpoint_study(reference, training):','''def check_sensitivity(training, batches):
    """A local perturbation probes sensitivity without simulating another CPU."""
    model = DirectKVModel("v4", torch.Generator().manual_seed(20261226))
    gen = torch.Generator().manual_seed(42)
    with torch.no_grad():
        for layer in model.modules():
            if isinstance(layer, nn.Linear):
                noise = torch.empty_like(layer.weight).uniform_(-1e-7, 1e-7, generator=gen)
                layer.weight.add_(noise)
    train_arm(model, training)
    # Report the change, without requiring a particular direction or size.
    return compare_partitions(model, batches, 512)


@torch.no_grad()
def check_corner_cases(model, batch):
    # Exercise the actual default route without passing the optional controls.
    k, v, _ = batch
    plain, _ = model(k[:2], v[:2], sparse_v6=True)
    audited, _ = model(k[:2], v[:2], sparse_v6=True, control_gen=torch.Generator().manual_seed(2))
    _require(torch.equal(plain, audited), "controls changed default logits")
    for n in (1, 5, 6, 7, 32):
        groups = pca_groups(torch.zeros(n, 16, dtype=torch.float64))
        _require(torch.bincount(groups).min() > 0, "empty PCA leaf")

    # Include zeros, disjoint maxima and the smallest positive half subnormal.
    gate = torch.zeros(6, 128, dtype=torch.float16)
    gate[1] = 65504
    gate[2, ::2] = 65504
    gate[3, 1::2] = 65504
    gate[4] = 2**-24
    gate[5, :64] = 0.25
    for up in (gate, gate.roll(1, 0), gate.roll(1, 1)):
        fixed = model.ffn_ball(gate, up=up)
        ref = model.ffn_ball(gate.double(), up=up.double()).half()
        _require(torch.allclose(fixed, ref, rtol=1e-3, atol=1e-7), "extreme FP16 operands")


def checkpoint_study(reference, training):''')
s=s.replace('    checkpoints = []\n    for seed','    check_corner_cases(reference, batches[512][0])\n    checkpoints = []\n    for seed')
s=s.replace('        "checkpoints": checkpoints,','        "checkpoints": checkpoints,\n        "perturbed_512": check_sensitivity(training, batches[512]),')
s=s.replace('        "clusters_checked":','        "checkpoint_clusters_checked":').replace('        "bound_violations": sum(s["violations"]','        "checkpoint_bound_violations": sum(s["violations"]')
s=s.replace('        "checkpoint_clusters_checked":','        "clusters_checked":').replace('        "checkpoint_bound_violations":','        "bound_violations":')
s=s.replace('    screens = [stats for c in checkpoints for run in c["routing"].values()\n               for stats in run["screens"].values()]','''    screens = [
        stats
        for checkpoint in checkpoints
        for run in checkpoint["routing"].values()
        for stats in run["screens"].values()
    ]
    # Keep the perturbation diagnostic separate from the nine-checkpoint counts.''')
s=s.replace('        for name, counts in stats.items():','        for name, counts in stats.items():')
s=s.replace('    # Cert-2:','    # 2. Cert-2:')
s=s.replace('           post-norm Q15.16 (32,767) headroom, 4-bit H_64 quantization simulated on CPU','           post-norm Q15.16 (32,767) headroom, W4 with and without H64, FP16 prescaling')
s=s.replace('        "bandwidth_crossover": check_crossover(),','        "bandwidth_crossover": check_crossover(),')
p.write_text(s)
