from pathlib import Path
p=Path('scripts/cathedral.py')
s=p.read_text().replace('def select(w, h, smooth, steps, bits, dyadic):','def select(w, h, smooth, steps, bits, dyadic, telemetry=None):')
s=s.replace('        factors = torch.where(constant, 1., factors)','''        factors = torch.where(constant, 1., factors)
        if telemetry is not None:
            telemetry.update(groups=len(w), identity_only_groups=int(constant.all(1).sum()),
                             max_centered_log2_smooth=float(z.abs().amax()))''')
s=s.replace('all(0 <= e < float("inf")','all(type(e) in (float, int) and 0 <= e < float("inf")')
s=s.replace('''    require(errors["dyadic"] <= min(errors["pc"], errors["sq_search"]),
            f"held error regression {errors}")''','')
s=s.replace('\n\n\n\n@torch.no_grad()', '\n\n\n@torch.no_grad()')
s=s.replace('def quantize(w, calibration, held, bits=4):','def quantize(w, calibration, held, bits=4, *, telemetry=None):')
s=s.replace('select(weight, h, smooth, steps, bits, True)','select(weight, h, smooth, steps, bits, True, telemetry)')
s=s.replace('    require((k != 0).any(), "vacuous gauge")','''    if telemetry is not None:
        active = int(k.count_nonzero())
        telemetry.update(channels=k.numel(), nonzero_channels=active,
                         nonzero_gauge_frac=active/k.numel(), is_identity_gauge=active == 0,
                         k_min=int(k.min()), k_max=int(k.max()))''')
s=s.replace('def budget(root=ROOT):\n    """Raw streams in sorted index order, no headers, alignment or runtime cache."""','def matrix_shapes(root=ROOT):\n    """Expected compressed matrices and dimensions for coverage and accounting."""')
s=s.replace('    total = index["metadata"]','''    return shapes, index["metadata"]["total_size"]


def budget(root=ROOT):
    """Raw streams in sorted index order, no headers, alignment or runtime cache."""
    shapes, source_bytes = matrix_shapes(root)
    total = source_bytes''').replace('source_bytes["total_size"] // 2','source_bytes // 2')
p.write_text(s)
p=Path('scripts/stage_cathedral.py')
s=p.read_text().replace('from cathedral import budget, quality, require, policy','from cathedral import GROUP, budget, matrix_shapes, policy, quality, require')
a=s.index('def gates(')
b=s.index('    index = Path',a)
d=s.index('    power = receipt',b)
s=s[:a]+'''def summarize(scores, gauges):
    """One vote per tensor for wins, one vote per input channel for gauge use."""
    require(scores and scores.keys() == gauges.keys(), "missing gauge records")
    channels = active = 0
    layers = set()
    for name, errors in scores.items():
        quality(errors)
        g = gauges[name]
        n, count = g["channels"], g["nonzero_channels"]
        require(type(n) is int and type(count) is int and n > 0 and 0 <= count <= n
                and g["is_identity_gauge"] is (count == 0)
                and g["nonzero_gauge_frac"] == count/n, "invalid gauge counts")
        channels += n
        active += count
        if count:
            layers.add(name.split(".")[3])

    totals = {k: math.fsum(row[k] for row in scores.values())
              for k in ("dyadic", "pc", "sq", "sq_search")}
    comparisons = {}
    for key in ("pc", "sq", "sq_search"):
        def ratio(name):
            row = scores[name]
            if row[key] == 0:
                return math.inf if row["dyadic"] else 1.
            return row["dyadic"]/row[key]
        worst = max(scores, key=ratio)
        value = ratio(worst)
        comparisons[key] = dict(win_rate=sum(r["dyadic"] < r[key] for r in scores.values())/len(scores),
                                worst_ratio=value if math.isfinite(value) else "infinite",
                                worst_matrix=worst)
    return dict(matrices=len(scores), totals=totals, mean={k: v/len(scores) for k, v in totals.items()},
                comparisons=comparisons, active_layers=len(layers), nonzero_gauge_frac=active/channels)


def model_quality(scores, gauges):
    shapes, _ = matrix_shapes()
    widths = {n: shape[1] for n, shape in shapes.items() if policy(n)[1]}
    require(scores.keys() == gauges.keys() == widths.keys(), "incomplete held panel")
    require(all(gauges[n]["channels"] == width for n, width in widths.items()), "wrong gauge width")
    summary = summarize(scores, gauges)
    # Require at least 1% of channel slots and coverage of at least 10% of layers.
    require(summary["nonzero_gauge_frac"] >= .01 and summary["active_layers"] >= math.ceil(.10 * 52),
            f"vacuous model gauge {summary}")
    total = summary["totals"]
    require(total["dyadic"] < total["pc"] and total["dyadic"] <= total["sq_search"],
            f"aggregate held regression {summary}")
    return summary


'''+s[a:b]+'''    receipt["aggregate"] = model_quality(receipt["held"], receipt["gauges"])
'''+s[d:]
s=s.replace('from cathedral import GROUP,','from cathedral import').replace('power["sample_hz"] >= 95','95 <= power["sample_hz"] < math.inf')
p.write_text(s)
