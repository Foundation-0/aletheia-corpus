"""Quality gates computed without rounding."""

KEYS = ("wiki", "long", "math", "arc")


def verdict(arms, winner):
    def kl(name, k):
        return arms[name][k]["kl"]

    theory = {}
    for k in KEYS:
        a = kl("A", k)
        ratios = {
            name: (kl("N_" + name, k) - a) / abs(kl(name, k) - a)
            for name in ("S1", "F1", "BEST")
        }
        theory[k] = dict(
            ratios=ratios,
            F1_minus_S1=kl("F1", k) - kl("S1", k),
            gain_pp=100 * (kl("S+R", k) - kl(winner, k)) / a,
        )
        if "F_pos" in arms:
            theory[k].update(
                positive_minus_S1=kl("F_pos", k) - kl("S1", k),
                positive_ratio=(kl("N_pos", k) - a) / abs(kl("F_pos", k) - a),
            )
    success = all(
        d["F1_minus_S1"] < 0 and d["ratios"]["F1"] < d["ratios"]["S1"]
        for d in theory.values()
    )
    nulls = {name: arms[name]["wins24"] for name in ("N_S1", "N_F1", "N_BEST")}
    gates = {
        k: (d["gain_pp"] >= 3 if k in ("wiki", "long") else d["gain_pp"] > 0)
        for k, d in theory.items()
    }
    gates["nulls"] = not any(nulls.values())
    return dict(
        w3="W3_CONFIRMED" if success else "W3_FALSIFIED",
        splits=theory,
        null_wins=nulls,
        gates=gates,
        quality_pass=all(gates.values()),
    )
