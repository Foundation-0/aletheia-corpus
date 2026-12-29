from common import *

SCALE = {
    name: [name + "_" + str(g) for g in (100, 90, 80)]
    for name in ["J_local", "GS_local", "J_dc"]
}
LUT = {
    name: [name + "_" + str(lam) for lam in (0.01, 1.0)]
    for name in ["LUT_per_proj", "LUT_global"]
}
LUT["LUT_fixed"] = ["LUT_fixed"]


def flat(groups):
    return sum(groups.values(), [])


def best(metric, keys, field="kl"):
    return min(keys, key=lambda k: metric[k][field])


def source():
    return best(record("rank_scales")["hyper"], flat(SCALE))


def choices():
    h = record("rank_scales")["hyper"] | record("rank_tables")["hyper"]
    return {name: best(h, tags) for name, tags in (SCALE | LUT).items()}


def selection():
    s = record("rank_select")["selection"]
    tags = list(choices().values())
    return best(s, tags), best(s, tags, "loss")
