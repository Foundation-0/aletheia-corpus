#!/usr/bin/env python3
"""Prepare tightened seeds using newly discovered <2,3,4>=20 and <2,4,5>=33 witnesses."""
import os
import sys
sys.path.insert(0, "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch")
from compose_seeds_w2 import (
    SEED_DIR, load_txt, save_txt, naive_scheme, permute_to, stack_p, verify_f2
)

# Exact Strassen <2,2,2> -> <4,4,4> R=49
def strassen_444():
    u2 = [0x9, 0xC, 0x1, 0x8, 0x3, 0x5, 0xA]
    v2 = [0x9, 0x1, 0xA, 0x5, 0x8, 0x3, 0xC]
    w2 = [0x9, 0xC, 0xA, 0x5, 0x3, 0x8, 0x1]
    terms = []
    for a in range(7):
        for b in range(7):
            um = vm = wm = 0
            for r1 in range(2):
                for c1 in range(2):
                    for r2 in range(2):
                        for c2 in range(2):
                            b1 = r1 * 2 + c1
                            b2 = r2 * 2 + c2
                            full = (r1 * 2 + r2) * 4 + (c1 * 2 + c2)
                            if ((u2[a] >> b1) & 1) and ((u2[b] >> b2) & 1):
                                um |= 1 << full
                            if ((v2[a] >> b1) & 1) and ((v2[b] >> b2) & 1):
                                vm |= 1 << full
                            if ((w2[a] >> b1) & 1) and ((w2[b] >> b2) & 1):
                                wm |= 1 << full
            terms.append((um, vm, wm))
    return terms


def main():
    # Naive <3,4,4> (R=48) for independent basin search
    save_txt(f"{SEED_DIR}/seed_344_naive48.txt", 3, 4, 4, naive_scheme(3, 4, 4))

    # Strassen-squared <4,4,4> (R=49) for independent basin search
    save_txt(f"{SEED_DIR}/seed_444_strassen49.txt", 4, 4, 4, strassen_444())

    # Tight <3,4,5> (R=49) from <3,4,3>(29) + <3,4,2>(20)!!
    import json
    w1 = {s["name"]: [tuple(x) for x in s["terms_bitmask"]]
          for s in json.load(open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ground0-vec3/theorems/frontier-math-certificates/certificates/bilinear_atlas.json"))["f2_schemes"]}
    t343 = permute_to(3, 3, 4, w1["flipgraph_3x3x4_r29"], (3, 4, 3))
    m, n, p, t234 = load_txt(f"{SEED_DIR}/best_234.txt")
    t342 = permute_to(m, n, p, t234, (3, 4, 2))
    m, n, p, t345_49 = stack_p(3, 4, 3, t343, 2, t342)
    save_txt(f"{SEED_DIR}/seed_345_r49.txt", m, n, p, t345_49)

    # Naive <3,4,5> (R=60)
    save_txt(f"{SEED_DIR}/seed_345_naive60.txt", 3, 4, 5, naive_scheme(3, 4, 5))

    # Tight <4,5,5> (R=82) from <4,5,3>(49) + <4,5,2>(33)!!
    t453 = permute_to(3, 4, 5, t345_49, (4, 5, 3))
    m, n, p, t245 = load_txt(f"{SEED_DIR}/best_245.txt")
    t452 = permute_to(m, n, p, t245, (4, 5, 2))
    m, n, p, t455_82 = stack_p(4, 5, 3, t453, 2, t452)
    save_txt(f"{SEED_DIR}/seed_455_r82.txt", m, n, p, t455_82)

    print("TIGHT_SEEDS_READY: 344_naive48, 444_strassen49, 345_r49, 345_naive60, 455_r82")


if __name__ == "__main__":
    main()
