"""Cold packed reload in an independent process. Check warm block hashes before subtracting."""

from evaluate import *
from pack import OUT


def run(cal):
    sel = verify()
    proof = read(RES / "storage.json")
    check(
        sha(OUT / FILE) == proof["sha256"]
        and sha(OUT / "gemma4_lut4.py") == manifest["loader_sha256"]
        and sha(OUT / "config.json") == manifest["config_sha256"],
        "cold checkpoint",
    )
    tag = sel["BEST_KL"]
    m = rt.load_packed(OUT, "cuda")
    data = dataset()
    results = {}
    for domain in SETS:
        receipt = record("evaluate_" + domain)
        check(sha(path("warm_" + domain)) == receipt["warm"], "warm states")
        warm = changes("warm_" + domain)
        expected = receipt["rows"][tag]
        checks = {}
        for key in SPLITS:
            actual = hidden(m, dict(eval=data[domain]), key)
            hashes = []
            maximum = 0.0
            for i, (x, y) in enumerate(
                zip(actual.split(128), warm[key].split(128), strict=True)
            ):
                a, b = capped(m.lm_head, x.cuda()), capped(m.lm_head, y.cuda())
                check(
                    hash_tensor(b) == expected[key]["logit_sha256_128"][i], "warm hash"
                )
                maximum = max(maximum, (a.float() - b.float()).abs().max().item())
                hashes.append(hash_tensor(a))
            checks[key] = dict(
                blocks=len(hashes),
                max_abs_logit_diff=maximum,
                identical=hashes == expected[key]["logit_sha256_128"],
                hashes=hashes,
            )
            print("cold", domain, key, maximum, len(hashes))
        results[domain] = checks
    return results
