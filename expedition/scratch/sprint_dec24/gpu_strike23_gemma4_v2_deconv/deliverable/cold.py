from test import *
from pack import OUT, SIDE
import binding


def run(cal):
    sel = verify()
    proof = read(RES / "storage.json")
    check(
        sha(OUT / FILE) == proof["sha256"]
        and sha(OUT / "gemma4_lut4.py") == manifest["loader_sha256"],
        "cold",
    )
    if proof["extra_bytes"]:
        check(sha(OUT / SIDE) == proof["sidecar_sha256"], "sidecar")
    tag = sel["BEST"]
    expected = record("test_" + str(sel["tags"].index(tag) // 5))[tag]
    data = dataset()
    warm = changes("warm")
    m = binding.load(OUT)
    checks = {}
    for key in SPLITS:
        actual = hidden(m, data, key)
        digest_all = hashlib.sha256()
        hashes = []
        maximum = 0.0
        for i, (x, y) in enumerate(
            zip(actual.split(128), warm[key].split(128), strict=True)
        ):
            # Recompute warm logits from the exact saved states with the unchanged head.
            a, b = capped(m.lm_head, x.cuda()), capped(m.lm_head, y.cuda())
            check(hash_tensor(b) == expected[key]["logit_sha256_128"][i], "warm block")
            maximum = max(maximum, float((a.float() - b.float()).abs().max()))
            raw = a.contiguous().cpu().view(torch.uint8).numpy()
            hashes.append(digest(raw))
            digest_all.update(raw)
        check(
            hashes == expected[key]["logit_sha256_128"]
            and digest_all.hexdigest() == expected[key]["logit_sha256"]
            and maximum == 0,
            "cold logits",
        )
        checks[key] = dict(
            blocks=hashes,
            sha256=digest_all.hexdigest(),
            max_abs_logit_diff=maximum,
            targets=len(actual),
        )
        print(key, maximum, len(hashes))
    short = 0
    for name, p in m.named_modules():
        if isinstance(p, rt.PackedLinear) and p.signs is not None:
            if proof["extra_bytes"] or proof["kind"].startswith("LUT_global"):
                x = torch.linspace(-1, 1, p.in_features, dtype=BF, device="cuda")[None]
                check(
                    torch.equal(p(x), F.linear(x, p.rows(0, p.out_features, BF))), name
                )
            short += 1
    check(short == 95, "lut coverage")
    return dict(
        winner=tag, model_sha256=proof["sha256"], splits=checks, lut_slots=short
    )
