"""R4 CPU reference and negative controls. All signatures and evidence here
are short-lived test fixtures with no authority for launch."""

import copy
import hashlib
import math
import os
import subprocess
import sys
import tempfile
from fractions import Fraction as Q
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import torch

import validate_cdqi_1m as validator
from cdqi_1m_eval_hardware import (
    ane,
    quant_weight,
    quantized,
    rms_squares,
    rna_excursions,
    row_bounds,
)
from cdqi_1m_models import (
    Model,
    csot,
    exclusive_sum,
    hd_scan,
    leak_oracle,
    sqrt_token_ce,
    taps,
)
from cdqi_1m_protocol import (
    ALL,
    ARMS,
    DECODE,
    IGNORE,
    LENGTHS,
    PARAMS,
    PTQ,
    SEEDS,
    STEPS,
    TASKS,
    canonical,
    digest,
    lr,
    require,
    rows,
    training_digest,
)
from cdqi_1m_sparse import Index, build_indices, check_exact, step
from cdqi_1m_telemetry import integrate
from cdqi_ih4 import build_h64_matrix, tfq6_ih4_step_scalar, tfq6_ih4_step_torch
from pre_audit_cdqi_1m import FILES, PREREG, ROOT, g1, g2_g5, g6, seal, signed_pass
from train_falsify_cdqi_1m import optimizer, scores, tensors


def rejects(reason, fn):
    try:
        fn()
    except RuntimeError as e:
        require(reason in str(e), f"wrong rejection {reason}: {e}")
        return
    raise RuntimeError(f"accepted fault {reason}")


def test_signature(tmp):
    # Temporary key and *fictional* digest only, never the active manifest.
    def openssl(*args):
        subprocess.run(["/usr/bin/openssl", *args], capture_output=True, check=True, timeout=5)

    sk, pk, report, sig = [tmp / s for s in ("secret", "public", "fixture", "fixture.sig")]
    openssl("genpkey", "-algorithm", "ED25519", "-out", sk)
    openssl("pkey", "-in", sk, "-pubout", "-out", pk)
    manifest = "a" * 64
    report.write_text("CDQI-1M-v1\nBLINDED: YES\nVERDICT: PASS\nSHA256SUMS: " + manifest + "\n")
    openssl("pkeyutl", "-sign", "-inkey", sk, "-rawin", "-in", report, "-out", sig)
    require(signed_pass(report, manifest, key=pk) == digest(sig.read_bytes()), "signature sanity")
    rejects("G4 required", lambda: signed_pass(None, manifest))
    rejects("G4 verdict", lambda: signed_pass(report, "b" * 64, key=pk))
    sig.write_bytes(bytes(64))
    rejects("G4 invalid signature", lambda: signed_pass(report, manifest, key=pk))
    os.utime(report, (1, 1))
    rejects("G4 stale", lambda: signed_pass(report, manifest, key=pk))
    report.write_text(report.read_text() + "VERDICT: FAIL\n")
    rejects("G4 verdict", lambda: signed_pass(report, manifest, key=pk))
    clone = tmp / "clone"
    clone.mkdir()
    for p in [*FILES, PREREG, "SHA256SUMS"]:
        (clone / p).write_bytes((ROOT / p).read_bytes())
    require(seal(clone) == seal(), "fixture seal")
    (clone / FILES[0]).write_text("# edited\n")
    rejects("G3 prereg", lambda: seal(clone))
    (clone / FILES[0]).write_bytes((ROOT / FILES[0]).read_bytes())
    (clone / "SHA256SUMS").write_bytes(b"")
    rejects("G3 manifest", lambda: seal(clone))
    for doc, reason in [
        ('{"a":1,"a":1}', "duplicate field"),
        ('{"a":NaN}', "nonfinite"),
        ('{"a":1e999}', "nonfinite"),
    ]:
        report.write_text(doc)
        rejects(reason, lambda: validator.load(report))


def test_math():
    vals = torch.tensor([[[1.0, 2.0], [0.0, 0.0]], [[2.0, 1.0], [1.0, 0.0]]], dtype=torch.double)
    targets = torch.tensor([[0, IGNORE], [0, 0]])
    vals.requires_grad_(True)
    manual = sqrt_token_ce(vals, targets)
    weights = (targets != IGNORE).sum(1).double().sqrt()
    losses = torch.nn.functional.cross_entropy(vals.transpose(1, 2), targets, reduction="none")
    ref = (losses.sum(1) / weights).sum() / weights.sum()
    require(
        torch.allclose(manual, ref, rtol=0, atol=1e-14)
        and torch.allclose(
            torch.autograd.grad(manual, vals)[0], torch.autograd.grad(ref, vals)[0], rtol=0, atol=1e-14
        ),
        "CE value and gradient",
    )
    vals = vals.detach()
    a = math.log1p(math.e)
    b = math.log1p(1 / math.e)
    require(
        abs(sqrt_token_ce(vals, targets).item() - (a + math.sqrt(2) * b) / (1 + math.sqrt(2))) < 1e-14,
        "sqrt CE",
    )
    rejects("empty supervision", lambda: sqrt_token_ce(vals, torch.full_like(targets, IGNORE)))
    require(rms_squares(torch.tensor([[3.0, 4.0]]), torch.tensor([1.0, 2.0])) == [Q(146)], "RMS weighted")
    edge = Q(32768) - Q(1, 131072)
    require(row_bounds([edge], [Q(1)], Q(1), [Q(1)])[-2:] == (False, False), "strict Q15")
    rejects("non-rational", lambda: row_bounds([1.0], [Q(1)], Q(1), [Q(1)]))
    require(
        rna_excursions(torch.tensor([[128.0, -128.0]]), torch.tensor([256.0, 256.0]))["overflow_rows"] == 1,
        "cancellation",
    )
    require(
        rna_excursions(torch.full((1, 64), 512.0, dtype=torch.double) - 2**-17, torch.ones(64))[
            "overflow_rows"
        ]
        == 1,
        "RNA rounding",
    )
    x = torch.arange(35.0).reshape(1, 1, 35, 1)
    p, s = exclusive_sum(x)
    require(torch.equal(p, x * (x - 1) / 2) and s.item() == 595, "exclusive prefix")
    # Same-fiber write at r=1 must affect query 2 only. Orthogonal write has no effect.
    keys = torch.eye(2)[[0, 0, 1, 0]][None, None]
    occ, total = csot(keys, torch.ones_like(keys[..., :1]), 0, 4, None)
    require(
        occ[0, 0, :, 0].tolist() == [0.0, 0.0, 0.125, 0.125] and total[0, 0, 0, 0] == 0.25, "CSOT boundary"
    )
    z = x.unsqueeze(0).expand(3, 1, 1, 35, 1)
    require(torch.equal(taps(z, None), z), "exact no-delay")
    choice = torch.full((3, 1, 4), -torch.inf)
    choice[:, :, 1] = 0
    require(torch.equal(taps(z, choice)[..., 1:, :], z[..., :-1, :]), "unit delay")
    rejects("WY chunk", lambda: hd_scan(x, x, x, x, x, True, 64))
    h = build_h64_matrix("cpu")
    require(torch.equal(h @ h, torch.eye(64)), "H64")
    for i in range(4):
        st = 123456 + i
        require(
            tfq6_ih4_step_torch(torch.tensor(st), i).tolist() == list(tfq6_ih4_step_scalar(st, i)),
            "IH4 arithmetic",
        )
    ih = quant_weight(torch.linspace(-1, 1, 2 * 323).view(2, 323), "IH-4", h)
    require(ih.shape == (2, 323) and bool(torch.isfinite(ih).all()), "IH4 tail")
    k = torch.zeros(1, 32, 32)
    k[0, :16, 0] = 1
    k[0, 16:, 0] = -1
    q = k[:, 0] * 10
    anchor = torch.zeros(1)
    idx = Index(k, k, torch.zeros(1, 32))
    kept, ub, lb, pivot = idx.screen(q, anchor)
    require(check_exact(idx, q, anchor, ~kept, ub, lb, pivot)["violations"] > 0, "false prune")
    require(check_exact(idx, q, anchor, kept, ub - 100, lb, pivot)["violations"] > 0, "false upper")
    require(check_exact(idx, q, anchor, kept, ub, lb + 1, pivot)["violations"] > 0, "false pivot")
    audit = []
    base = q / 10
    out = idx.query(q, anchor + 100, base, audit)
    require(torch.equal(out, base) and audit[0]["pruned"] == 2 and not audit[0]["violations"], "sink bypass")
    points = [(0, 100, 500), (0.25, 200, 900), (0.5, 100, 500)]
    e = integrate(points, 50)
    require(
        e["energy_j_per_tok"] == 1.5 and e["nvml_avg_power_w"] == 150 and e["peak_mib"] == 900,
        "energy integral",
    )
    for val in [5632, float("nan"), -1]:
        rejects("telemetry sample", lambda val=val: integrate(points + [(0.75, 100, val)], 50))
    rejects("telemetry gap", lambda: integrate(points + [(2, 100, 40)], 50))
    return digest(ih.numpy().tobytes())


def synthetic_eval(arm, seed):
    results = {}
    for length in LENGTHS:
        tasks = {}
        for task in TASKS:
            y = torch.tensor(validator.labels(seed, length, task))
            p = y.clone()
            if arm != "cdqi":
                p[:16] = (y[:16] + 1) % (4 if task == "state" else 32)
            tasks[task] = scores(p, y)
        results[str(length)] = {"tasks": tasks, "macro": sum(o["accuracy"] for o in tasks.values()) / 4}
    return results


def synthetic_energy(times):
    return {
        "nvml_avg_power_w": 100.0,
        "energy_j_per_tok": 100 / validator.TOKENS,
        "energy_tok_per_j": validator.TOKENS / 100,
        "energy_wh_run": 100 * times / 3600,
        "seconds": times,
        "tokens": validator.TOKENS * times,
        "samples": 50 * times + 1,
        "max_gap_s": 0.02,
        "peak_mib": 800,
    }


def fixture(certs):
    records = []
    for seed, order in zip(SEEDS, (ALL, ALL[::-1]), strict=True):
        for arm in order:
            rec = {
                "arm": arm,
                "seed": seed,
                "parameters": PARAMS[arm],
                "leaks": [0.0, 0.0, 0.0],
                "dense": synthetic_eval(arm, seed),
                "training": {
                    "steps": 1536,
                    "examples": 24576,
                    "data_sha256": validator.TRAIN_HASH[seed],
                    "lr_sha256": validator.LR_HASH,
                    "last_loss": 1.0,
                    "energy": synthetic_energy(1),
                },
                "memory": {
                    "peak_mib": 800,
                    "allocated_mib": 200,
                    "reserved_mib": 300,
                    "residual_bytes": 0,
                    "residual_reserved_mib": 0,
                },
            }
            if arm in ARMS:
                rec["ane"] = certs[arm]
                rec["ptq"] = {
                    mode: {
                        key: dict(**r, signal=100.0, noise=1.0, sqnr_db=20.0, drop_pp=0.0)
                        for key, r in rec["dense"].items()
                    }
                    for mode in PTQ
                }
                rec["wd"] = {
                    str(n): {
                        "dense_ms": [1.0] * 5,
                        "sparse_ms": [2.0] * 5,
                        "index_ms": 0.1,
                        "speedup": 0.5,
                        "checks": [
                            {"clusters": n // 4, "pruned": 1, "violations": 0}
                            for _ in range(1 if arm == "qwen4_hd" else 5)
                        ],
                        "max_logit_error": 0.01,
                        "same_argmax": True,
                    }
                    for n in DECODE
                }
            records.append(rec)
    return {
        "schema": "cdqi-1m-v1",
        "gpu": validator.GPU,
        "uuid": "GPU-12345678-1234-1234-1234-123456789abc",
        "run_id": "20261226T000000Z-12-34",
        "seal": "a" * 64,
        "signature": "b" * 64,
        "records": records,
        "status": "PENDING",
        "finalized": False,
        "run_energy": synthetic_energy(12),
    }


def test_validator(certs):
    f = fixture(certs)

    def valid(x):
        return validator.validate(x, "a" * 64, "b" * 64)

    rejects("stale", lambda: validator.finalize(f, "wrong", 0))
    validator.finalize(f, f["run_id"], 12)
    require(valid(f), f"good fixture failed {f['gates']}")
    rejects("stale", lambda: validator.finalize(f, f["run_id"], 0))
    faults = [
        (("guard_rc",), False, "integer range"),
        (("finalized",), False, "finalization"),
        (("records",), [], "missing arm"),
        (("signature",), "c" * 64, "binding"),
        (("records", 0, "parameters"), 963073, "integer range"),
        (("records", 0, "training", "lr_sha256"), "x", "training stream"),
        (("records", 1, "training", "data_sha256"), "x", "training stream"),
        (("records", 2, "leaks", 1), 1e-30, "verdict mismatch"),
        (("records", 3, "leaks", 0), float("nan"), "real range"),
        (("records", 3, "dense", "1024", "macro"), 0.125, "inconsistent metric"),
        (("records", 3, "ptq", "W4-H64", "2048", "drop_pp"), 2, "inconsistent metric"),
        (("records", 3, "ptq", "IH-4", "128", "sqnr_db"), 99.0, "inconsistent metric"),
        (("records", 3, "ptq"), {}, "field coverage"),
        (("records", 3, "ane", "0.out_proj", "s_l1"), "32768", "certificate comparison"),
        (("records", 3, "ane", "4.down_proj", "rows"), 127, "integer range"),
        (("records", 3, "wd", "2048", "checks", 1, "violations"), 1, "verdict mismatch"),
        (("records", 2, "wd", "1024", "checks"), [], "WD layers"),
        (("records", 0, "wd", "4096", "speedup"), 10.0, "inconsistent metric"),
        (("records", 11, "memory", "residual_bytes"), 1, "verdict mismatch"),
        (("run_energy", "energy_wh_run"), 1.0, "inconsistent metric"),
        (("run_energy", "peak_mib"), 5632, "verdict mismatch"),
        (("post_exit_mib",), 50, "verdict mismatch"),
        (("gates", "ane"), 1, "verdict mismatch"),
    ]
    for path, value, kind in faults:
        doc = copy.deepcopy(f)
        dst = doc
        for part in path[:-1]:
            dst = dst[part]
        dst[path[-1]] = value
        rejects(kind, lambda doc=doc: valid(doc))
    # Self-consistent changes to predictions must kill the right hypothesis.
    for gate in ("advantage", "w4", "mechanisms"):
        altered = copy.deepcopy(f)
        llama, cdqi, control = [altered["records"][i] for i in (0, 3, 4)]
        if gate == "advantage":
            llama.update(dense=cdqi["dense"], ptq=cdqi["ptq"])
        if gate == "w4":
            cdqi["ptq"]["W4-H64"]["2048"] = dict(llama["ptq"]["W4-H64"]["2048"], drop_pp=25.0)
        if gate == "mechanisms":
            control["dense"] = cdqi["dense"]
        require(validator.replay(altered) == dict(f["gates"], **{gate: False}), "gate isolation")
    f["post_exit_mib"] = 50
    f["gates"]["resource"] = False
    f["status"] = "KILL"
    require(not valid(f), "valid kill")
    return len(faults) + 3


def scale():
    certs = {}
    results = {}
    seed = SEEDS[0]
    batch = rows(seed, 128, "train")
    x, y = tensors(batch, "cpu")
    for arm in ARMS:
        model = Model(arm, seed)
        opt = optimizer(model)
        logits = model(x)
        loss = sqrt_token_ce(logits, y)
        loss.backward()
        torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0, error_if_nonfinite=True)
        opt.step()
        model.eval()
        with torch.no_grad():
            h = hashlib.sha256()
            for p in model.parameters():
                h.update(p.numpy().tobytes())
            certs[arm] = ane(model)
            errors = []
            for n in (*LENGTHS, 4096):
                prompt = torch.tensor(rows(seed, n, "overwrite")[0][0])[None]
                caches = []
                z = model(prompt, caches=caches)
                h.update(z.numpy().tobytes())
                build_indices(model, caches, n)
                token = x[:1, -1:]
                full = model(torch.cat((prompt, token), 1))[:, -1:]
                dense = step(model, token, caches, n, False)
                audit = []
                sparse = step(model, token, caches, n, True, audit)
                err = (dense - full).abs().max().item()
                require(
                    err < 1e-4 and torch.isfinite(sparse).all() and all(c["violations"] == 0 for c in audit),
                    "decode parity",
                )
                h.update(sparse.numpy().tobytes())
                errors.append(err)
            for mode in ("W4-H64", "W4A4"):
                q = quantized(model, mode)(x[:1])
                require(
                    bool(torch.isfinite(q).all()) and not torch.equal(model(x[:1]), q),
                    "quantization inactive",
                )
                h.update(q.numpy().tobytes())
            results[arm] = {
                "loss": loss.item(),
                "params": model.count,
                "sha256": h.hexdigest(),
                "max_cache_error": max(errors),
                "certs": digest(canonical(certs[arm]).encode()),
            }
    return results, certs


def main():
    require(
        os.environ["CUDA_VISIBLE_DEVICES"] == ""
        and os.environ["WEIGHTS"] == "0"
        and sys.dont_write_bytecode
        and sys.flags.isolated,
        "isolation",
    )
    torch.set_num_threads(1)
    torch.use_deterministic_algorithms(True)
    torch.manual_seed(370)
    with tempfile.TemporaryDirectory() as d:
        test_signature(Path(d))

    class Leaky(torch.nn.Module):
        def forward(self, x):
            return x.to(torch.float64).roll(-1, 1)

    rejects("causal leak", lambda: leak_oracle(Leaky(), torch.float64, 370))
    require(validator.LR_HASH == digest(canonical([lr(i) for i in range(STEPS)]).encode()), "learning rate")
    for seed in SEEDS:
        require(training_digest(seed) == validator.TRAIN_HASH[seed], "data stream")
        for ctrl in ALL[4:]:
            common = Model("cdqi", seed).state_dict()
            require(
                all(torch.equal(p, common[n]) for n, p in Model(ctrl, seed).named_parameters()),
                "control initialization",
            )
    audit = {"G1": g1(), "G2_G5": g2_g5(), "G4": "fixture only", "G6": g6()}
    ih = test_math()
    results, certs = scale()
    faults = test_validator(certs)
    require(not torch.cuda.is_initialized(), "GPU allocated")
    print(canonical({"audit": audit, "ih4": ih, "scale": results, "validator_faults": faults, "cuda": False}))


if __name__ == "__main__":
    main()
