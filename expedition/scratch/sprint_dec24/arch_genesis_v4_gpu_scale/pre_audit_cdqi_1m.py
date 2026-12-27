"""CPU-only checks and detached blinded audit verification."""

import argparse
import ast
import math
import os
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from cdqi_1m_protocol import (
    ALL,
    COUNTS,
    IGNORE,
    LENGTHS,
    PARAMS,
    SEEDS,
    TASKS,
    VOCAB,
    canonical,
    digest,
    require,
    rows,
)

PREREG = "CDQI_1M_PREREG.md"
FILES = sorted(
    [
        "cdqi_1m_models.py",
        "cdqi_1m_protocol.py",
        "cdqi_1m_eval_hardware.py",
        "cdqi_ih4.py",
        "cdqi_1m_sparse.py",
        "cdqi_1m_telemetry.py",
        "train_falsify_cdqi_1m.py",
        "validate_cdqi_1m.py",
        "pre_audit_cdqi_1m.py",
        "test_cdqi_1m_cpu.py",
        "run_cdqi_1m_gpu.sh",
        "verify_cpu.sh",
    ]
)
TRUSTED = Path.home() / ".config/aletheia/cdqi_1m_auditor.pem"


def registry(root=ROOT):
    return "".join(f"{digest((root / name).read_bytes())}  {name}\n" for name in FILES)


def seal(root=ROOT):
    require(all(not (root / p).is_symlink() for p in [*FILES, PREREG, "SHA256SUMS"]), "G3 symlink")
    require(
        {p.name for p in root.iterdir() if p.suffix in (".py", ".sh", ".so", ".pyc")} == set(FILES),
        "G3 file set",
    )
    for path in root.glob("*.py"):
        tree = ast.parse(path.read_bytes())
        require(not any(isinstance(n, ast.Assert) for n in ast.walk(tree)), "G3 runtime check")
    reg = registry(root)
    body = (root / PREREG).read_bytes()
    require(body.decode().endswith("\n```\n" + reg + "```\n"), "G3 prereg")
    expected = (reg + f"{digest(body)}  {PREREG}\n").encode()
    require((root / "SHA256SUMS").read_bytes() == expected, "G3 manifest")
    return digest(expected)


def signed_pass(report, manifest, root=ROOT, key=TRUSTED):
    require(report is not None, "G4 required")
    report = Path(report)
    sig = Path(str(report) + ".sig")
    require(all(p.is_file() and not p.is_symlink() for p in (report, sig, key)), "G4 files")
    required = f"CDQI-1M-v1\nBLINDED: YES\nVERDICT: PASS\nSHA256SUMS: {manifest}\n"
    require(report.read_bytes() == required.encode(), "G4 verdict or digest")
    newest = max((root / p).stat().st_mtime_ns for p in [*FILES, PREREG, "SHA256SUMS"])
    require(newest <= report.stat().st_mtime_ns <= sig.stat().st_mtime_ns <= time.time_ns(), "G4 stale")
    require(sig.stat().st_size == 64, "G4 signature length")
    result = subprocess.run(
        [
            "/usr/bin/openssl",
            "pkeyutl",
            "-verify",
            "-pubin",
            "-inkey",
            str(key),
            "-rawin",
            "-sigfile",
            str(sig),
            "-in",
            str(report),
        ],
        capture_output=True,
        timeout=5,
        check=False,
    )
    require(result.returncode == 0 and report.read_bytes() == required.encode(), "G4 invalid signature")
    return digest(sig.read_bytes())


def g1():
    stats = {}
    for n in LENGTHS:
        for task in TASKS:
            lags = []
            for x, y in rows(SEEDS[0], n, task):
                require(len(x) == len(y) == n and sum(v != IGNORE for v in y) == COUNTS[task], "G1 coverage")
                if task == "state":
                    s = x[1] - 32
                    for i in range(2, n):
                        s = ((1, 2, 3, 0), (1, 0, 2, 3), (3, 0, 1, 2), (0, 1, 2, 3))[x[i] - 68][s]
                        require(y[i] == (s if (i + 1) % (n // 8) == 0 else IGNORE), "G1 state")
                    continue
                stride = 2 if task == "recall" else 1
                for i in range(n - COUNTS[task], n):
                    matches = [j for j in range(i - stride) if x[j] == x[i] and 32 <= x[j + stride] < 64]
                    require(
                        len(matches) == (3 if task == "overwrite" else 1)
                        and y[i] == x[matches[-1] + stride] - 32,
                        "G1 last write",
                    )
                    lags.append(i - matches[-1])
            if lags:
                span = (max(lags) - min(lags)) / n
                require(span > 0.22 and len(set(lags)) >= 20, "G1 lag diversity")
                stats[f"{task}/{n}"] = span
    return stats


def g2_g5():
    import torch

    from cdqi_1m_models import Model, leak_oracle, sqrt_token_ce

    require(max(PARAMS.values()) * 1000 <= min(PARAMS.values()) * 1001, "parameter parity")
    results = {}
    for seed in SEEDS:
        x = torch.randint(VOCAB, (2, 128), generator=torch.Generator().manual_seed(seed))
        for arm in ALL:
            m = Model(arm, seed)
            probs = []
            loss = sqrt_token_ce(m(x, probs=probs), x % 32)
            loss.backward()
            require(
                torch.isfinite(loss)
                and all(
                    p.grad is not None
                    and bool(torch.isfinite(p.grad).all())
                    and p.grad.abs().max().item() > 0
                    for p in m.parameters()
                ),
                "G2 gradient",
            )
            require(len(probs) == (1 if arm == "qwen4_hd" else 5), "G2 attention coverage")
            health = []
            for p in probs:
                ent = -(p * p.clamp_min(1e-30).log()).sum(-1)
                entropy = (ent / ((p > 0).sum(-1).clamp_min(2).log()))[:, :, 32:].mean((0, 2))
                require(
                    bool((entropy >= (0.35 if arm == "alibi" else 0.55)).all())
                    and bool((p[:, :, 32:].amax(-1).mean((0, 2)) < 0.55).all()),
                    "G2 entropy " + arm,
                )
                health.extend(entropy.tolist())
            leaks = [leak_oracle(m, dtype, seed) for dtype in (torch.float64, torch.bfloat16)]
            results[f"{arm}/{seed}"] = [m.count, min(health), leaks]
    return results


def g6():
    import torch

    from cdqi_1m_models import alibi_bias, hd_scan
    from cdqi_1m_sparse import Index

    gen = torch.Generator().manual_seed(70)
    q, k = [torch.nn.functional.normalize(torch.randn(1, 2, 35, 32, generator=gen), dim=-1) for _ in range(2)]
    v = torch.randn(q.shape, generator=gen) * 0.4
    b = torch.full_like(q[..., :1], 1.999)
    lam = torch.full_like(b, 63 / 64)
    for pre in (True, False):
        y, s = hd_scan(q, k, v, b, lam, pre)
        ref = torch.zeros_like(s, dtype=torch.double)
        values = []
        for i in range(35):
            qi, ki, vi = (a[:, :, i : i + 1].double() for a in (q, k, v))
            before = qi @ ref
            ref = ref * (63 / 64)
            ref = ref + ki.mT @ (b[:, :, i : i + 1].double() * (vi - ki @ ref))
            values.append(before if pre else qi @ ref)
            if pre and ((i + 1) % 16 == 0 or i == 34):
                ref = ref / (ref.norm(dim=(-1, -2), keepdim=True) / math.sqrt(32)).clamp_min(1)
        require(
            (s - ref).abs().max() < 2e-5 and (y - torch.cat(values, 2)).abs().max() < 2e-5, "G6 WY precision"
        )
    require(alibi_bias(torch.arange(512, 515, dtype=torch.float32))[0, 0].unique().numel() == 3, "G6 ALiBi")
    k = torch.zeros(1, 32, 32)
    k[0, :16, 0] = 1
    k[0, 16:, 0] = -1
    report = []
    Index(k, k, torch.zeros(1, 32)).query(k[:, 0] * 12, torch.zeros(1), k[:, 0], report)
    require(report == [{"clusters": 2, "pruned": 1, "violations": 0}], "G6 WD")
    return report


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--pass-report", type=Path)
    parser.add_argument("--require-g4", action="store_true")
    args = parser.parse_args()
    require(
        os.getenv("CUDA_VISIBLE_DEVICES") == "" and os.getenv("WEIGHTS") == "0" and sys.dont_write_bytecode,
        "CPU isolation",
    )
    manifest = seal()
    sig = signed_pass(args.pass_report, manifest) if args.require_g4 or args.pass_report else "PENDING"
    import torch

    torch.set_num_threads(1)
    torch.use_deterministic_algorithms(True)
    print(canonical({"G1": g1(), "G2_G5": g2_g5(), "G3": manifest, "G4": sig, "G6": g6()}))
    require(not torch.cuda.is_initialized(), "CUDA initialized")


if __name__ == "__main__":
    main()
