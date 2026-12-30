"""One-shot seal. Pin all GPU drivers, decisions and source data before CUDA."""

import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import (
    EPS,
    GUARD,
    GYROS,
    SEEDS,
    SOURCES,
    STEPS,
    WAVES,
    C,
    filehash,
    fraction_law,
    need,
    provenance,
    write,
)

if __name__ == "__main__":
    need(
        not any(
            Path(p).exists()
            for p in [
                "PREREGISTRATION.json",
                "PREREGISTRATION.sha256",
                "STAGE1_VERDICT.json",
            ]
        ),
        "already sealed",
    )
    files = [
        "common.py",
        "register.py",
        "law.py",
        "equilibrium.py",
        "study.py",
        "graph_fixture.py",
        "nvml_meter.py",
        "guard.sh",
        "fault_probe.py",
        "exp1_operator_matched_wave.py",
        "exp2_adaptive_gamma.py",
        "exp3_presync_mixed_graph.py",
        "windows.json",
    ]
    pre = dict(
        study="ASTRA-16-GPU",
        seeds=SEEDS,
        excluded=[14011, 14029, 14057],
        device="NVIDIA GeForce RTX 3080 Laptop GPU",
        env={
            "HF_HUB_OFFLINE": "1",
            "PYTHONDONTWRITEBYTECODE": "1",
            "WEIGHTS": "0",
            "PYTORCH_CUDA_ALLOC_CONF": "expandable_segments:True",
            "CUBLAS_WORKSPACE_CONFIG": ":4096:8",
            "NVIDIA_TF32_OVERRIDE": "0",
            "CUDA_VISIBLE_DEVICES": "0",
        },
        host_guard=filehash(GUARD),
        files={p: filehash(p) for p in files},
        manifest=filehash(SOURCES),
        sources=provenance(True),
        protocol="K06 each launch, 10 GiB, GPU idle, 900 s, offline, no model weights, no Lean. FAULT injected with 16 MiB and a reference cycle before E1. Then E1, E2, E3. No resealing. Unplanned failures preclude all-attempt promotion.",
        measurements="Real board NVML trapezoids, monotonic ns, mW, endpoints and 100 Hz polling. Each metered interval >=250 ms, >=20 samples, 70..140 Hz, zero errors. Allocated bytes 0 after cache purge, board <50 MiB after each process. Peak board <6.8 GiB. Board estimates only.",
        methods=dict(
            steps=STEPS,
            c=C,
            tolerance=EPS,
            training="FP32 D128, four causal 4x32 attention blocks with 64 paired lanes, no absolute positions, implicit transpose VJP. First-token a=1+.05 tanh, b=.19+.07 tanh unless H. AdamW lr=.002 wd=.01 clip=1. Each update 16 Wiki and 16 auxiliary T64, sum of task CEs. Rotate four arms by seed index. CPU RNG seed+10000, model seed as listed.",
            timing="4 discarded warmups, then fresh model initialization, optimizer and all updates including setup, coefficient, solver and monitoring costs. Exclude data staging. Count both tasks, forward plus adjoint ticks. Decode 4 x 64 greedy bytes, batch one with prefix recomputation.",
            stopping="Relative Frobenius residual <1e-4, global train/decode stop by 64, state/RHS norm <4 each tick. Evaluation fixed 32 ticks for prefix independence, exit residual required. CPU FP64 direct VJP audit seed 16001 <.001. Except H wrong-sign rejection specified below.",
            wiki="Exact ASTRA14 offline UTF8 WikiText-2 raw byte windows, 2048 train x 4 full shuffled epochs, 128 validation at 64, test 256/64/64 windows at 64/128/256. No pretrained weights or tokenizers.",
        ),
        E1=dict(
            arms=WAVES,
            parameters=464130,
            equations="BlockBase K=aI+bJ. All others L=aI-diag(b)S_d for d=1,2,4,8. Diff x_next=(I+cL)^-1 (2x+2cr)-x, exact finite shift doubling. BAOAB chi=1, dt=.65, O=exp(-eta dt), eta=2 sqrt(a) or 0.7 times critical, no noise.",
            aux="8 Bernoulli(.1) cumulative parity and 8 Bernoulli(.25) delay-8 chains y_t=x_t XOR y_{t-8}, zero history. Unmarked. Dense training targets. 512 independent sequences/task/length, terminal accuracy primary, position profile retained.",
            gate="Delta_op=Diff-BlockBase, Delta_inertia=Inertial-Diff. Inertia PASS if one criterion holds across 3/3 seeds: Wiki delta <= -.02 at BOTH 128 and 256, OR parity gain >= .05 at BOTH, OR >=15% fewer train ticks OR >=15% less train wall. Predictive match if Diff within both margins or better at each long length on all seeds. If no PASS, match means FALSIFIED else PARTIAL. Separately Operator PASS if both long deltas <0 every seed. Underdamped, chain and decode descriptive.",
        ),
        E2=dict(
            arms=GYROS,
            parameters=471584,
            exact=fraction_law(),
            equations="K=aI+bJ, B=I+gamma J, Cayley M=(1-cBK)/(1+cBK), f=2cBr/(1+cBK). q=c^2(a^2+b^2). gamma=0,-2,g*=-bu/(a+sqrt(a^2+b^2 u)), or -g*, u=(1+q)/q. L as above, H b/a=1.55+.95 tanh. 16 random phase mod-32 oscillators with uniform odd frequency 1..15, next phase CE. Test 512 per length.",
            control="H WrongSign is not globally contracting. Record raw first tick and noncontracting fraction, reject as iterative solver. End-to-end diagnostic only uses one direct residual correction after raw WrongSign step per solve. Exclude from speed claims and passes. All other arms require uncensored convergence.",
            gate="Adaptive/Base every seed H setup-inclusive train time <=.80 AND NVML tok/J >=1.20 AND max absolute Wiki and oscillator test NLL drift <=.005 over all lengths. Every L train time <=1.02. All required.",
        ),
        E3=dict(
            selection="Pooled mean validation Wiki NLL across three seeds, minimum of dilated arms, list order ties. Deterministic in-memory replay requiring matching model SHA, train traces and losses.",
            data="ASTRA14 paired lane and S4 construction with fresh 16-seed-task-depth RNG. 32 rows/task/depth/seed per stress, depths 4/8/16/32. 64 canonical training rows per cell for histogram 1-NN BagPool. Exact Dijkstra, reach and directed S4 CPU replay. Path pairs preserve degree, weight multiset and full token histogram. Word pairs swap adjacent factors.",
            dispatch="Host typed headers before GPU reads. S_perm, S_relabel, S_interleave, S_mixed_batch. Mixed combines all three changes and shuffles 96 structured with 48 Wiki and 48 MBPP test rows in one padded GPU slab per depth. Scatter logits and exact witnesses back. 36 repeats per metered aggregate. Count logical serialized tokens including cue, excluding padding. Score final repetition only.",
            text="All 256 Wiki and 64 MBPP code test windows, batch 32 x 64. Check all float32 bytes standalone vs pure and mixed text subbatch. 8 alternating paired blocks of 80 calls after warmup. Compare sum of wall times with resident inputs, includes header routing, excludes common packaging. Count 64 payload bytes per text row.",
            gate="Every seed and cell >=99.5% correct, all witnesses verified, all pair contrasts 100%, BagPool <=50%, text logits bitwise identical, pure routed/standalone overhead strictly <5% per seed. PARTIAL for latency-only miss.",
        ),
        replay="Require no bare asserts, >=40 semantic/source mutation kills at 100%, identical stdout SHA256 under -I -B, -I -O -B, -I -B -W error.",
    )
    pre["sealed_ns"] = time.time_ns()
    write("PREREGISTRATION.json", pre, True)
    pin = filehash("PREREGISTRATION.json") + "  PREREGISTRATION.json\n"
    Path("PREREGISTRATION.sha256").write_text(pin)
    for name in ["PREREGISTRATION.json", "PREREGISTRATION.sha256"]:
        Path(name).chmod(0o444)
    print(pin, end="")
