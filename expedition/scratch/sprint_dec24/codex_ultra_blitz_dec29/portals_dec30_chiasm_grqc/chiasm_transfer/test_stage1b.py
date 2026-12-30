"""Isolated CPU integration test on disposable copies. No device enumeration."""
import os
os.environ.update(CUDA_VISIBLE_DEVICES="", HIP_VISIBLE_DEVICES="", ROCR_VISIBLE_DEVICES="",
                  OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1", WEIGHTS="0")
from collections import Counter
import itertools
import json
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from prepare_stage1b import prepare


def require(condition, msg):
    if not condition:
        raise ValueError(msg)


def test(directory):
    import torch
    def forbidden(*args, **kwargs):
        raise RuntimeError("accelerator initialization forbidden")
    torch.cuda._lazy_init = forbidden
    torch.cuda.is_available = lambda: False
    torch.cuda.device_count = lambda: 0
    torch.set_num_threads(1)
    torch.random.default_generator.manual_seed(24017)
    sys.path.insert(0, str(directory))
    from stage1b_gate import Stage1b, proposal_indices
    from reader import extract, predict, pack
    from training import train
    from training_data import batches
    from benchmark_gen import generated
    from graph_ledger import Event, Ledger
    from diagnostic_replay import replay
    import run_gpu_stage1 as harness
    from types import SimpleNamespace

    tags = torch.tensor(list(itertools.product(range(6), repeat=4)))
    logits = torch.nn.functional.one_hot(tags, 6).float()
    names = ["Ada", "Bo", "Cora", "Di"]
    count = 0
    for length in range(5):
        idx, valid = proposal_indices(logits, [length]*len(tags))
        for vec, (s, r, o), ok in zip(logits.tolist(), idx.tolist(), valid.tolist(), strict=True):
            event = extract(names[:length], vec[:length], [1, 0, 0, 0])
            require(ok == event.valid(), "proposal validity")
            if ok:
                require(event.triple == (names[s], vec[r].index(1)-3, names[o]), "pointer ordering")
            count += 1
    net = Stage1b()
    params = sum(p.numel() for p in net.parameters())
    require(params == 124618 and net.ff[0].out_features == 128, "budget")
    # Three copies of the same clause, the third has a malformed proposal.
    words = torch.randn(1, 4, 64).expand(3, -1, -1)
    ctx = torch.randn(1, 64).expand(3, -1)
    labels = torch.tensor([[1,3,2,0], [2,3,1,0], [1,3,0,0]])
    z = torch.nn.functional.one_hot(labels, 6).float()
    out, aux = net.decision(words, ctx, z, [4, 4, 4])
    require(not torch.equal(out[0],out[1]), "operands ignored")
    out2, _ = net.decision(words*2, ctx, z, [4, 4, 4])
    require(torch.equal(out[2],out2[2]), "malformed leaked operands")
    loss = net.operation_loss(out, torch.tensor([0, -100, 2]), aux)
    loss.backward()
    require(net.hist[1, 0].sum() == 1 and net.hist[0, 2].sum() == 1 and net.hist.sum() == 2, "counts")
    require(net.projection.weight.grad.abs().sum() > 0, "missing projection gradient")
    joint = net.hist.float()+0.5
    require(torch.allclose(net.log_offsets().exp(), joint/joint.sum((1,2),keepdim=True)), "Bayes identity")
    table = Ledger()
    require(table.apply(Event("WRITE")).effect == "INVALID" and not table.rows, "invalid write")
    net = Stage1b()
    before = net.projection.weight.clone().detach()
    train(net, 24017, 3)
    require(net.hist.sum() == 93 and not torch.equal(before, net.projection.weight), "training integration")
    hist = net.hist.clone()
    case = generated(24017, 4096, 3, "negated", "train")
    pred = predict(net, case.text, Counter(), lambda: None)
    require(replay(case, pred)[0] == pred.answer, "ledger parity")
    require(torch.equal(hist, net.hist), "evaluation updated counts")
    try:
        net.operation_loss(out, torch.tensor([0,-100,2]), aux)
    except RuntimeError:
        pass
    else:
        raise ValueError("test-time update allowed")
    a = pack([b"Ada likes Bo.", b"Cora likes Di."], net.spec.mode)
    b = pack([b"Ada likes Bo.", b"Dora likes Di."], net.spec.mode)
    def first(rows):
        w, c, _ = net.encode(rows)
        return net.proposal_heads(w,c,[len(ws) for _,ws in rows])[1][0]
    require(torch.equal(first(a),first(b)), "future clause leakage")
    # CPU branch of the original harness, with the real patch and a fixed two-step smoke.
    common = {}
    for arm in ("0", "1"):
        d = harness.measure(arm, 24017, SimpleNamespace(smoke_cpu=True, system_uj=None), None, common, None)
        require(set(d) == {"102/16384","ood/4096"}, "smoke coverage")
    for seed in (24017,24043,24089):
        for rows,q,_ in batches(seed,384):
            pairs = [ev for _,ev,_ in rows[-5:]]
            require(len({ev.triple for ev in pairs}) == 1 and len(rows) == 32 and q < 27, "matched blocks")
            require(Counter(ev.op for ev in pairs) == {"WRITE":1,"REJECT":3,"RETRACT":1}, "quintet")
    return dict(device="cpu", torch=torch.__version__, parameters=params, tag_cases=count,
                matched_blocks=1152, updates_at_width64=3, training_targets=int(hist.sum()),
                histogram_bytes=hist.element_size()*hist.numel(), original_and_matched_seals_checked=True,
                forward_backward=True, ledger_parity=True, frozen_evaluation=True, causal=True,
                smoke_arms=["0","1"], smoke_banks=sorted(d))


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=HERE) as d:
        root = Path(d)
        prepare(root/"original")
        prepare(root/"control", matched=True, control=True)
        prepare(root/"patched", matched=True)
        print(json.dumps(test(root/"patched"), sort_keys=True, indent=2))
