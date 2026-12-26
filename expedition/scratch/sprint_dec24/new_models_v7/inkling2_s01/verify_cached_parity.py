#!/usr/bin/env python3
"""Guarded replay of hybrid greedy decoding against the all-cold path."""
import gc
import hashlib
import json
import os
from pathlib import Path
import runpy
import sys
from types import SimpleNamespace

root = Path(__file__).resolve().parent
builder = root / "build_inkling2_s01_rtx3080.py"
b = SimpleNamespace(**runpy.run_path(str(builder)))
require = b.require


def replay(torch, r, plan, path, nvml):
    args = SimpleNamespace(snapshot=b.CACHE/"snapshots"/plan["snapshot"],
                           hot_per_layer=plan["hot_per_layer"], context=plan["context"])
    audit, shard, prefix, tensors = b.audit(args)
    model, dests, act = b.model_schema(args.snapshot, tensors, torch)
    require(b.load_trunk(model, dests, shard, torch)==plan["gpu_trunk_bytes"], "trunk mismatch")
    store = b.ExpertStore(shard, prefix, tensors, audit["expert_transfer_bytes_by_layer"], torch)
    b.install_experts(model, store, act, torch)
    def generate():
        store.reset()
        x = torch.tensor([r["corpus_ids"]["held_target"][0][:32]], device="cuda:0")
        cache = b.new_cache(model.config.text_config)
        hashes, ids = [], []
        for _ in range(17):
            y = model(x, cache=cache, use_cache=True, logits_to_keep=1).logits
            hashes.append(hashlib.sha256(y.contiguous().cpu().numpy().data).hexdigest())
            x = y.argmax(-1)
            ids.append(x.item())
        require(store.visits==17*48 and cache.get_seq_length()==48, "replay shape")
        return dict(logits_sha256=hashes, ids=ids, expert_h2d_bytes=store.h2d)
    try:
        with nvml.phase(b.SLICE_LIMIT) as meter:
            cold = generate()
            store.replace_hot({int(k):v for k,v in r["masks"]["slice"].items()})
            hybrid = generate()
            torch.cuda.synchronize()
        prior = r["timings"]["hybrid"]
        same = (cold["logits_sha256"]==hybrid["logits_sha256"] and
                cold["ids"]==hybrid["ids"]==[prior["first_token"],*prior["generated_ids"]])
        res = dict(all_cold=cold, hybrid=hybrid, exact=same, logits_compared=17*200058,
                   telemetry=meter.metrics(), **b.memory_stats(torch,meter))
        b.save(path,res)
        require(same, "cached output drift")
        return res
    finally:
        os.close(store.fd)


def main():
    b.authorize()
    require(os.environ["HF_HUB_OFFLINE"]=="1" and
            os.environ["PYTORCH_CUDA_ALLOC_CONF"]=="expandable_segments:True", "offline/allocator")
    path = Path(sys.argv[1])
    require(not path.exists(), "use a fresh output file")
    r = json.loads((root/"INKLING2_LIVE_VERDICT.json").read_text())
    for p in [builder,root/"s01_unpack.py"]:
        require(b.file_hash(p)==r["sha256"][p.name], p.name)
    nvml = b.Nvml(0)
    require(nvml.name==r["gpu"] and nvml.memory()[1]<256*b.MIB,"device")
    import torch
    torch.cuda.set_device(0)
    torch.empty(1,device="cuda:0")
    torch.cuda.reset_peak_memory_stats(0)
    torch.cuda.set_per_process_memory_fraction(.72,0)
    try:
        with torch.inference_mode():
            res = replay(torch,r,r["plan"],path,nvml)
    finally:
        gc.collect()
        torch.cuda.synchronize()
        torch.cuda.empty_cache()
        nvml.close()
        allocated = torch.cuda.memory_allocated(0)
        print("exit_torch_allocated_bytes",allocated,flush=True)
        require(allocated==0,"CUDA leak")
    res["exit_torch_allocated_bytes"] = allocated
    b.save(path,res)
    print("cached parity",res["exact"],res["logits_compared"])


if __name__=="__main__":
    main()
