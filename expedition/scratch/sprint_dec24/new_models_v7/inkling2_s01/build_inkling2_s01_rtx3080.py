#!/usr/bin/env python3
"""Offline text-only S-01 builder. Dry-run is stdlib, safetensors headers only."""
from collections import Counter, defaultdict
import argparse
import ctypes
import gc
import hashlib
import json
import math
import os
from pathlib import Path
import re
import resource
import importlib.util
import random
import sys
import struct
import time
from threading import Event, Thread

GIB = 1 << 30
MIB = 1 << 20
SLICE_LIMIT = 13 * GIB // 2
HYBRID_LIMIT = SLICE_LIMIT
RUNTIME_RESERVE = 1 * GIB
REVISION = "c9d028302cd0f035fdf8e7e91f089a4ce94d2195"
CACHE = Path.home() / ".cache/huggingface/hub/models--thinkingmachines--Inkling-2-Mini"
STAGING = Path.home() / "hf-releases"
LAYERS = re.compile(r"model\.llm\.layers\.(\d+)\.(.+)")
DTYPE_BYTES = {"BF16": 2, "F32": 4, "F8_E4M3": 1, "U8": 1}
FP4 = (0., .5, 1., 1.5, 2., 3., 4., 6., -0., -.5, -1., -1.5, -2., -3., -4., -6.)
APPLICATIONS = (*range(18), *range(6, 18), *range(6, 18), *range(18, 24))
FP32_SOURCE = ("mlp.gate.", "attn_sconv.", "mlp_sconv.",
               "attn_res.", "middle_cycle_cross_pass_",
               ".gain_weight", ".forget_weight")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read_json(path):
    return json.loads(path.read_text())


def header(path, allowed=None):
    """Read only the bounded JSON portion of a safetensors file."""
    size = path.stat().st_size
    with path.open("rb") as stream:
        prefix = stream.read(8)
        require(len(prefix) == 8, f"missing safetensors prefix {path}")
        length = struct.unpack("<Q", prefix)[0]
        require(0 < length <= min(8 * MIB, size - 8), f"invalid header length {path}")
        tensors = json.loads(stream.read(length))
    tensors.pop("__metadata__", None)
    intervals = sorted((v["data_offsets"], k) for k, v in tensors.items())
    cursor = 0
    for (begin, end), key in intervals:
        item = tensors[key]
        require(begin == cursor <= end <= size - 8 - length, f"invalid offsets {key}")
        if allowed is not None:
            width = allowed[item["dtype"]]
            require(end - begin == math.prod(item["shape"]) * width, f"invalid shape {key}")
        cursor = end
    require(cursor == size - 8 - length, f"unexpected trailing bytes {path}")
    return 8 + length, tensors


def payload(item):
    begin, end = item["data_offsets"]
    return end - begin


def layer_id(key):
    found = LAYERS.fullmatch(key)
    return int(found[1]) if found else None


def is_expert(key):
    return ".mlp.experts." in key


def is_epilogue(key):
    return key == "model.llm.unembed.weight"


def runtime_width(key):
    fp32 = key.endswith((".k_sconv.weight", ".v_sconv.weight"))
    fp32 = fp32 or any(part in key for part in FP32_SOURCE)
    return 4 if fp32 else 2


def audit(args):
    root = args.snapshot
    config = read_json(root / "config.json")["text_config"]
    cfg = config["loop_config"]
    start, stop, passes = (cfg[k] for k in ("core_start", "core_end", "num_passes"))
    n = config["num_hidden_layers"]
    top = config["num_experts_per_tok"]
    experts = config["n_routed_experts"]
    require((n, start, stop, passes, top, experts) == (24, 6, 18, 3, 8, 128),
            "unexpected checkpoint topology")
    require(top <= args.hot_per_layer <= experts, "hot-per-layer must be 8..128")
    index = read_json(root / "model.safetensors.index.json")
    files = set(index["weight_map"].values())
    require(len(files) == 1, "expected one indexed checkpoint shard")
    shard = root / next(iter(files))
    archive, tensors = header(shard, DTYPE_BYTES)
    require(tensors.keys() == index["weight_map"].keys(), "header/index key mismatch")
    require(sum(map(payload, tensors.values())) == index["metadata"]["total_size"],
            "header/index payload mismatch")
    mtp_prefix, mtp = header(root / "mtp.safetensors", DTYPE_BYTES)
    counters = defaultdict(Counter)
    expert_cost = Counter()
    expert_content = Counter()
    core_bytes = 0
    for key, item in tensors.items():
        lid = layer_id(key)
        count, wire = math.prod(item["shape"]), payload(item)
        if key.startswith("model.visual."):
            zone, part = "vision", "vision"
        else:
            require(key.startswith("model.llm."), f"unknown scope {key}")
            zone = ("global_text" if lid is None else "loop" if start <= lid < stop else "outer")
            if is_expert(key):
                require(item["shape"][0] in (1, experts), f"invalid expert layout {key}")
                part = "expert_weights" if key.endswith(("w13_weight", "w2_weight")) else "expert_format_aux"
                # The runtime stages the two shared denominators with each NVFP4 expert.
                expert_cost[lid] += wire if item["shape"][0] == 1 else wire // experts
                if part == "expert_weights" and item["dtype"] == "U8":
                    count *= 2
                if part == "expert_weights":
                    expert_content[lid] += count // experts
            else:
                if key == "model.llm.embed.weight":
                    part = "embedding"
                elif is_epilogue(key):
                    part = "head"
                elif ".mlp.gate." in key:
                    part = "router"
                elif "sconv" in key:
                    part = "sconv"
                elif ".controllers." in key:
                    part = "loop_controller"
                elif ".attn." in key:
                    part = "attention"
                else:
                    part = "norms_and_residual_queries"
                runtime_count = count
                if is_epilogue(key):
                    runtime_count = config["unpadded_vocab_size"] * config["hidden_size"]
                core_bytes += runtime_count * runtime_width(key)
        row = counters[f"{zone}/{part}"]
        row.update(tensors=1, logical_values=count, payload_bytes=wire)
    mult = {i: passes if start <= i < stop else 1 for i in range(n)}
    by_dtype = Counter()
    for key, item in tensors.items():
        by_dtype[item["dtype"]] += payload(item)
    local = set(config["local_layer_ids"])
    local_apps = sum(mult[i] for i in local)
    full_apps = sum(mult.values()) - local_apps
    require(2 <= args.context <= 1024, "context must be 2..1024")
    kv = (local_apps * min(config["sliding_window_size"], args.context) +
          full_apps * args.context) * 2 * config["num_key_value_heads"] * config["head_dim"] * 2
    conv = sum(mult.values()) * 2 * (config["hidden_size"] +
             config["num_key_value_heads"] * config["head_dim"]) * config["sconv_kernel_size"] * 4
    costs = dict(sorted(expert_cost.items()))
    one_each = sum(costs.values())
    ring = max(costs.values())
    hot = args.hot_per_layer * one_each
    native_nonexpert = sum(row["logical_values"] for tag, row in counters.items()
                           if not tag.startswith("vision/") and "/expert_" not in tag)
    applied_nonexpert = sum(
        math.prod(item["shape"]) * mult.get(layer_id(key), 1)
        for key, item in tensors.items() if key.startswith("model.llm.") and not is_expert(key)
    )
    source_active_expert = top * sum(expert_content.values())
    applied_expert = top * sum(expert_content[i]*mult[i] for i in mult)
    runtime_floor = core_bytes + hot + ring + kv + conv
    require(runtime_floor + RUNTIME_RESERVE <= HYBRID_LIMIT,
            "planned runtime plus reserve exceeds 6.5 GiB; reduce --hot-per-layer or --context")
    h1 = read_json(STAGING / "Inkling-2-Mini-Siliquant-A16-H1/siliquant_h1_receipt.json")
    old = read_json(STAGING / "staging-siliinkling-2-mini-forma-v2/siliquant_verification_receipt.json")
    report = {
        "snapshot": root.name, "index_ref_main": (CACHE / "refs/main").read_text().strip(),
        "main_payload_bytes": index["metadata"]["total_size"], "main_header_bytes": archive,
        "source_dtype_bytes": dict(by_dtype), "tensor_map": dict(counters),
        "vision_and_mtp_excluded": {"mtp_tensors": len(mtp), "mtp_header_bytes": mtp_prefix,
                                    "mtp_payload_bytes": sum(map(payload, mtp.values()))},
        "prior_h1": {k: h1[k] for k in ("layers_converted", "is_full_conversion",
                                      "silinative_wire_text_bytes", "peak_rss_bytes")},
        "prior_forma": {"verdict": old["overall_verdict"], "wire": old["wire_accounting"]},
        "logical_text_parameters": native_nonexpert + experts * sum(expert_content.values()),
        "logical_nonexpert_text_parameters": native_nonexpert,
        "active_unique_layer_slot_parameters": native_nonexpert + source_active_expert,
        "active_application_weight_equivalents": applied_nonexpert + applied_expert,
        "expert_parameters_per_id_by_layer": dict(expert_content),
        "expert_transfer_bytes_by_layer": costs,
        "full_local_applications": [full_apps, local_apps],
        "context": args.context, "hot_per_layer": args.hot_per_layer,
        "hybrid_max_hot_per_layer": min(experts, (HYBRID_LIMIT - RUNTIME_RESERVE -
                                                   core_bytes - ring - kv - conv)//one_each),
        "slice_max_hot_per_layer": min(experts, (SLICE_LIMIT - RUNTIME_RESERVE -
                                                  core_bytes - kv - conv)//one_each),
        "gpu_trunk_bytes": core_bytes, "gpu_hot_packed_bytes": hot,
        "cpu_pinned_ring_bytes": ring, "gpu_ring_bytes": ring, "kv_bytes": kv,
        "conv_state_bytes": conv, "static_plus_cache_tensor_bytes": runtime_floor,
        "runtime_reserve_bytes": RUNTIME_RESERVE,
        "hybrid_plan_total_bytes": runtime_floor + RUNTIME_RESERVE,
        "slice_plan_total_bytes": runtime_floor - ring + RUNTIME_RESERVE,
        "hybrid_limit_bytes": HYBRID_LIMIT, "slice_limit_bytes": SLICE_LIMIT,
        "cold_bytes_per_token_max": top * sum(costs[i]*mult[i] for i in mult),
        "all_source_expert_payload_bytes": sum(payload(v) for k, v in tensors.items() if is_expert(k)),
    }
    return report, shard, archive, tensors


def model_schema(snapshot, tensors, torch):
    """Use installed HF mapping and meta only. Validate all trunk destinations."""
    from transformers.conversion_mapping import get_model_conversion_mapping
    from transformers.core_model_loading import WeightRenaming, WeightConverter, rename_source_key
    from transformers.models.inkling2_loop.configuration_inkling2_loop import Inkling2LoopConfig
    from transformers.models.inkling2_loop.modeling_inkling2_loop import (
        Inkling2LoopForConditionalGeneration, Inkling2LoopSoftcappedSwiGLU,
    )

    cfg = Inkling2LoopConfig.from_pretrained(str(snapshot), local_files_only=True)
    if hasattr(cfg, "quantization_config"):
        del cfg.quantization_config
    with torch.device("meta"):
        model = Inkling2LoopForConditionalGeneration(cfg)
        model.model.vision_tower = None
        for layer in model.model.language_model.layers:
            layer.mlp.experts = torch.nn.Identity()
    mapping = get_model_conversion_mapping(model)
    renames = [m for m in mapping if isinstance(m, WeightRenaming)]
    converts = [m for m in mapping if isinstance(m, WeightConverter)]
    expected = model.state_dict()
    destinations = defaultdict(list)
    for key, value in tensors.items():
        if not key.startswith("model.llm.") or is_expert(key):
            continue
        dest, _ = rename_source_key(key, renames, converts, meta_state_dict=expected,
                                    base_model_prefix=model.base_model_prefix)
        require(dest in expected, f"unmapped trunk weight {key} -> {dest}")
        destinations[dest].append(key)
        if dest.endswith("message_input.query"):
            require(math.prod(value["shape"]) * 2 == expected[dest].numel(), key)
        elif not is_epilogue(key):
            require(tuple(value["shape"]) == tuple(expected[dest].shape), key)
        else:
            require(value["shape"][1] == expected[dest].shape[1] and
                    value["shape"][0] >= expected[dest].shape[0], key)
    require(destinations.keys() == expected.keys(), f"missing trunk: {expected.keys()-destinations.keys()}")
    for dest, keys in destinations.items():
        require(len(keys) == (2 if dest.endswith("message_input.query") else 1), dest)
    return model.eval(), destinations, Inkling2LoopSoftcappedSwiGLU


class Nvml:
    """Physical-device NVML sampling, independent of the CUDA allocator."""
    class Memory(ctypes.Structure):
        _fields_ = [("version", ctypes.c_uint)] + [
            (name, ctypes.c_ulonglong) for name in ("total", "reserved", "free", "used")]

    def __init__(self, index):
        self.lib = ctypes.CDLL("libnvidia-ml.so.1")
        self.call("nvmlInit_v2")
        self.dev = ctypes.c_void_p()
        self.call("nvmlDeviceGetHandleByIndex_v2", ctypes.c_uint(index), ctypes.byref(self.dev))
        name = ctypes.create_string_buffer(96)
        self.call("nvmlDeviceGetName", self.dev, name, ctypes.c_uint(len(name)))
        self.name = name.value.decode()
        uuid = ctypes.create_string_buffer(96)
        self.call("nvmlDeviceGetUUID", self.dev, uuid, ctypes.c_uint(len(uuid)))
        self.uuid = uuid.value.decode()

    def call(self, name, *args):
        ret = getattr(self.lib, name)(*args)
        if ret:
            raise RuntimeError(f"{name} returned {ret}")

    def memory(self):
        info = self.Memory()
        info.version = ctypes.sizeof(info) | (2 << 24)
        self.call("nvmlDeviceGetMemoryInfo_v2", self.dev, ctypes.byref(info))
        self.system_reserved = info.reserved
        return info.total, info.used

    def phase(self, limit):
        return NvmlPhase(self, limit)

    def close(self):
        self.call("nvmlShutdown")


class NvmlPhase:
    def __init__(self, nvml, limit):
        self.nvml = nvml
        self.limit = limit
        self.peak = 0
        self.samples = []
        self.stop = Event()
        self.error = None
        self.thread = Thread(target=self.poll, daemon=True)

    def sample(self):
        _, used = self.nvml.memory()
        self.peak = max(self.peak, used)
        power = ctypes.c_uint()
        temp = ctypes.c_uint()
        self.nvml.call("nvmlDeviceGetPowerUsage", self.nvml.dev, ctypes.byref(power))
        self.nvml.call("nvmlDeviceGetTemperature", self.nvml.dev, 0, ctypes.byref(temp))
        self.samples.append((time.perf_counter(), power.value/1000, temp.value))

    def metrics(self, tokens=None):
        self.check()
        times, watts, temps = zip(*self.samples)
        seconds = times[-1]-times[0]
        joules = sum((b[0]-a[0])*(a[1]+b[1])/2 for a,b in zip(self.samples,self.samples[1:]))
        data = dict(seconds=seconds, nvml_avg_power_w=joules/seconds, energy_wh_run=joules/3600,
                    temperature_c_start=temps[0], temperature_c_max=max(temps), temperature_c_end=temps[-1],
                    peak_nvml_device_used_bytes=self.peak, nvml_samples=len(times))
        if tokens:
            data.update(tokens=tokens, tok_s=tokens/seconds, energy_j_per_tok=joules/tokens,
                        energy_tok_per_j=tokens/joules)
        return data

    def poll(self):
        try:
            while not self.stop.wait(.025):
                self.sample()
        except Exception as error:
            self.error = error

    def __enter__(self):
        self.sample()
        self.thread.start()
        return self

    def __exit__(self, *_):
        self.stop.set()
        self.thread.join()
        self.sample()

    def check(self):
        if self.error:
            raise self.error
        require(self.peak <= self.limit, f"sampled NVML device bytes {self.peak} exceed {self.limit}")


def a3(torch, x):
    """Per-token row Q1.15 fake quantization with causal, row-local scale."""
    value = x.float()
    step = value.abs().amax(-1, keepdim=True) / 32767
    step = torch.where(step > 0, step, 1.)
    return ((value / step).round().clamp(-32767, 32767) * step).to(x.dtype)


def new_cache(config):
    from transformers.cache_utils import DynamicCache

    class TapCache(DynamicCache):
        def update_conv_state(self, conv_states, layer_idx, state_idx=0, **kwargs):
            # Dynamic K/V conv omits this argument in the cached modeling code.
            # A one-token first call would otherwise allocate a one-tap cache.
            kwargs.setdefault("conv_kernel_size", config.sconv_kernel_size)
            return super().update_conv_state(conv_states, layer_idx, state_idx, **kwargs)

    return TapCache(config=config)


def position_checks(torch, config):
    from transformers.models.inkling2_loop.modeling_inkling2_loop import (
        Inkling2LoopDynamicShortConvolution, Inkling2LoopLogScale,
    )
    native = Inkling2LoopLogScale(config)
    positions = torch.tensor([[0, 8191, 8192, 16383, 1048575]], device="cpu")
    ones = torch.ones((1, positions.numel(), 1, 1), device="cpu")
    observed = native(ones, positions).flatten()
    n, alpha = config.log_scaling_n_floor, config.log_scaling_alpha
    require((n, alpha) == (8192, .1) and not list(native.parameters()) and not list(native.buffers()),
            "unexpected native LogScale")
    formula = torch.tensor([1 + alpha*math.log(max((p+1)/n, 1)) for p in positions.flatten().tolist()])
    torch.testing.assert_close(observed, formula, rtol=1e-6, atol=1e-7)
    p = torch.arange(config.max_position_embeddings if hasattr(config, "max_position_embeddings") else 1048576)
    require(p.numel() == 1048576, "unexpected context")
    actual = native(ones[:, :1].expand(1, len(p), 1, 1), p[None]).flatten()
    expected = 1. + .1 * torch.log(torch.clamp((p.float()+1.)/8192., min=1.))
    require(torch.equal(actual, expected), "native LogScale mismatch")
    # Candidate relative log bias as used in Daughter, with fixed Inkling alpha.
    def logpower(distance):
        return -alpha * math.log(2 if distance == 0 else distance)
    require(logpower(1) > logpower(0) == logpower(2) > logpower(8), "LogPower-Pos ordering")
    require(not math.isclose(logpower(8191), float(observed[1])), "unexpected native scaling equivalence")
    x = torch.tensor([[[.25, .125], [.125, .75], [1200., -15.]]])
    require(torch.equal(a3(torch, x)[:, :2], a3(torch, x[:, :2])), "A3 prefix drag")
    conv = Inkling2LoopDynamicShortConvolution(2, 2, 1, 4, 5, 0)
    with torch.no_grad():
        conv.static_weight.fill_(.25)
        conv.weight_proj.weight.fill_(.125)
        rows = a3(torch, torch.tensor([[[1., 2.], [3., 4.], [5., 6.], [1., 3.], [8., 1.]]]))
        cache = new_cache(config)
        one_at_a_time = torch.cat([conv(row, row, cache=cache) for row in rows.split(1, dim=1)], dim=1)
        torch.testing.assert_close(one_at_a_time, conv(rows, rows))
        torch.testing.assert_close(conv(rows[:, :3], rows[:, :3]), one_at_a_time[:, :3])
        require(cache.get_conv_state(5, state_idx=0).shape[-1] == 4, "dynamic conv cache width")
    return {"native_parameters": 0, "logpower_parameters": 0, "additive_logpower_equivalent": False, "native_fp32_exact_positions": len(p), "floor": n, "alpha": alpha,
            "native_scales": observed.tolist(), "a3_causal_conv_prefix_and_cache": "pass"}


class ExpertStore:
    """Packed native bytes backed by local disk with one reusable pinned DMA slot."""
    def __init__(self, shard, archive, tensors, costs, torch):
        self.torch = torch
        self.fd = os.open(shard, os.O_RDONLY)
        self.ranges = {}
        self.costs = costs
        for lid, cost in costs.items():
            pfx = f"model.llm.layers.{lid}.mlp.experts."
            order = [k for proj in ("w13", "w2") for suffix in ("", "_scale", "_amax", "_outer_scale_denominator")
                     if (k := f"{pfx}{proj}_weight{suffix}") in tensors]
            fields = []
            offset = 0
            for key in order:
                item = tensors[key]
                count, *shape = item["shape"]
                length = payload(item) // count
                begin = archive + item["data_offsets"][0]
                fields.append((begin, length, count, offset, shape, item["dtype"]))
                offset += length
            require(offset == cost, f"layer {lid}: packing budget drift")
            self.ranges[lid] = fields
        self.pin = torch.empty(max(costs.values()), dtype=torch.uint8, pin_memory=True)
        self.pin_view = memoryview(self.pin.numpy())
        self.ring = torch.empty_like(self.pin, device="cuda:0")
        self.fp4 = torch.tensor(FP4, device="cuda:0")
        self.hot = {}
        self.mode = "native"
        self.fp8 = torch.arange(256, dtype=torch.uint8, device="cuda:0").view(torch.float8_e4m3fn).float()
        spec = importlib.util.spec_from_file_location("s01_unpack", Path(__file__).with_name("s01_unpack.py"))
        mod = importlib.util.module_from_spec(spec)
        sys.modules[spec.name] = mod
        spec.loader.exec_module(mod)
        self.kernel = mod.unpack
        self.profile = False
        self.reset()

    def upload(self, lid, eid, keep=False):
        # copy_ is deliberately synchronized before reuse of either DMA slot.
        for begin, size, count, out, _, _ in self.ranges[lid]:
            actual = os.preadv(self.fd, [self.pin_view[out:out+size]],
                               begin + (eid*size if count > 1 else 0))
            require(actual == size, f"short expert read L{lid} E{eid}")
        cost = self.costs[lid]
        dst = (self.torch.empty(cost, device="cuda:0", dtype=self.torch.uint8)
               if keep else self.ring[:cost])
        dst.copy_(self.pin[:cost], non_blocking=True)
        self.torch.cuda.current_stream().synchronize()
        if keep:
            self.hot[lid, eid] = dst
        else:
            self.h2d += cost
            self.cold += 1
        return dst

    def release_transfer_slot(self):
        self.pin_view.release()
        self.pin = None
        self.ring = None

    def unpack(self, lid, packed, which, check=False):
        torch = self.torch
        fields = self.ranges[lid]
        nv = len(fields) == 8
        n = len(fields)//2
        parts = fields[n*which:n*(which+1)]
        raw, scale = [packed[start:start+size] for _, size, _, start, _, _ in parts[:2]]
        factor = packed[parts[2][3]:parts[2][3]+8].view(torch.float32) if nv else self.fp4
        out = torch.empty((2304, 1152 if which else 2304), device="cuda:0", dtype=torch.bfloat16)
        self.kernel[(out.numel()//512,)](raw, scale, factor, self.fp4, self.fp8, out, nv, not which, 512)
        if check:
            from transformers.core_model_loading import Inkling2LoopDequantizeExperts, Interleave
            types = {"F8_E4M3": torch.float8_e4m3fn, "F32": torch.float32, "U8": torch.uint8}
            src = {i: packed[start:start+size].view(types[kind]).reshape(1, *shape)
                   for i, (_, size, _, start, shape, kind) in enumerate(parts)}
            ref = Inkling2LoopDequantizeExperts().convert(src, range(4), ["w"])["w"]
            if not which:
                ref = Interleave(dim=1).convert({"w": ref}, ["w"], ["w"])["w"]
            require(torch.equal(ref[0].view(torch.uint8), out.view(torch.uint8)), f"unpack mismatch {lid}/{which}")
        return out

    def reset(self):
        self.routes = defaultdict(Counter)
        self.hits = defaultdict(Counter)
        self.app_hits = defaultdict(Counter)
        self.visits = self.h2d = self.cold = 0

    def replace_hot(self, ids):
        self.hot.clear()
        self.torch.cuda.empty_cache()
        for layer, experts in ids.items():
            for eid in experts:
                self.upload(layer, eid, keep=True)

    def experts(self, lid, act, x, indices, weights):
        torch = self.torch
        app = self.visits % len(APPLICATIONS)
        require(APPLICATIONS[app] == lid, "unexpected 48-application loop order")
        self.visits += 1
        output = torch.zeros_like(x, dtype=torch.float32)
        ids = indices.tolist()
        if self.profile:
            for row, gains in zip(ids, weights.tolist(), strict=True):
                self.hits[lid].update(row)
                self.app_hits[app].update(row)
                self.routes[lid].update(dict(zip(row, gains, strict=True)))
        # One copy per unique ID per application. Fixed row shapes avoid making
        # prefix GEMM algorithms depend on the suffix's expert assignments.
        if len(ids) > 1:
            gain = weights.new_zeros((len(ids), 128)).scatter_(1, indices, weights)
            selected = sorted({e for row in ids for e in row})
        else:
            selected = sorted(ids[0])
        for eid in selected:
            packed = self.hot.get((lid, eid))
            if packed is None:
                if self.mode == "slice":
                    continue
                packed = self.upload(lid, eid)
            gate, up = torch.nn.functional.linear(x, self.unpack(lid, packed, 0)).chunk(2, dim=-1)
            y = torch.nn.functional.linear(act(gate, up), self.unpack(lid, packed, 1))
            w = gain[:, eid:eid+1] if len(ids) > 1 else weights[:, ids[0].index(eid), None]
            output.add_(y * w)
        return output.to(x.dtype)


def load_trunk(model, destinations, shard, torch):
    from safetensors import safe_open

    loaded = {}
    with safe_open(shard, framework="pt", device="cpu") as source:
        for dest, keys in destinations.items():
            dtype = torch.float32 if runtime_width(keys[0]) == 4 else torch.bfloat16
            if len(keys) == 2:
                p = "model.llm.middle_cycle_cross_pass_"
                q = source.get_tensor(p + "queries").unflatten(0, (-1, 2))
                kv = source.get_tensor(p + "kv_queries").unflatten(0, (-1, 2))
                value = torch.cat([q[:, :1], kv, q[:, 1:]], dim=1)
            elif is_epilogue(keys[0]):
                value = source.get_slice(keys[0])[:model.config.text_config.unpadded_vocab_size]
            else:
                value = source.get_tensor(keys[0])
            loaded[dest] = value.to(device="cuda:0", dtype=dtype)
    model.load_state_dict(loaded, assign=True, strict=True)
    model.requires_grad_(False)
    return sum(v.numel() * v.element_size() for v in loaded.values())


def install_experts(model, store, act_class, torch):
    class StreamedExperts(torch.nn.Module):
        def __init__(self, lid):
            super().__init__()
            self.lid = lid
            self.act = act_class(model.config.text_config)

        def forward(self, hidden_states, top_k_index, top_k_weights):
            return store.experts(self.lid, self.act, hidden_states, top_k_index, top_k_weights)

    for lid, layer in enumerate(model.model.language_model.layers):
        layer.mlp.experts = StreamedExperts(lid)


def read_corpus(path, tokenizer, context):
    fixture = {"profile_target": ["def add(x, y): return x + y"],
               "profile_reference": ["The water was cold and still."],
               "held_target": ["for x in xs: print(x)"],
               "held_reference": ["She opened the bedroom window."]}
    corpus = read_json(path) if path else fixture
    require(set(corpus) == set(fixture), "corpus must contain the four profile_/held_ partitions")
    texts = []
    data = {}
    for part, entries in corpus.items():
        require(isinstance(entries, list) and entries and all(isinstance(x, str) for x in entries), part)
        texts.extend(x.strip() for x in entries)
        data[part] = [tokenizer.encode(x, add_special_tokens=False) for x in entries]
        require(all(2 <= len(ids) <= context for ids in data[part]), f"invalid token length in {part}")
    require(len(set(texts)) == len(texts), "duplicate corpus texts across or within partitions")
    return data


def authorize():
    require(os.environ.get("CUDA_VISIBLE_DEVICES") == "0",
            "live run requires CUDA_VISIBLE_DEVICES=0 for the guarded physical RTX 3080")
    lock = os.environ.get("ALETHEIA_RESOURCE_GUARD_LOCK")
    require(os.environ.get("ALETHEIA_RESOURCE_GUARD_ACTIVE") == "1" and lock,
            "use host_resource_guard.py --exec --require-gpu-idle")
    target = Path(lock).resolve(strict=True)
    require(any(fd.resolve() == target for fd in Path("/proc/self/fd").iterdir()),
            "guard flock descriptor was not inherited")


def save(path, result):
    tmp = path.with_suffix(".json.tmp")
    with tmp.open("w") as sink:
        json.dump(result, sink, indent=2, sort_keys=True, allow_nan=False)
        sink.write("\n")
        sink.flush()
        os.fsync(sink.fileno())
    os.replace(tmp, path)


def file_hash(path):
    with path.open("rb") as src:
        return hashlib.file_digest(src, "sha256").hexdigest()


def summarize(hist, ids):
    counts = [hist[i] for i in range(128)]
    total = sum(counts)
    entropy = -sum(n/total*math.log2(n/total) for n in counts if n)
    return dict(counts=counts, entropy_bits=entropy, effective_experts=2**entropy,
                unique=sum(n > 0 for n in counts), total=total,
                top8_share=sum(sorted(counts, reverse=True)[:8])/total,
                topk_share=sum(sorted(counts, reverse=True)[:len(ids)])/total,
                selected_share=sum(counts[i] for i in ids)/total)


def profile_stats(trace, mask):
    hits, mass, by_app = trace
    layers = [summarize(hits[i], mask[i]) for i in range(24)]
    apps = [summarize(by_app[a], mask[i]) for a,i in enumerate(APPLICATIONS)]
    for i, layer in enumerate(layers):
        layer["mass_share"] = sum(mass[i][e] for e in mask[i])/sum(mass[i].values())
    return dict(layers=layers, applications=apps,
                layer_mean={k:sum(layer[k] for layer in layers)/24
                            for k in ("entropy_bits", "top8_share", "topk_share", "selected_share", "mass_share")},
                pooled_selected_share=sum(layer["total"]*layer["selected_share"] for layer in layers)/
                                      sum(layer["total"] for layer in layers))


def magnitude_mask(store, k):
    # Squared Frobenius norm across both dequantized BF16 matrices, FP32 reduction.
    values = {}
    for lid in range(24):
        norms = []
        for eid in range(128):
            packed = store.upload(lid, eid)
            norms.append(sum(store.unpack(lid, packed, i, check=eid == 0).float().square().sum()
                             for i in (0, 1)))
        values[lid] = store.torch.stack(norms).tolist()
    return {i: sorted(range(128), key=lambda e: (-v[e], e))[:k] for i,v in values.items()}, values


def memory_stats(torch, meter):
    allocated = torch.cuda.max_memory_allocated(0)
    reserved = torch.cuda.max_memory_reserved(0)
    peak = max(allocated, reserved, meter.peak)
    require(peak <= SLICE_LIMIT, f"memory limit exceeded {peak}")
    return dict(peak_torch_allocated_bytes=allocated, peak_torch_reserved_bytes=reserved,
                peak_nvml_device_used_bytes=meter.peak, peak_vram_gib=peak/GIB)


def experiment(args, report, shard, prefix, tensors, result, nvml, torch):
    from transformers import AutoTokenizer
    model, dests, act = model_schema(args.snapshot, tensors, torch)
    cfg = model.config.text_config
    result["position_check"] = position_checks(torch, cfg)
    tok = AutoTokenizer.from_pretrained(str(args.snapshot), local_files_only=True)
    data = read_corpus(args.corpus, tok, args.context)
    def grams(parts):
        return {tuple(row[i:i+8]) for part in parts for row in data[part] for i in range(len(row)-7)}
    overlap = grams(["profile_target","profile_reference"]) & grams(["held_target","held_reference"])
    require(not overlap, f"calibration/eval share {len(overlap)} token 8-grams")
    result.update(shared_calibration_eval_8grams=len(overlap), corpus_ids=data)
    require(load_trunk(model, dests, shard, torch) == report["gpu_trunk_bytes"], "trunk byte drift")
    store = ExpertStore(shard, prefix, tensors, report["expert_transfer_bytes_by_layer"], torch)
    install_experts(model, store, act, torch)
    rows = {part:[torch.tensor([r], device="cuda:0") for r in seqs] for part,seqs in data.items()}
    scores, traces, timings = {}, {}, {}
    result.update(scores=scores, timings=timings)
    def progress(label):
        save(args.output, result)
        print(time.strftime("%T"), label, flush=True)

    def phase(fn, tokens):
        store.reset()
        torch.cuda.synchronize()
        torch.cuda.reset_peak_memory_stats(0)
        with nvml.phase(SLICE_LIMIT) as meter:
            val = fn()
            torch.cuda.synchronize()
        stats = meter.metrics(tokens)
        stats.update(memory_stats(torch, meter), expert_h2d_bytes=store.h2d,
                     cold_expert_copies=store.cold, applications=store.visits)
        if store.mode == "slice":
            require(store.h2d == 0 and store.ring is None and store.pin is None, "streaming in resident arm")
        return val, stats

    def score(arm, part, trace=False):
        store.profile = trace
        n = sum(t.numel()-1 for t in rows[part])
        def evaluate():
            logits_hash = hashlib.sha256()
            losses = []
            for t in rows[part]:
                y = model(t[:,:-1], use_cache=False).logits[0]
                require(y.shape == (t.numel()-1, 200058), "unpadded output shape")
                v = torch.nn.functional.cross_entropy(y, t[0,1:], reduction="none")
                losses.append(v.tolist())
                logits_hash.update(y.contiguous().cpu().numpy().data)
                del y
            return losses, logits_hash.hexdigest()
        (losses, digest), stats = phase(evaluate, n)
        require(store.visits == 48*len(rows[part]), "wrong application count")
        nll = math.fsum(sum(losses, []))/n
        require(math.isfinite(nll), "nonfinite loss")
        if trace:
            traces[part] = store.hits, store.routes, store.app_hits
            require(sum(sum(v.values()) for v in store.hits.values()) == n*48*8, "route count")
        store.profile = False
        stats.update(nll=nll, ppl=math.exp(nll), token_nll=losses, logits_sha256=digest)
        scores.setdefault(arm,{})[part] = stats
        progress(f"{arm}/{part} {n=} {nll=:.6f} {stats['seconds']:.2f}s")

    def bench(arm):
        prompt = rows["held_target"][0][:,:32]
        cache = new_cache(cfg)
        length = min(16, args.context - prompt.numel())
        require(length > 0, "no space for decode")
        def prefill():
            return model(prompt, cache=cache, use_cache=True, logits_to_keep=1).logits.argmax(-1)
        token, pre = phase(prefill, prompt.numel())
        require(store.visits == 48, "prefill loop count")
        def decode():
            current = token
            generated, copies = [], []
            for _ in range(length):
                before = store.h2d
                out = model(current, cache=cache, use_cache=True, logits_to_keep=1)
                current = out.logits.argmax(-1)
                generated.append(current)
                copies.append(store.h2d-before)
            return generated, copies
        (generated, copies), dec = phase(decode, length)
        require(store.visits == 48*length and cache.get_seq_length() == prompt.numel()+length,
                "cached decode length")
        dec["expert_h2d_bytes_by_token"] = copies
        timings[arm] = dict(prefill=pre, decode=dec, first_token=token.item(),
                            generated_ids=torch.cat(generated, dim=1)[0].tolist())
        progress(f"{arm} prefill {pre['tok_s']:.3f} decode {dec['tok_s']:.3f} tok/s")

    def a3_check():
        calls = Counter()
        def quant(mod, inputs):
            calls[type(mod).__name__] += 1
            return (a3(torch, inputs[0]), *inputs[1:])
        hooks = [m.register_forward_pre_hook(quant) for m in model.modules()
                 if type(m).__name__ in ("Inkling2LoopShortConvolution","Inkling2LoopDynamicShortConvolution")]
        require(len(hooks)==96, "sconv hook count")
        try:
            checks = []
            for part in held:
                t = rows[part][0][:,:32]
                cut = t.numel()//2
                alt = t.clone()
                alt[:,cut:] = (alt[:,cut:]+7919)%200058
                a = model(t, use_cache=False).logits
                b = model(alt, use_cache=False).logits
                delta = (a[:,:cut]-b[:,:cut]).abs()
                suffix = (a[:,cut:] != b[:,cut:]).sum().item()
                require(suffix>0, "ineffective suffix perturbation")
                checks.append(dict(part=part, prefix_tokens=cut, max_abs=delta.max().item(),
                                   changed_logits=delta.count_nonzero().item(), logits=delta.numel(),
                                   changed_suffix_logits=suffix))
            require(sum(calls.values())==4*48*4, "sconv call count")
            result["a3"] = dict(hooks=len(hooks), calls=dict(calls), probes=checks,
                                zero_leakage=all(c["changed_logits"]==0 for c in checks))
            for part in held:
                score("slice_a3",part)
        finally:
            for h in hooks:
                h.remove()

    try:
        k = args.hot_per_layer
        held = ("held_target", "held_reference")
        progress("trunk loaded, computing magnitude null")
        mag, norms = magnitude_mask(store,k)
        result.update(magnitude_squared_norms=norms, unpack_bitwise_checked_projections=48)
        rng = random.Random(353)
        rand = {lid:rng.sample(range(128),k) for lid in range(24)}
        progress("all magnitude norms ready")
        for part in ("profile_target","profile_reference"):
            score("calibration",part,True)
        target, ref = (traces[p][0] for p in ("profile_target","profile_reference"))
        hot = {i:sorted(range(128),key=lambda e:(-target[i][e],ref[i][e],e))[:k] for i in range(24)}
        masks = {"slice":hot, "random":rand, "magnitude":mag}
        result.update(masks=masks, random_seed=353, selection="native target hit count desc, prose hits asc, ID asc",
                      setup_bytes_per_mask=report["gpu_hot_packed_bytes"])
        for part in held:
            score("all_cold",part,True)
        result["routing"] = {part:profile_stats(trace,hot) for part,trace in traces.items()}
        store.replace_hot(hot)
        for part in held:
            score("hybrid",part)
        result["lossless_hybrid"] = all(scores["all_cold"][p]["logits_sha256"] ==
                                        scores["hybrid"][p]["logits_sha256"] for p in held)
        bench("hybrid")
        store.release_transfer_slot()
        os.close(store.fd)
        store.fd = None
        store.mode = "slice"
        torch.cuda.empty_cache()
        for part in held:
            score("slice",part)
        bench("slice")
        a3_check()
        for arm in ("random","magnitude"):
            store.fd = os.open(shard,os.O_RDONLY)
            store.pin = torch.empty(report["cpu_pinned_ring_bytes"],device="cpu",pin_memory=True,dtype=torch.uint8)
            store.pin_view = memoryview(store.pin.numpy())
            store.replace_hot(masks[arm])
            store.release_transfer_slot()
            os.close(store.fd)
            store.fd = None
            for part in held:
                score(arm,part)
            bench(arm)
        nll = scores["slice"]["held_target"]["nll"]
        result["gates"] = dict(beat_random=nll<scores["random"]["held_target"]["nll"],
                               beat_magnitude=nll<scores["magnitude"]["held_target"]["nll"],
                               decode_at_least_10=timings["slice"]["decode"]["tok_s"]>=10,
                               a3_zero_leakage=result["a3"]["zero_leakage"],
                               lossless_hybrid=result["lossless_hybrid"],
                               zero_slice_streaming=True)
    finally:
        if store.fd is not None:
            os.close(store.fd)


def live(args, report, shard, prefix, tensors):
    authorize()
    require(os.environ.get("PYTORCH_CUDA_ALLOC_CONF")=="expandable_segments:True", "allocator config")
    require(args.output and not args.output.exists(), "use a new --output JSON")
    before = Nvml(0)
    try:
        total, idle = before.memory()
        require("RTX 3080" in before.name and total >= 8*GIB and idle < 256*MIB,
                f"expected idle RTX 3080, got {before.name} {idle=}")
    finally:
        before.close()
    import torch
    import transformers
    import triton
    paths = [Path(__file__),Path(__file__).with_name("s01_unpack.py"), args.corpus,
             Path(__file__).with_name("verify_s01_functional_slice_q.py"),
             Path(__file__).with_name("verify_s01_functional_slice_q.out"),
             *(args.snapshot/k for k in ("config.json","tokenizer.json","model.safetensors.index.json")),
             Path(transformers.__file__).parent/"models/inkling2_loop/modeling_inkling2_loop.py"]
    hashes = {p.name:file_hash(p) for p in paths if p}
    hashes[shard.name] = file_hash(shard)
    require(hashes[shard.name] == "65e60f51aa1284d4fb022584908c315270334d991828bb774af60584523539d1", "checkpoint content hash mismatch")
    result = dict(plan=report, sha256=hashes, verdict="INCOMPLETE", torch=str(torch.__version__),
                  cuda=torch.version.cuda, transformers=transformers.__version__, triton=triton.__version__,
                  thermal_disclaimer="Laptop board power sampled via NVML. Fan curve, ambient, prior load, power limit and sensor lag affect short phases. Excludes host energy.",
                  fixture_only=args.corpus is None)
    nvml = Nvml(0)
    try:
        require(before.uuid == nvml.uuid, "NVML device changed")
        torch.cuda.set_device(0)
        torch.empty(1,device="cuda:0")
        torch.cuda.synchronize()
        props = torch.cuda.get_device_properties(0)
        require(torch.cuda.device_count()==1 and torch.cuda.is_bf16_supported(including_emulation=False)
                and str(props.uuid).lower().removeprefix("gpu-")==nvml.uuid.lower().removeprefix("gpu-"),
                "device identity or BF16 mismatch")
        torch.cuda.reset_peak_memory_stats(0)
        external = max(0,nvml.memory()[1]-torch.cuda.memory_reserved())
        torch.cuda.set_per_process_memory_fraction((SLICE_LIMIT-external-128*MIB)/props.total_memory,0)
        result.update(gpu=nvml.name, gpu_total_bytes=total, idle_nvml_device_bytes=idle, nvml_v2_system_reserved_bytes=before.system_reserved)
        with torch.inference_mode(), nvml.phase(SLICE_LIMIT) as meter:
            experiment(args, report, shard, prefix, tensors, result, nvml, torch)
            torch.cuda.synchronize()
            save(args.output,result)
        result["run"]=meter.metrics()
        result["gates"]["peak_at_most_7_2_gib"] = meter.peak<=7.2*GIB
        result["verdict"]=("SMOKE_ONLY" if args.corpus is None else
                           "PASS_PENDING_EXIT" if all(result["gates"].values()) else "KILL")
        save(args.output,result)
    finally:
        gc.collect()
        torch.cuda.synchronize()
        torch.cuda.empty_cache()
        result["exit_torch_allocated_bytes"]=torch.cuda.memory_allocated(0)
        nvml.close()
        save(args.output,result)
        print(result["verdict"],"exit_torch_allocated_bytes",result["exit_torch_allocated_bytes"],flush=True)
        require(result["exit_torch_allocated_bytes"]==0,"live CUDA tensors remain")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--dry-run", action="store_true", help="header/index audit only")
    mode.add_argument("--live", action="store_true", help="guarded local CUDA experiment")
    parser.add_argument("--snapshot", type=Path, default=CACHE/"snapshots"/REVISION)
    parser.add_argument("--context", type=int, default=512)
    parser.add_argument("--hot-per-layer", type=int, default=16)
    parser.add_argument("--check-meta", action="store_true", help="also check the installed HF schema on meta")
    parser.add_argument("--corpus", type=Path, help="four-part local JSON corpus; default is smoke only")
    parser.add_argument("--output", type=Path, help="new local live receipt JSON")
    args = parser.parse_args()
    os.environ.update(HF_HUB_OFFLINE="1", TRANSFORMERS_OFFLINE="1", HF_DATASETS_OFFLINE="1",
                      HF_HUB_DISABLE_TELEMETRY="1")
    if args.dry_run:
        os.environ["CUDA_VISIBLE_DEVICES"] = ""
        cap = 4*GIB-1
        soft, hard = resource.getrlimit(resource.RLIMIT_AS)
        candidates = [cap, *(x for x in (soft, hard) if x != resource.RLIM_INFINITY)]
        resource.setrlimit(resource.RLIMIT_AS, (min(candidates), hard))
    else:
        authorize()
    report, shard, prefix, tensors = audit(args)
    if args.dry_run:
        if args.check_meta:
            import torch
            model, _, _ = model_schema(args.snapshot, tensors, torch)
            report["position_check"] = position_checks(torch, model.config.text_config)
            del model
            gc.collect()
        print(json.dumps(report, indent=2, sort_keys=True))
    else:
        live(args, report, shard, prefix, tensors)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, RuntimeError) as exc:
        raise SystemExit(f"S-01: {exc}") from None
