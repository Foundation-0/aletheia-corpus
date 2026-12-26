#![REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3
"""Offline ML-3 audit and CPU harness. Run with -I -B [--verify-only].

The default run builds both kernels in a disposable directory here, runs the
deterministic suite in all three R4 modes, then writes results_ml3.json.
"""
from __future__ import annotations

import argparse
import ast
from collections import Counter
import ctypes as ct
from fractions import Fraction
import hashlib
import itertools
import json
import math
import os
from pathlib import Path
import resource
import statistics
import struct
import subprocess
import sys
import tempfile
import time
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
STAGE1 = HERE.parents[1] / "new_models_v7"
S01 = STAGE1 / "inkling2_s01"
BUILDER = S01 / "build_inkling2_s01_rtx3080.py"
RECEIPT = STAGE1 / "INKLING2_S01_LIVE_RECEIPT.md"
LIVE = S01 / "INKLING2_LIVE_VERDICT.json"
CACHE = Path.home() / ".cache/huggingface/hub"
INK_REV = "c9d028302cd0f035fdf8e7e91f089a4ce94d2195"
GIB = 1 << 30
PTR = ct.c_void_p
HIDDEN, INNER = 2304, 1152
SEED = 357362
MODELS = (
    "thinkingmachines/Inkling-2-Mini",
    "nvidia/NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16",
    "nvidia/NVIDIA-Nemotron-3.5-Decision-8B-BF16",
    "google/gemma-4-E4B-it",
    "google/gemma-4-E2B-it",
    "google/gemma-4-26B-A4B-it",
    "Qwen/Qwen4-35B-A3B",
    "meta-models/Muse-Glimmer-1.5-30B",
)
MODAL = "https://modal.com/pricing"
HF_JOBS = "https://huggingface.co/docs/hub/jobs-pricing"

os.environ["CUDA_VISIBLE_DEVICES"] = ""
os.environ["HF_HUB_OFFLINE"] = "1"
os.environ["TRANSFORMERS_OFFLINE"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"

import numpy as np
import torch

torch.set_num_threads(1)


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def read_json(path):
    return json.loads(path.read_text())


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def header(path):
    file_size = path.stat().st_size
    with path.open("rb") as stream:
        prefix = stream.read(8)
        require(len(prefix) == 8, f"missing safetensors prefix: {path}")
        size = struct.unpack("<Q", prefix)[0]
        require(0 < size <= min(8 << 20, file_size - 8), f"invalid header size: {path}")
        metadata = json.loads(stream.read(size))
    metadata.pop("__metadata__", None)
    offset = 0
    for start, end in sorted(item["data_offsets"] for item in metadata.values()):
        require(start == offset and end >= start, f"invalid tensor offsets: {path}")
        offset = end
    require(offset == file_size - 8 - size, f"invalid safetensors file size: {path}")
    return metadata


def model_root(repo):
    return CACHE / ("models--" + repo.replace("/", "--"))


def local_snapshot(repo):
    root = model_root(repo)
    main = (root / "refs/main").read_text().strip()
    revision = INK_REV if repo == MODELS[0] else main
    return root / "snapshots" / revision, main


def model_inventory(live):
    rows = {}
    prior = read_json(STAGE1 / "models_inventory.json")["models"]
    for repo in MODELS:
        snapshot, main = local_snapshot(repo)
        config_path = snapshot / "config.json"
        config = read_json(config_path) if config_path.is_file() else {}
        text = config.get("text_config", config)
        index_path = snapshot / "model.safetensors.index.json"
        index = read_json(index_path) if index_path.is_file() else {}
        weights = index.get("weight_map", {})
        files = sorted(p for p in snapshot.glob("*.safetensors") if p.is_file())
        tensors = {p.name: header(p) for p in files}
        for name, entries in tensors.items():
            if name in weights.values():
                require({k for k, v in weights.items() if v == name} == entries.keys(),
                        f"index/header mismatch in {repo}: {name}")
        expected_shards = sorted(set(weights.values()))
        cached_bytes = sum(p.stat().st_size for p in files)
        params_by_dtype = Counter()
        text_values = 0
        ple_values = ple_row_values = 0
        for name, entries in tensors.items():
            if name == "mtp.safetensors":
                continue
            for key, item in entries.items():
                count = math.prod(item["shape"])
                params_by_dtype[item["dtype"]] += count
                if key.startswith(("model.language_model.", "language_model.", "model.embed_tokens.")):
                    text_values += count
                if key == "model.language_model.embed_tokens_per_layer.weight":
                    ple_values = count
                    ple_row_values = item["shape"][1]

        widths = {key: val for key, val in text.items() if isinstance(val, int)
                  and not isinstance(val, bool) and val > 0 and
                  (key in ("hidden_size", "hidden_size_per_layer_input", "head_dim", "global_head_dim")
                   or "intermediate_size" in key)}
        semantics = {k: v for k, v in text.items() if k in (
            "model_type", "num_hidden_layers", "num_attention_heads", "num_key_value_heads",
            "loop_config", "n_recurrent_loops", "n_input_layers", "n_recurrent_layers",
            "n_output_layers", "num_local_experts", "max_position_embeddings", "tie_word_embeddings")}
        if isinstance(text.get("layer_types"), list):
            semantics["layer_type_counts"] = dict(Counter(text["layer_types"]))
        experts = text.get("n_routed_experts", text.get("num_experts"))
        top_k = text.get("num_experts_per_tok", text.get("top_k_experts"))
        payload = index.get("metadata", {}).get("total_size")
        if payload is not None:
            payload = int(payload)
        logical = index.get("metadata", {}).get("total_parameters")
        active = {}
        qualifiers = []
        if repo == MODELS[0]:
            plan = live["plan"]
            logical = plan["logical_text_parameters"]
            active = {"text_unique_top8": plan["active_unique_layer_slot_parameters"],
                      "text_weight_applications_top8": plan["active_application_weight_equivalents"]}
            qualifiers.append("Logical text counts unpack E2M1. MTP is included in local bytes.")
        elif repo == MODELS[1]:
            logical = params_by_dtype["BF16"] + params_by_dtype["F32"]
            active = {"resident_dense_parameters": logical}
        elif repo == MODELS[2]:
            active = {"nominal_dense_parameters": 8_000_000_000}
            qualifiers.append("Config only. Exact tensor count and shard size are unavailable.")
        elif repo in MODELS[3:5]:
            logical = params_by_dtype["BF16"] + params_by_dtype["F32"] + params_by_dtype["F16"]
            require(ple_values > 0 and text.get("tie_word_embeddings"), "unexpected Gemma PLE schema")
            active = {"dense_text_resident_parameters": text_values,
                      "dense_text_with_one_PLE_row": text_values - ple_values + ple_row_values}
            qualifiers.append("One-row PLE count includes the full tied logits matrix and one PLE row, "
                              "with no optional vision or audio tower.")
        elif repo == MODELS[5]:
            routed = 3 * widths["hidden_size"] * widths["moe_intermediate_size"] * top_k * text["num_hidden_layers"]
            require(sum(".experts." in key for key in weights) == 2 * text["num_hidden_layers"],
                    "unexpected Gemma routed expert index")
            active = {"routed_mlp_parameters_top8": routed, "nominal_active_parameters": 4_000_000_000,
                      "derived_all_nonrouted_plus_top8_parameters": logical - routed * (experts // top_k - 1)}
            qualifiers.append("The derived count uses indexed total minus inactive routed matrices. "
                              "It includes the full nonrouted multimodal model and embedding tables.")
        elif repo == MODELS[6]:
            fallback = next(entry for entry in prior.values() if entry["hf_repo_id"] == repo)
            active = {"prior_nominal_active_parameters": int(fallback["active_params_b"] * 1e9)}
            qualifiers.append("Exact base config absent. Architecture and 2048/512, 256/8, "
                              "40 layers are quoted from the earlier LPI-353 inventory.")
        else:
            active = {"prior_nominal_dense_parameters": 29_600_000_000}
            qualifiers.append("Dense multimodal. Exact tensor shapes are unavailable.")
        odd = {key: value for key, value in widths.items() if value & (value - 1)}
        rows[repo] = {
            "snapshot": snapshot.name, "main_ref": main, "config_present": bool(config),
            "source": str(snapshot), "architecture": config.get("architectures"),
            "text_config_subset": semantics, "widths": widths, "non_power_of_two_widths": odd,
            "width_factorization": {key: factorize(value) for key, value in odd.items()},
            "routed_experts": experts, "top_k": top_k, "shared_experts": text.get("n_shared_experts"),
            "index_tensor_names": len(weights), "index_payload_bytes": payload,
            "expected_shards": expected_shards, "missing_indexed_shards": sorted(set(expected_shards) - tensors.keys()),
            "cached_safetensors_file_bytes": {p.name: p.stat().st_size for p in files},
            "cached_safetensors_bytes": cached_bytes,
            "main_headers_storage_elements_by_dtype": dict(params_by_dtype),
            "logical_parameter_count": logical, "active_parameters": active, "notes": qualifiers,
        }
        if repo == MODELS[6]:
            rows[repo]["prior_lpi353_architecture_secondary"] = fallback["arch"]
            rows[repo]["index_contains_shared_expert"] = any(".mlp.shared_expert." in key for key in weights)
    return rows


def factorize(value):
    factors = {}
    divisor = 2
    while divisor * divisor <= value:
        while value % divisor == 0:
            factors[str(divisor)] = factors.get(str(divisor), 0) + 1
            value //= divisor
        divisor += 1
    if value > 1:
        factors[str(value)] = 1
    return factors


def source_metadata():
    live = read_json(LIVE)
    for name in (BUILDER.name, "s01_unpack.py"):
        require(sha(S01 / name) == live["sha256"][name], f"S-01 source checksum changed: {name}")
    snapshot, _ = local_snapshot(MODELS[0])
    require(snapshot.name == live["plan"]["snapshot"], "historical S-01 revision differs")
    config = read_json(snapshot / "config.json")["text_config"]
    index = read_json(snapshot / "model.safetensors.index.json")
    shard = next(iter(set(index["weight_map"].values())))
    entries = header(snapshot / shard)
    formats = {}
    layer_formats = {}
    for layer in range(config["num_hidden_layers"]):
        prefix = f"model.llm.layers.{layer}.mlp.experts."
        definition = {k.removeprefix(prefix): {"shape": v["shape"], "dtype": v["dtype"]}
                      for k, v in entries.items() if k.startswith(prefix)}
        bits = 4 if definition["w13_weight"]["dtype"] == "U8" else 8
        layer_formats[layer] = bits
        if bits in formats:
            require(definition == formats[bits]["header"], f"shape variation at layer {layer}")
        else:
            formats[bits] = {"header": definition, "first_layer": layer}
    spec = config["loop_config"]
    topology = (config["hidden_size"], config["intermediate_size"], config["n_routed_experts"],
                config["num_experts_per_tok"], spec["core_start"], spec["core_end"], spec["num_passes"])
    require(topology == (HIDDEN, INNER, 128, 8, 6, 18, 3), f"unsupported S-01 topology {topology}")
    for bits, description in formats.items():
        tensors = description["header"]
        for label, cols in (("w13", HIDDEN), ("w2", INNER)):
            require(tensors[f"{label}_weight"]["shape"] == [128, HIDDEN, cols * bits // 8]
                    and tensors[f"{label}_weight_scale"]["shape"] == [128, HIDDEN, cols // (16 if bits == 4 else 32)],
                    f"unexpected {bits}-bit {label} shape")
    apps = Counter()
    max_calls = Counter()
    for layer, bits in layer_formats.items():
        applications = spec["num_passes"] if spec["core_start"] <= layer < spec["core_end"] else 1
        apps[bits] += applications
        max_calls[bits] += applications * config["num_experts_per_tok"]
    metadata = {
        "builder": str(BUILDER), "builder_sha256": sha(BUILDER),
        "unpack": str(S01 / "s01_unpack.py"), "unpack_sha256": sha(S01 / "s01_unpack.py"),
        "receipt": str(RECEIPT), "live_verdict": str(LIVE), "verdict_sha256": sha(LIVE),
        "revision": snapshot.name, "quant_c3599e3_subject": "Package Dory 2.0 exact verification and state lowering",
        "historical_gpu_slice_decode": live["timings"]["slice"]["decode"],
        "historical_gpu_python_ppl": live["scores"]["slice"]["held_target"]["ppl"],
        "historical_gpu_prose_ppl": live["scores"]["slice"]["held_reference"]["ppl"],
        "historical_gpu_python_null_ppl": {arm: live["scores"][arm]["held_target"]["ppl"]
                                           for arm in ("random", "magnitude")},
        "gpu_op_profile_available": False,
        "physical_layers_by_bits": dict(Counter(layer_formats.values())),
        "applications_per_token_by_bits": dict(apps), "top8_max_expert_calls_by_bits": dict(max_calls),
        "caps": [config["mlp_gate_softcap"], config["mlp_up_softcap"]], "formats": formats,
    }
    return live, metadata


def ptr(array):
    return array.ctypes.data if array is not None else None


class Projection(ct.Structure):
    _fields_ = [("weight", PTR), ("scale", PTR), ("outer", ct.c_float)]


class Expert(ct.Structure):
    _fields_ = [("gate_up", Projection), ("down", Projection)]


def compile_kernels(directory):
    for file, target, flags in (
        ("inkling_w4_kernel.c", "ink", ["-fopenmp"]),
        ("inkling_w4_kernel.c", "ink_avx2", ["-fopenmp", "-mno-avx512f"]),
        ("o5_wy_kernel.c", "wy64", []),
        ("o5_wy_kernel.c", "wy32", ["-DO5_FP32"]),
    ):
        subprocess.run(["gcc", "-std=c11", "-O3", "-march=native", "-Wall", "-Wextra", "-Werror",
                        "-shared", "-fPIC", *flags, str(HERE / file), "-o",
                        str(directory / f"{target}.so"), "-lm"], check=True)


def load_ink(path):
    lib = ct.CDLL(str(path))
    lib.ink_bind_expert.argtypes = [ct.c_int, PTR, ct.c_size_t, ct.POINTER(Expert)]
    lib.ink_bind_expert.restype = ct.c_int
    lib.ink_slice.argtypes = [ct.POINTER(Expert), ct.c_int, PTR, PTR, ct.c_int, PTR, ct.c_int,
                             ct.c_int, ct.c_float, ct.c_float, ct.c_int, PTR]
    lib.ink_slice.restype = ct.c_int
    lib.ink_unpack_codes.argtypes = [ct.c_int, PTR, ct.c_size_t, PTR]
    lib.ink_unpack_codes.restype = None
    return lib


def decode_e4m3():
    codes = np.arange(256, dtype=np.int32)
    exp, man = (codes >> 3) & 15, codes & 7
    value = np.where(exp == 0, np.ldexp(man, -9), np.ldexp(8 + man, exp - 10))
    value[(exp == 15) & (man == 7)] = np.nan
    return torch.from_numpy(np.copysign(value, 128 - codes - 0.5).astype(np.float32))


FP4 = torch.tensor((0., .5, 1., 1.5, 2., 3., 4., 6., -0., -.5, -1., -1.5, -2., -3., -4., -6.))
FP8 = decode_e4m3()


class Fixture:
    def __init__(self, bits, mask, lib):
        self.bits = bits
        rng = np.random.default_rng(SEED + bits)
        self.packed = {}
        self.blobs = {}
        self.slots = (Expert * 128)()
        for eid in mask:
            pieces = []
            for cols in (HIDDEN, INNER):
                raw = rng.integers(0, 256, size=(HIDDEN, cols * bits // 8), dtype=np.uint8)
                if bits == 8:
                    raw[(raw & 127) == 127] -= 1
                    scale = rng.integers(111, 115, size=(HIDDEN, cols // 32), dtype=np.uint8)
                    scale[0, :3] = [0, 1, 9]
                    factor = None
                else:
                    scale = rng.integers(8, 28, size=(HIDDEN, cols // 16), dtype=np.uint8)
                    factor = np.array([rng.uniform(.75, 1.15) * 5, 5.], dtype="<f4")
                pieces.append((raw, scale, factor))
            blob = np.concatenate([item.view(np.uint8).reshape(-1) for projection in pieces
                                   for item in projection if item is not None])
            self.blobs[eid] = blob
            require(lib.ink_bind_expert(bits, ptr(blob), blob.nbytes, ct.byref(self.slots[eid])) == 0,
                    "C refused S-01 blob")
            parts = []
            offset = 0
            for raw, scale, factor in pieces:
                raw_end = offset + raw.nbytes
                scale_end = raw_end + scale.nbytes
                size = 0 if factor is None else factor.nbytes
                outer = 1. if factor is None else factor[0] / factor[1]
                parts.append((blob[offset:raw_end].reshape(raw.shape),
                              blob[raw_end:scale_end].reshape(scale.shape), np.float32(outer)))
                offset = scale_end + size
            self.packed[eid] = tuple(parts)
        self.expert_bytes = self.blobs[mask[0]].nbytes
        example = self.blobs[mask[0]]
        require(lib.ink_bind_expert(bits, ptr(example), example.nbytes - 1, ct.byref(Expert())) == -1,
                "C accepted truncated S-01 blob")
        self.x = rng.normal(0, .28, size=(1, HIDDEN)).astype(np.float32)
        self.x = torch.from_numpy(self.x).to(torch.bfloat16).float().numpy()
        gains = np.array([[.16, .12, .12, .15, .14, .11, .10, .10]], dtype=np.float32)
        self.gains = gains
        pruned = [i for i in range(128) if i not in mask]
        self.routes = {
            8: [np.array([mask[:8][::-1]], np.int32), np.array([mask[8:][::-1]], np.int32)],
            4: [np.array([list(itertools.chain.from_iterable(zip(group, pruned[:4], strict=True)))],
                         np.int32) for group in (mask[:4], mask[-4:])],
        }

    def kernel(self, lib, ids, bf16, caps, threads):
        out = np.empty_like(self.x)
        status = lib.ink_slice(self.slots, len(self.slots), ptr(ids), ptr(self.gains),
                               ids.size, ptr(self.x), self.bits, int(bf16), *caps, threads, ptr(out))
        require(status == 0, "ink_slice rejected fixture")
        return out


def unpack_torch(parts, bits, which, dtype):
    raw, scale, outer = parts[which]
    raw = torch.from_numpy(raw)
    scale = torch.from_numpy(scale).long()
    if bits == 4:
        codes = torch.stack((raw & 15, raw >> 4), dim=-1).flatten(-2)
        value = FP4[codes.long()].reshape(HIDDEN, -1, 16)
        value = (value * FP8[scale].unsqueeze(-1)) * float(outer)
    else:
        value = raw.view(torch.float8_e4m3fn).float().reshape(HIDDEN, -1, 32)
        value = value * torch.exp2(scale.float() - 127.).unsqueeze(-1)
    value = value.reshape(HIDDEN, -1).to(torch.bfloat16).to(dtype)
    return torch.cat((value[::2], value[1::2])) if which == 0 else value


def get_s01_dispatch():
    tree = ast.parse(BUILDER.read_text(), filename=str(BUILDER))
    src = next(node for node in tree.body if isinstance(node, ast.ClassDef) and node.name == "ExpertStore")
    method = next(node for node in src.body if isinstance(node, ast.FunctionDef) and node.name == "experts")
    globals_ = {"APPLICATIONS": (*range(18), *range(6, 18), *range(6, 18),
                                  *range(6, 18), *range(18, 24)), "require": require}
    exec(compile(ast.Module(body=[method], type_ignores=[]), str(BUILDER), "exec"), globals_)
    start = next(node.lineno for node in ast.walk(method) if isinstance(node, ast.For)
                 and isinstance(node.target, ast.Name) and node.target.id == "eid")
    return globals_["experts"], start


class CpuStore:
    def __init__(self, fixture, layer, caps, bf16, dispatch, profile=False, cache=False):
        self.fixture = fixture
        self.layer = layer
        self.caps = caps
        self.dtype = torch.bfloat16 if bf16 else torch.float32
        self.hot = {(layer, eid): parts for eid, parts in fixture.packed.items()}
        self.profile, self.mode, self.visits = False, "slice", layer
        self.dispatch = dispatch
        self.x = torch.from_numpy(fixture.x).to(self.dtype)
        self.gain = torch.from_numpy(fixture.gains)
        self.times = Counter()
        self.torch = torch
        self.cached = {} if cache else None
        if profile:
            self.torch = SimpleNamespace(zeros_like=torch.zeros_like, float32=torch.float32,
                                         nn=SimpleNamespace(functional=SimpleNamespace(linear=self.linear)))
            self.unpack = self.time_call("dequant_unpack_interleave", self.unpack)
            self.act = self.time_call("softcapped_swiglu", self.act)

    def time_call(self, key, function):
        def wrapped(*args):
            start = time.perf_counter_ns()
            result = function(*args)
            self.times[key] += time.perf_counter_ns() - start
            self.times[key + "_calls"] += 1
            return result
        return wrapped

    def linear(self, x, weight):
        return self.time_call("dense_gemv", torch.nn.functional.linear)(x, weight)

    def unpack(self, layer, parts, which):
        if self.cached is None:
            return unpack_torch(parts, self.fixture.bits, which, self.dtype)
        key = (id(parts), which)
        if key not in self.cached:
            self.cached[key] = unpack_torch(parts, self.fixture.bits, which, self.dtype)
        return self.cached[key]

    def act(self, gate, up):
        gate, up = gate.float(), up.float()
        g, u = self.caps
        return ((gate / g).tanh() * g * torch.sigmoid(gate) * ((up / u).tanh() * u)).to(self.dtype)

    def run(self, ids):
        self.visits = self.dispatch.__globals__["APPLICATIONS"].index(self.layer)
        return self.dispatch(self, self.layer, self.act, self.x, ids, self.gain)


def compare_unpacked(fixture, libs, mask):
    total = 0
    for raw, _, _ in fixture.packed[mask[0]]:
        flat = raw.reshape(-1)
        if fixture.bits == 4:
            expected = np.empty(flat.size * 2, dtype=np.uint8)
            expected[::2], expected[1::2] = flat & 15, flat >> 4
        else:
            expected = flat
        decoded = np.empty_like(expected)
        for lib in libs:
            lib.ink_unpack_codes(fixture.bits, ptr(flat), decoded.size, ptr(decoded))
            require(np.array_equal(expected, decoded), "integer code parity failed")
        total += decoded.size
    return total


def latency(function, samples=5, window_s=.025):
    start = time.perf_counter()
    function()
    one = time.perf_counter() - start
    repeats = max(1, min(4000, int(window_s / one)))
    rate = []
    for _ in range(samples):
        start = time.perf_counter()
        for _ in range(repeats):
            function()
        rate.append((time.perf_counter() - start) / repeats)
    return statistics.median(rate)


def ink_tests(directory, live, meta, benchmark):
    dispatch, loop_line = get_s01_dispatch()
    lib = load_ink(directory / "ink.so")
    avx2 = load_ink(directory / "ink_avx2.so")
    caps = meta["caps"]
    correctness = {}
    speed = {}
    for bits, description in meta["formats"].items():
        layer = description["first_layer"]
        mask = live["masks"]["slice"][str(layer)]
        f = Fixture(bits, mask, lib)
        require(f.expert_bytes == live["plan"]["expert_transfer_bytes_by_layer"][str(layer)],
                "fixture bytes disagree with S-01 packed experts")
        exact_codes = compare_unpacked(f, (lib, avx2), mask)
        record = {"exact_integer_codes_per_isa": exact_codes, "shape_layer": layer,
                  "packed_bytes_per_expert": f.expert_bytes}
        for bf16 in (False, True):
            ref = CpuStore(f, layer, caps, bf16, dispatch)
            errors = []
            for ids in [*f.routes[8], *f.routes[4], np.full((1, 8), -1, np.int32)]:
                expected = ref.run(torch.from_numpy(ids.astype(np.int64))).float().numpy()
                for compiled, threads in ((lib, 1), (avx2, 1), (lib, 8)):
                    actual = f.kernel(compiled, ids, bf16, caps, threads)
                    require(np.isfinite(actual).all(), "nonfinite Inkling output")
                    errors.append(float(np.max(np.abs(actual - expected))))
            record[("bf16" if bf16 else "fp32") + "_max_abs_error"] = max(errors)
        correctness[bits] = record
        if benchmark:
            profile = CpuStore(f, layer, caps, True, dispatch, profile=True)
            eager = CpuStore(f, layer, caps, True, dispatch)
            cached = CpuStore(f, layer, caps, True, dispatch, cache=True)
            timing_rows = {}
            for active, route_np in f.routes.items():
                route = [torch.from_numpy(ids.astype(np.int64)) for ids in route_np]

                def call_pair(store):
                    for ids in route:
                        store.run(ids)

                def compiled_pair(threads, compiled=lib):
                    for ids in route_np:
                        f.kernel(compiled, ids, True, caps, threads)

                call_pair(profile)
                profile.times.clear()
                elapsed = 0
                for _ in range(6):
                    start = time.perf_counter_ns()
                    call_pair(profile)
                    elapsed += time.perf_counter_ns() - start
                stage_ns = {key: profile.times[key] for key in (
                    "dequant_unpack_interleave", "dense_gemv", "softcapped_swiglu")}
                stage_ns["dispatch_output_and_other"] = elapsed - sum(stage_ns.values())
                times = {"torch_original_dispatch": latency(lambda: call_pair(eager)) / 2,
                         "torch_predecoded": latency(lambda: call_pair(cached)) / 2,
                         "c_native_1thread": latency(lambda: compiled_pair(1)) / 2,
                         "c_avx2_1thread": latency(lambda: compiled_pair(1, avx2)) / 2,
                         "c_native_8threads": latency(lambda: compiled_pair(8)) / 2}
                wire = active * f.expert_bytes
                timing_rows[active] = {
                    "ms_per_application": {key: sec * 1e3 for key, sec in times.items()},
                    "packed_GB_per_s": {key: wire / sec / 1e9 for key, sec in times.items()
                                        if key != "torch_predecoded"},
                    "speedup_over_original": {key: times["torch_original_dispatch"] / sec
                                               for key, sec in times.items() if key.startswith("c_")},
                    "speedup_over_predecoded": {key: times["torch_predecoded"] / sec
                                                 for key, sec in times.items() if key.startswith("c_")},
                    "profile": {"calls": 12, "elapsed_ms": elapsed / 1e6,
                                "percent": {key: value / elapsed * 100 for key, value in stage_ns.items()},
                                "unpack_calls": profile.times["dequant_unpack_interleave_calls"],
                                "gemv_calls": profile.times["dense_gemv_calls"]},
                }
            speed[bits] = timing_rows
            print(f"Inkling W{bits} timing done", file=sys.stderr, flush=True)
    return correctness, speed, loop_line


def load_wy(path):
    lib = ct.CDLL(str(path))
    lib.o5_prepare.argtypes = [ct.c_int, ct.c_size_t, PTR, PTR, PTR]
    lib.o5_prepare.restype = ct.c_int
    for name in ("o5_wy", "o5_sequential", "o5_dense", "o5_givens"):
        fn = getattr(lib, name)
        fn.argtypes = [ct.c_int, ct.c_size_t, PTR, PTR, PTR, PTR]
        fn.restype = None
    lib.o5_repeat.argtypes = [ct.c_int, ct.c_size_t, ct.c_int, ct.c_size_t, PTR, PTR, PTR, PTR]
    lib.o5_repeat.restype = None
    return lib


def prepare(lib, normals):
    k, _, n = normals.shape
    v = np.empty_like(normals)
    t = np.empty((k * (k + 1) // 2, n), dtype=normals.dtype)
    require(lib.o5_prepare(k, n, ptr(normals), ptr(v), ptr(t)) == 0, "WY prepare failed")
    return v, t


def sequential_reference(normals):
    n = normals.shape[-1]
    q = np.broadcast_to(np.eye(5), (n, 5, 5)).copy()
    for step in normals:
        unit = step.T.copy()
        unit /= np.max(np.abs(unit), axis=1, keepdims=True)
        unit /= np.linalg.norm(unit, axis=1, keepdims=True)
        q -= 2 * unit[:, :, None] * (unit[:, None, :] @ q)
    return q


def permutation_reflectors(permutation):
    basis = np.eye(5)
    current = list(range(5))
    reflectors = []
    for position, target in enumerate(permutation):
        index = current.index(target)
        if index != position:
            reflectors.append(basis[position] - basis[index])
            current[position], current[index] = current[index], current[position]
    return reflectors


def wy_cases():
    rng = np.random.default_rng(SEED)
    cases = []
    ones = np.ones(5)
    for permutation in itertools.permutations(range(5)):
        vectors = permutation_reflectors(permutation)
        parity = (-1) ** sum(a > b for i, a in enumerate(permutation) for b in permutation[i + 1:])
        require((-1) ** len(vectors) == parity, "S5 transposition construction")
        # Causal row swaps give P. Left multiplication by H_ones subtracts
        # 2/5 from every entry, exactly. Right multiplication does the same.
        p = np.eye(5)[list(permutation)]
        exact_lift = np.array([[float(Fraction(int(value)) - Fraction(2, 5))
                                for value in row] for row in p])
        cases.extend([(np.array(vectors).reshape(-1, 5), p), (np.array([*vectors, ones]), exact_lift)])
    for i in range(760):
        k = i % 18
        normals = rng.normal(size=(k, 5))
        if k:
            if i % 4 == 1:
                normals = np.broadcast_to(normals[0], (k, 5)).copy()
                normals += rng.normal(0, 1e-7, size=(k, 5))
            elif i % 4 == 2:
                normals *= (2. ** np.linspace(-75, 75, k))[:, None]
            elif i % 4 == 3:
                normals = np.resize(np.eye(5), (k, 5))
        cases.append((normals, None))
    require(len(cases) == 1000, "wrong WY case count")
    return cases


def wy_verify(lib, dtype, cases):
    lanes = 4 if dtype == np.float64 else 8
    groups = {}
    for normals, expected in cases:
        groups.setdefault(len(normals), []).append((normals, expected))

    max_orth, max_det, max_ref, max_s5, max_single_block = 0., 0., 0., 0., 0.
    wrong_sign = orth_failures = single_block_failures = 0
    tolerance = 1e-14 if dtype == np.float64 else 1e-6
    for k, group in groups.items():
        actual_heads = len(group)
        n = math.ceil(actual_heads / lanes) * lanes
        normals = np.ascontiguousarray(np.array([item[0] for item in group +
                                                [group[-1]] * (n - actual_heads)]).transpose(1, 2, 0),
                                       dtype=dtype)
        state = np.zeros((5, 5, n), dtype=dtype)
        for d in range(5):
            state[d, d, :] = 1
        work = np.empty_like(state)
        for start in range(0, k, 5):
            block = normals[start:start + 5]
            v, t = prepare(lib, block)
            for column in range(5):
                lib.o5_wy(len(block), n, ptr(v), ptr(t), ptr(state[column]), ptr(work[column]))
            state, work = work, state
        q = state.transpose(2, 1, 0)[:actual_heads].astype(np.float64)
        seq = sequential_reference(normals.astype(np.float64))[:actual_heads]
        orth = np.max(np.sum(np.abs(q.transpose(0, 2, 1) @ q - np.eye(5)), axis=2), axis=1)
        det = np.linalg.det(q)
        require(np.isfinite(q).all() and np.isfinite(det).all(), "nonfinite WY state")
        max_orth = max(max_orth, float(orth.max()))
        max_det = max(max_det, float(np.abs(det - (-1) ** k).max()))
        max_ref = max(max_ref, float(np.abs(q - seq).max()))
        for matrix, (_, exact) in zip(q, group, strict=True):
            if exact is not None:
                max_s5 = max(max_s5, float(np.abs(matrix - exact).max()))
        wrong_sign += int(np.count_nonzero(np.sign(det) != (-1) ** k))
        failures = int(np.count_nonzero(orth >= tolerance))
        orth_failures += failures
        if k <= 5:
            max_single_block = max(max_single_block, float(orth.max()))
            single_block_failures += failures
    # A real 5-cycle needs four transpositions. The SO(4) control fixes
    # the fifth coordinate and has determinant +1 for all angles.
    bad = np.zeros((1, 5, lanes), dtype=dtype)
    v, t = np.empty_like(bad), np.empty((1, lanes), dtype=dtype)
    require(lib.o5_prepare(1, lanes, ptr(bad), ptr(v), ptr(t)) == -2, "zero normal was accepted")
    return {"chains": len(cases), "S5_and_Hones_lift_cases": 240, "max_reflector_count": max(groups),
            "max_orthogonality_inf_norm": max_orth, "orthogonality_failures": orth_failures,
            "max_single_block_orthogonality_inf_norm": max_single_block,
            "single_block_orthogonality_failures": single_block_failures,
            "max_abs_det_minus_signed_one": max_det, "det_sign_failures": wrong_sign,
            "max_abs_vs_seq_reference": max_ref, "max_abs_vs_exact_S5_and_lift": max_s5}


def wy_speed(lib, dtype):
    rng = np.random.default_rng(SEED)
    output = {}
    for n in (64, 256, 1024):
        for k in (1, 3, 4, 5):
            normals = rng.normal(size=(k, 5, n)).astype(dtype)
            v, t = prepare(lib, normals)
            beta = np.ascontiguousarray(t[np.cumsum(np.arange(1, k + 1)) - 1])
            dense = np.ascontiguousarray(sequential_reference(normals).transpose(1, 2, 0), dtype=dtype)
            angles = rng.uniform(-np.pi, np.pi, size=(2, n))
            givens = np.stack((np.cos(angles[0]), np.sin(angles[0]),
                               np.cos(angles[1]), np.sin(angles[1]))).astype(dtype)
            state = rng.normal(size=(5, n)).astype(dtype)
            initial = state.copy()
            work = np.empty_like(state)
            control = initial.copy()
            control[:4:2] = givens[::2] * initial[:4:2] - givens[1::2] * initial[1:4:2]
            control[1:4:2] = givens[1::2] * initial[:4:2] + givens[::2] * initial[1:4:2]
            entries = (
                ("wy", v, t, 5 * k + k * (k + 1) // 2, 19 * k + k * k),
                ("sequential", v, beta, 6 * k, 20 * k),
                ("dense", dense, None, 25, 45),
                ("givens_so4", givens, None, 4, 12),
            )
            rates = {}
            for mode, (label, a, b, elements, flops) in enumerate(entries):
                fn = getattr(lib, ("o5_wy", "o5_sequential", "o5_dense", "o5_givens")[mode])
                fn(k, n, ptr(a), ptr(b), ptr(initial), ptr(work))
                ref = control if mode == 3 else (np.moveaxis(dense, 2, 0) @ initial.T[..., None])[:, :, 0].T
                require(np.allclose(work, ref, rtol=0, atol=2e-5 if dtype == np.float32 else 2e-14),
                        f"{label} benchmark reference mismatch")
                elapsed = []
                for _ in range(6):
                    state[:] = initial
                    start = time.perf_counter()
                    lib.o5_repeat(mode, 16000, k, n, ptr(a), ptr(b), ptr(state), ptr(work))
                    elapsed.append((time.perf_counter() - start) / 16000)
                seconds = statistics.median(elapsed[1:])
                rates[label] = {"ns_per_batch": seconds * 1e9, "Mhead_ops_per_s": n / seconds / 1e6,
                                "MFLOP_per_s": flops * n / seconds / 1e6,
                                "logical_GB_per_s": (elements + 10) * state.itemsize * n / seconds / 1e9}
            output[f"B{n}_k{k}"] = rates
    return output


def usage_estimates(ink_speed, meta, correctness):
    projections = {}
    for active in (4, 8):
        projections[active] = {}
        for mode in ("c_native_1thread", "c_avx2_1thread", "c_native_8threads"):
            total_bytes = sum(meta["applications_per_token_by_bits"][bits] *
                              correctness[bits]["packed_bytes_per_expert"] * active for bits in (4, 8))
            total_seconds = sum(meta["applications_per_token_by_bits"][bits] *
                                ink_speed[bits][active]["ms_per_application"][mode] / 1000 for bits in (4, 8))
            gbps = total_bytes / total_seconds / 1e9
            projections[active][mode] = {
                "weighted_expert_packed_GB_per_s": gbps,
                "footprint_equivalent_tok_per_s": gbps * 1e9 / (5.315 * GIB),
                "expert_only_tok_per_s": 1 / total_seconds,
            }
    return projections


def readiness_models(inventory):
    local = (
        "S-01 slice previously ran at 5.315 GiB. Full base exceeds 8 GiB.",
        "Weights occupy 7.667 GiB. Tight for 8 GiB runtime, Stage-1B W4 is a candidate.",
        "Nominal 8B BF16 is about 14.90 GiB. A 4-bit derivative is a candidate after validation.",
        "Base exceeds 8 GiB. Prior LPI-353 recorded a 5.724 GiB QAT Q4_0 derivative.",
        "Base exceeds 8 GiB. 4-bit is a capacity candidate.",
        "Base exceeds 8 GiB. Even a full ideal 4-bit copy is about 12.36 GiB.",
        "Base exceeds 8 GiB. Nominal ideal 4-bit full copy is about 16.3 GiB.",
        "Base exceeds 8 GiB. Nominal ideal 4-bit full copy is about 13.8 GiB.",
    )
    bulk = ("L4 packed S-01, H200 for expanded full base", "L4", "L4 nominal, after complete checkpoint",
            "L4", "L4", "H200 after complete checkpoint", "H200 after complete checkpoint",
            "H200 after complete checkpoint")
    for i, (repo, row) in enumerate(inventory.items()):
        row["rtx_3080_8gib_inference"] = local[i]
        row["modal_and_hf_jobs_capacity_candidate"] = bulk[i]
        row["capacity_basis"] = "Published GPU class, short-context inference, checkpoint-dependent memory."
    return {
        "Modal": {"balance_usd": 32.64, "prices_source": MODAL,
                  "L4_usd_per_h": .000206 * 3600, "H200_usd_per_h": .001386 * 3600,
                  "L4_gpu_only_hours": 32.64 / (.000206 * 3600),
                  "H200_gpu_only_hours": 32.64 / (.001386 * 3600)},
        "HF Jobs": {"balance_usd": 7.19, "prices_source": HF_JOBS,
                    "L4_usd_per_h": .80, "H200_usd_per_h": 5.,
                    "L4_hours": 7.19 / .80, "H200_hours": 7.19 / 5.},
        "capacity_notes": "L4 24 GB, H200 141 GB. Weights, runtime dtype, KV and workspace determine "
                          "actual admission. Modal CPU/RAM are extra. Balances are from the brief.",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify-only", action="store_true", help="emit the deterministic checks")
    parser.add_argument("--libs", type=Path, help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.libs:
        require(args.verify_only, "existing libs are for verification")
        verify(args.libs)
        return
    with tempfile.TemporaryDirectory(prefix=".ml3-", dir=HERE) as name:
        directory = Path(name)
        compile_kernels(directory)
        if args.verify_only:
            verify(directory)
            return
        run(directory)


def verify(directory):
    live, meta = source_metadata()
    ink, _, _ = ink_tests(directory, live, meta, benchmark=False)
    cases = wy_cases()
    wy = {width: wy_verify(load_wy(directory / f"wy{width}.so"), dtype, cases)
          for width, dtype in ((64, np.float64), (32, np.float32))}
    print(json.dumps({"inkling": ink, "wy": wy, "inventory": model_inventory(live)}, sort_keys=True))


def run(directory):
    live, meta = source_metadata()
    outputs = []
    for flags in (["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]):
        check = subprocess.run([sys.executable, *flags, str(Path(__file__).resolve()),
                                "--verify-only", "--libs", str(directory)],
                               capture_output=True, check=False)
        if check.returncode:
            raise RuntimeError(check.stderr.decode(errors="replace"))
        require(not check.stderr, f"unexpected stderr in {flags}: {check.stderr!r}")
        outputs.append(check.stdout)
    require(outputs[0] == outputs[1] == outputs[2], "deterministic R4 outputs diverged")
    print("Three R4 modes matched. Running CPU benchmarks.", file=sys.stderr, flush=True)
    verification = json.loads(outputs[0])
    ink, speed, loop_line = ink_tests(directory, live, meta, benchmark=True)
    require(json.loads(json.dumps(ink)) == verification["inkling"], "Inkling benchmark fixtures changed")
    cases = wy_cases()
    wy_bench = {}
    for width, dtype in ((64, np.float64), (32, np.float32)):
        lib = load_wy(directory / f"wy{width}.so")
        require(wy_verify(lib, dtype, cases) == verification["wy"][str(width)], "WY benchmark fixtures changed")
        wy_bench[width] = wy_speed(lib, dtype)
        print(f"FP{width} WY timing done", file=sys.stderr, flush=True)
    min_speedup = min(result["speedup_over_original"]["c_native_1thread"]
                      for rows in speed.values() for result in rows.values())
    max_ink_error = max(max(row["fp32_max_abs_error"], row["bf16_max_abs_error"])
                        for row in ink.values())
    wy_perf_violations = []
    for width, rows in wy_bench.items():
        for name, result in rows.items():
            slower = [baseline for baseline in ("dense", "sequential")
                      if result["wy"]["ns_per_batch"] > result[baseline]["ns_per_batch"]]
            if slower:
                wy_perf_violations.append({"precision": width, "case": name, "slower_than": slower})
    wy_numerics = all(not row["det_sign_failures"] and not row["orthogonality_failures"]
                      for row in verification["wy"].values())
    inventory = model_inventory(live)
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    child_rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    require(max(rss, child_rss) < 2 * 1024**2, f"peak RSS cap exceeded: {max(rss, child_rss)} KiB")
    result = {
        "environment": {"cpu": next(line.split(":", 1)[1].strip() for line in
                                    Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")),
                        "affinity": sorted(os.sched_getaffinity(0)), "cpu_only": True,
                        "cuda_visible_devices": os.environ["CUDA_VISIBLE_DEVICES"],
                        "hf_hub_offline": os.environ["HF_HUB_OFFLINE"],
                        "python": sys.version.split()[0], "python_executable": sys.executable,
                        "torch": str(torch.__version__), "numpy": np.__version__,
                        "gcc": subprocess.check_output(["gcc", "--version"], text=True).splitlines()[0],
                        "peak_main_rss_KiB": rss, "peak_max_child_rss_KiB": child_rss},
        "r4": {"byte_identical": True, "sha256": hashlib.sha256(outputs[0]).hexdigest(),
               "modes": ["-I -B", "-I -O -B", "-I -B -W error"], "timings_excluded": True},
        "inkling": {"stage1": meta, "correctness": ink, "performance": speed,
                    "projection_at_5_315_GiB": usage_estimates(speed, meta, ink),
                    "gate": "PASS" if min_speedup >= 2. and max_ink_error <= 1e-4 else "KILL",
                    "min_single_thread_speedup": min_speedup, "max_abs_error": max_ink_error,
                    "requested_accuracy_1e_minus_5_met": max_ink_error <= 1e-5,
                    "method": {"source_expert_loop_line": loop_line,
                               "weights": "Seeded synthetic native codes with exact checkpoint shapes. "
                                          "No safetensors payload bytes read.",
                               "routing": "Alternating disjoint resident IDs from the S-01 mask with 8 "
                                          "router choices and 4 or 8 retained experts. B=1.",
                               "reference": "Exact S-01 ExpertStore.experts source via AST, with CPU PyTorch "
                                            "dequantization, the same BF16 weight rounding, and CPU linear.",
                               "timing": "Median of five windows, two alternating selections per call. "
                                         "Torch one thread, C one and eight OpenMP threads.",
                               "projection": "44 NVFP4 + 4 MXFP8 applications weighted by measured "
                                             "seconds and packed bytes. 5.315 GiB is a footprint "
                                             "equivalent, with trunk, KV and full inference unmeasured.",
                               "gpu_profile": "Historical archive has end-to-end timings and routing "
                                              "counters. Exact historical GPU operator times are absent."}},
        "wy": {"correctness": verification["wy"], "performance": wy_bench,
               "gate": "PASS" if wy_numerics and not wy_perf_violations else "KILL",
               "orthogonality_and_det_sign_pass": wy_numerics, "performance_violations": wy_perf_violations,
               "method": "Median of five C-level AVX2 runs after one warmup, 16000 dependent applications "
                         "per run. All representations prepared before timing. Logical traffic includes "
                         "one state read and write plus coefficients and is not DRAM bandwidth. "
                         "Mhead_ops/s counts independent five-dimensional state transitions."},
        "inventory": inventory, "cloud": readiness_models(inventory),
        "pr_targets": {"inkling": "Moissanite-Labs/kernels: native Inkling expert kernel and parity harness. "
                                  "Moissanite-Labs/quant: S-01 integration after targeted GPU profile and replay.",
                       "wy": "Keep as a comparison artifact while the speed gate fails."},
    }
    path = HERE / "results_ml3.json"
    temporary = directory / path.name
    temporary.write_text(json.dumps(result, indent=2, allow_nan=False) + "\n")
    temporary.replace(path)
    print(f"Saved {path.name}. Peak RSS {max(rss, child_rss) / 1024:.1f} MiB.", file=sys.stderr)


if __name__ == "__main__":
    main()
