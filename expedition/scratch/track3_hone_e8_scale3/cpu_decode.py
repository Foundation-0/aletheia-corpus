"""Run the pinned public Hone CPU forward on the original external checkpoint, in RAM."""
import argparse
import ctypes as ct
import hashlib
import json
import os
import resource
import runpy
import subprocess
import sys
import time
import types
from pathlib import Path

import numpy as np


HERE = Path(__file__).resolve().parent
HEAD = "831c08dee7f186323389fd70d6a515c87de7b116"
MANIFEST = "535b79eefa06efeecb02b513a5720d428ca2831e23727327b8ddd0e0f51797d7"
ORACLE = runpy.run_path(str(HERE/"oracle.py"))
check = ORACLE["check"]


def native():
    lib = ct.CDLL(str(HERE/"libe8.so"))
    lib.e8_init.argtypes, lib.e8_init.restype = [], None
    lib.e8_decode.argtypes, lib.e8_decode.restype = [ct.c_uint16, ct.c_void_p], None
    lib.e8_gemv.argtypes = [ct.c_void_p]*3 + [ct.c_float, ct.c_void_p, ct.c_size_t, ct.c_size_t]
    lib.e8_gemv.restype = ct.c_int
    lib.e8_init()
    return lib


def run(repo, stage):
    check(os.environ.get("CUDA_VISIBLE_DEVICES") == "", "CPU only")
    check(hashlib.sha256((stage/"manifest.json").read_bytes()).hexdigest() == MANIFEST,
          "wrong upstream manifest")
    def source(path):
        return subprocess.check_output(["git", "-C", repo, "show", f"{HEAD}:{path}"])
    rtmod = types.ModuleType("pinned_export")
    exec(compile(source("hone/export_sram.py"), "pinned_export", "exec"), rtmod.__dict__)
    # The upstream loader verifies the full SHA. Never materialize checkpoint files here.
    rtmod._read_c_source_bytes = lambda: source("hone/csrc/hone_sram_lut.c")
    rt = rtmod.HoneCpuSramRuntime(stage)
    lib = native()
    book = ORACLE["book"]()
    scratch = np.empty(8, np.int8)
    for word, expected in enumerate(book):
        lib.e8_decode(word, scratch.ctypes.data)
        check(np.array_equal(expected, scratch), "C vs independent wire book")
    # There are just 3^8 possible source blocks. Transcode by their exact nearest
    # finite E8 word at the inherited row scale (not pretend full-precision masters).
    powers = 3**np.arange(8, dtype=np.int32)
    trits = np.arange(6561)[:, None]//powers % 3 - 1
    q, err, trans = ORACLE["encode"](trits, 1)
    check(np.array_equal(book[trans], q), "transcode parity")
    unpack = (np.arange(256)[:, None]//(3**np.arange(5)) % 3).astype(np.int8)
    arrays, original_sse, original_energy = {}, 0., 0.
    for key, rec in rt.entries.items():
        if rec["kind"] != "ternary5_packed":
            continue
        name = key.removesuffix(".packed")
        m, k = rec["M"], rec["K"]
        scales = rt._views[name+".row_scale"]
        packed = rt._views[key]
        out = np.empty((m, k//8), np.uint16)
        for j in range(0, m, 64):
            z = unpack[packed[j:j+64]].reshape(-1, packed.shape[1]*5)[:, :k].reshape(-1, k//8, 8)
            ix = z @ powers
            out[j:j+64] = trans[ix]
            s2 = scales[j:j+len(z)].astype(np.float64)**2
            original_sse += float((err[ix].sum(1)/4) @ s2)
            original_energy += float(((z != 1).sum((1, 2))) @ s2)
        arrays[name] = (out, scales)
    # Replace every packed projection *and* the sparse value-table row gather.
    value_words, _ = arrays["core.memory.values"]
    def gather(words, scales, ids, k):
        check(words is value_words, "unexpected sparse table")
        return (book[words[ids]].reshape(-1, k) * (scales[ids, None]*np.float32(.5)))

    def linear(name, x):
        words, scales = arrays[name]
        sx = np.float32(np.max(np.abs(x))/127) or np.float32(1)
        a = np.rint(x/sx).clip(-127, 127).astype(np.int8)
        y = np.empty(len(words), np.float32)
        check(lib.e8_gemv(words.ctypes.data, a.ctypes.data, scales.ctypes.data, sx,
                          y.ctypes.data, len(y), a.size) == 1, "native GEMV")
        return y

    # Independent dequantized check through the actual trained matrix wrapper.
    words, scales = arrays["core.blocks.0.attn.wq"]
    x = (np.arange(words.shape[1]*8, dtype=np.int32) % 255 - 127).astype(np.float32)
    expected = (book[words[:24]].reshape(24, -1).astype(np.int32) @ x.astype(np.int32))
    check(np.allclose(linear("core.blocks.0.attn.wq", x)[:24], expected * (.5*scales[:24]),
                      rtol=1e-6, atol=1e-6), "trained GEMV reference")
    rt.c11_linear = linear
    rt._views["core.memory.values.packed"] = value_words
    rtmod._unpack_ternary5_rows = gather
    state, tok = rt.init_decode_state(max_len=20), 1
    logits, _ = rt.decode_token(tok, state, early_exit=False)
    tok = int(logits.argmax())
    rapl = Path("/sys/class/powercap/intel-rapl:0")
    def uj():
        try:
            return int((rapl/"energy_uj").read_text())
        except (OSError, ValueError):
            return None
    start_uj = uj()
    t0 = time.perf_counter()
    ids = []
    for _ in range(16):
        logits, _ = rt.decode_token(tok, state, early_exit=False)
        check(np.isfinite(logits).all(), "nonfinite output")
        tok = int(logits.argmax())
        ids.append(tok)
    elapsed = time.perf_counter()-t0
    end_uj = uj()
    joules = None
    if start_uj is not None and end_uj is not None:
        diff = end_uj-start_uj
        if diff < 0:
            diff += int((rapl/"max_energy_range_uj").read_text())
        joules = diff/1e6/len(ids)
    # Isolate packed GEMV bandwidth from full-token latency. Sweep all matrices,
    # including the value bank normally accessed sparsely. Bytes are logical, not PMU.
    args = [(w, s, np.ones(w.shape[1]*8, np.int8), np.empty(len(w), np.float32))
            for w, s in arrays.values()]
    times = []
    for _ in range(6):
        t0 = time.perf_counter()
        for w, s, a, y in args:
            check(lib.e8_gemv(w.ctypes.data, a.ctypes.data, s.ctypes.data, 1., y.ctypes.data,
                              len(y), a.size) == 1, "sweep")
        times.append(time.perf_counter()-t0)
    payload, side = (sum(v[i].nbytes for v in arrays.values()) for i in (0, 1))
    check(payload == 30539776 and side == 478976 and "torch" not in sys.modules, "accounting")
    return dict(source=HEAD, checkpoint_sha256=rt.manifest["binary_sha256"], projections=len(arrays),
                payload_bytes=payload, row_scale_bytes=side, serialized_core_bytes=payload+side,
                native_lut_bytes=65536*8, python_gather_lut_bytes=book.nbytes,
                emb_bytes=rt.manifest["accounting"]["total_emb_bytes"],
                aux_bytes=rt.manifest["accounting"]["total_aux_bytes"],
                transcode_relative_weight_sse=original_sse/original_energy,
                tokens=ids, seconds=elapsed, tok_s=16/elapsed, sweep_seconds=times,
                logical_GBs=(payload+side)/np.median(times[1:])/1e9,
                rapl="PACKAGE_PROVISIONAL" if joules is not None else "UNAVAILABLE_PACKAGE_ENERGY_UJ",
                joules_per_token=joules, maxrss_KiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("repo", type=Path)
    p.add_argument("checkpoint_dir", type=Path)
    a = p.parse_args()
    print(json.dumps(run(a.repo, a.checkpoint_dir), indent=2))
