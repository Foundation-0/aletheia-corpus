"""Measure packed E8P on the same trained SRAM runtime, without writing weights."""
import argparse
import ctypes as ct
import fcntl
import hashlib
import json
import os
import platform
import runpy
import struct
import subprocess
import time
import types
from pathlib import Path

import numpy as np


HERE = Path(__file__).resolve().parent
geom = runpy.run_path(str(HERE/"shaping.py"))
check = geom["check"]
old = runpy.run_path(str(geom["S1"]/"cpu_decode.py"))
REPO = Path(os.environ.get("HONE_REPO", Path.home()/"Projects/hone-engine"))
STAGE = Path(os.environ.get("HONE_STAGE_DIR", Path.home()/"hf-releases/hone-0-scale2-stage"))


def pack(words, bits):
    if bits == 16:
        return words.astype("<u2").view("u1")
    a, b = words[:, ::2], words[:, 1::2]
    return np.stack((a, (a >> 8) | (b << 4), b >> 4), -1).astype("u1").reshape(len(a), -1)


def unpack(data, bits):
    if bits == 16:
        return data.view("<u2")
    a, b, c = data.astype("u2").reshape(len(data), -1, 3).transpose(2, 0, 1)
    return np.stack((a | ((b & 15) << 8), (b >> 4) | (c << 4)), -1).reshape(len(data), -1)


def decode_rows(words, t):
    s = words & 127
    neg = (s[..., None] >> np.arange(7)) & 1
    flip = np.concatenate((neg, neg.sum(-1, keepdims=True) % 2), axis=-1).astype("i1")
    return 2*t[words >> 8]*(1-2*flip)+np.where(words & 128, -1, 1)[..., None].astype("i1")


def lib(sanitized):
    c = ct.CDLL(str(HERE/("libe8p_san.so" if sanitized else "libe8p.so")))
    c.e8p_decode.argtypes = [ct.c_uint, ct.c_void_p, ct.c_void_p]
    c.e8p_decode.restype = None
    c.e8p_gemv.argtypes = [ct.c_void_p]*4+[ct.c_float, ct.c_void_p, ct.c_size_t, ct.c_size_t, ct.c_uint]
    c.e8p_gemv.restype = ct.c_int
    return c


def perf(event):
    if platform.machine() != "x86_64":
        return None
    # perf_event_open: current thread, user-space LL/read/{access,miss}.
    # Request enabled and running time; never scale an event scheduled 0 ns.
    attr = bytearray(128)
    struct.pack_into("IIQ", attr, 0, 3, len(attr), 2 | (event << 16))
    struct.pack_into("QQ", attr, 32, 3, 1 | (1 << 5) | (1 << 6))
    fd = ct.CDLL(None).syscall(298, ct.byref((ct.c_char*len(attr)).from_buffer(attr)), 0, -1, -1, 8)
    return fd if fd >= 0 else None


def run(bits, sanitized):
    def source(path):
        return subprocess.check_output(["git", "-C", REPO, "show", old["HEAD"]+":"+path])
    mod = types.ModuleType("pinned_export")
    exec(compile(source("hone/export_sram.py"), "pinned_export", "exec"), mod.__dict__)
    mod._read_c_source_bytes = lambda: source("hone/csrc/hone_sram_lut.c")
    check(hashlib.sha256((STAGE/"manifest.json").read_bytes()).hexdigest() == old["MANIFEST"], "manifest")
    rt = mod.HoneCpuSramRuntime(STAGE)
    t = geom["table"](bits)
    book = geom["shifted_book"](t)
    c = lib(sanitized)
    tmp = np.empty(8, "i1")
    got = np.empty_like(book)
    for i in range(len(book)):
        c.e8p_decode(i, t.ctypes.data, tmp.ctypes.data)
        got[i] = tmp
    check(np.array_equal(got, book), "Python vs C codewords")
    words = np.arange(len(book), dtype=np.uint16)[None, :]
    check(np.array_equal(unpack(pack(words, bits), bits), words) and
          np.array_equal(decode_rows(words, t)[0], book), "packed/gather bijection")
    powers = 3**np.arange(8, dtype="i4")
    trits = np.arange(6561)[:, None]//powers % 3-1
    bt = book.T.astype("f4")
    norm = (bt**2).sum(0)
    trans = np.empty(len(trits), "u2")
    for lo in range(0, len(trits), 64):
        trans[lo:lo+64] = (8*trits[lo:lo+64].astype("f4") @ bt - norm).argmax(1)
    err = ((4*trits-book[trans])**2).sum(1)
    del bt, norm, book, words, got
    digits = (np.arange(256)[:, None]//(3**np.arange(5)) % 3).astype("i1")
    arrays = {}
    sse = energy = 0.
    for key, rec in rt.entries.items():
        if rec["kind"] != "ternary5_packed":
            continue
        name, m, k = key.removesuffix(".packed"), rec["M"], rec["K"]
        check(k % 16 == 0, "row padding required")
        sc = rt._views[name+".row_scale"]
        src = rt._views[key]
        out = np.empty((m, k*bits//64), "u1")
        for j in range(0, m, 64):
            a = digits[src[j:j+64]].reshape(-1, src.shape[1]*5)[:, :k].reshape(-1, k//8, 8)
            ix = a @ powers
            out[j:j+64] = pack(trans[ix], bits)
            s2 = sc[j:j+len(ix)].astype("f8")**2
            sse += float(err[ix].sum(1) @ s2)/16
            energy += float((a != 1).sum((1, 2)) @ s2)
        arrays[name] = (out, sc, k)
    packed_sha = hashlib.sha256()
    for name in sorted(arrays):
        packed_sha.update(arrays[name][0])
    def gemv(w, x, sc, sx, out, k):
        check(c.e8p_gemv(w.ctypes.data, t.ctypes.data, x.ctypes.data, sc.ctypes.data, sx,
                         out.ctypes.data, len(w), k, bits) == 1, "GEMV failed")
    def linear(name, x):
        w, sc, k = arrays[name]
        sx = np.float32(np.max(abs(x))/127) or np.float32(1)
        a = np.rint(x/sx).clip(-127, 127).astype("i1")
        y = np.empty(len(w), "f4")
        gemv(w, a, sc, sx, y, k)
        return y
    w, sc, k = arrays["core.blocks.0.attn.wq"]
    act = (np.arange(k) % 255-127).astype("f4")
    dot = decode_rows(unpack(w[:24], bits), t).reshape(24, -1).astype("i4") @ act.astype("i4")
    check(np.array_equal(linear("core.blocks.0.attn.wq", act)[:24], dot.astype("f4")*(sc[:24]*.25)),
          "trained GEMV mismatch")
    rt.c11_linear = linear
    rt._views["core.memory.values.packed"] = arrays["core.memory.values"][0]
    def gather(data, scale, ids, k):
        q = decode_rows(unpack(data[ids], bits), t).reshape(len(ids), k)
        return q*(scale[ids, None]*np.float32(.25))
    mod._unpack_ternary5_rows = gather
    state = rt.init_decode_state(max_len=20)
    tok = 1
    ids = []
    for j in range(17):
        if j == 1:
            start = time.perf_counter()
        logits, _ = rt.decode_token(tok, state, early_exit=False)
        check(np.isfinite(logits).all(), "logits")
        tok = int(logits.argmax())
        if j:
            ids.append(tok)
    tok_s = 16/(time.perf_counter()-start)
    args = [(w, np.ones(k, "i1"), sc, 1., np.empty(len(w), "f4"), k) for w, sc, k in arrays.values()]
    payload = sum(w.nbytes for w, _, _ in arrays.values())
    scales = sum(sc.nbytes for _, sc, _ in arrays.values())
    check(payload*64 == bits*122159104 and scales == 478976, "byte budget")
    fds = [None, None] if sanitized else [perf(0), perf(1)]
    def sweep():
        for fd in fds:
            if fd is not None:
                fcntl.ioctl(fd, 0x2403, 0)
                fcntl.ioctl(fd, 0x2400, 0)
        start = time.perf_counter()
        for v in args:
            gemv(*v)
        elapsed = time.perf_counter()-start
        counters = []
        for fd in fds:
            if fd is not None:
                fcntl.ioctl(fd, 0x2401, 0)
                value, enabled, running = struct.unpack("QQQ", os.read(fd, 24))
                # Since RESET does not reset scheduling times, report raw counters
                # only. A multiplexed session is not a cache-residency certificate.
                counters.append(dict(raw=value, cumulative_enabled_ns=enabled, cumulative_running_ns=running))
            else:
                counters.append(None)
        return dict(seconds=elapsed, LLC_load_access=counters[0], LLC_load_miss=counters[1])
    trash = np.ones(64*2**20, dtype="u1")
    trash[::64] += 1
    cold = sweep()
    warm = [sweep() for _ in range(7)]
    for fd in fds:
        if fd is not None:
            os.close(fd)
    elapsed = float(np.median([z["seconds"] for z in warm]))
    return dict(bits_per_8=bits, bits_per_weight=str(geom["F"](bits, 8)), projection_count=len(arrays),
                payload_bytes=payload, scales_bytes=scales, lut_bytes=t.nbytes,
                core_plus_lut_bytes=payload+scales+t.nbytes, weights_sha256=packed_sha.hexdigest(),
                transcode_relative_sse=sse/energy, codewords_verified=2**bits,
                tokens=ids, token_s=tok_s, cache_displaced_sweep=cold, warm_sweeps=warm,
                median_warm_s=elapsed, logical_GB_s=(payload+scales)/elapsed/1e9)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--sanitized", action="store_true")
    a = p.parse_args()
    if a.sanitized:
        # The host Python already loaded ASan. Do not inject it into git/gcc children.
        os.environ.pop("LD_PRELOAD", None)
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    print(json.dumps({str(bits): run(bits, a.sanitized) for bits in (12, 16)}, indent=2))
