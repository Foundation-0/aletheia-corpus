"""Interpret real Triton bodies on CPU and separately compile HD offline for sm_86."""
import hashlib
import os
import pathlib
import sys

import torch

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
if os.environ.get("CUDA_VISIBLE_DEVICES") != "":
    raise RuntimeError("CPU only")
if "--compile" not in sys.argv:
    os.environ["TRITON_INTERPRET"] = "1"

import fused_householder_delta as hd
import fused_bf16_alibi_decode as decode
import fused_sparse_gather_attn as sparse


def check(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def compile_hd():
    from triton.backends.compiler import GPUTarget
    from triton.compiler import ASTSource, compile as triton_compile
    for fn, warps, modes in (
        (hd._hd_forward, 8, {"HAS_INITIAL": False, "SAVE": True, "FINAL": False}),
        (hd._hd_backward, 8, {"HAS_DY": True, "HAS_DSN": False, "WRITE_DS0": False}),
    ):
        constants = dict(H=4, D=32, E=32, QS=384, KS=384, VS=384, **modes)
        sig = {arg: ("i32" if arg == "T" else "*fp32" if arg in ("G", "BETA", "DG", "DBETA", "TAPE", "S0", "SN", "DSN", "DS0") else "*bf16")
               for arg in fn.arg_names if arg not in constants}
        src = ASTSource(fn=fn, signature=sig, constexprs=constants)
        code = triton_compile(src, target=GPUTarget("cuda", 86, 32),
                              options={"num_warps": warps, "num_stages": 1, "enable_fp_fusion": True})
        ptx = code.asm["ptx"]
        check(code.asm["cubin"] and ".target sm_86" in ptx and ".tf32" not in ptx, "HD precision")
        print(fn.__name__, "sm_86 IEEE FP32, offline registers/spill stores/loads", decode._ptxas_sm86_stats(ptx))


def hd_probe():
    shape = (1, 39, 1, 32)
    args = [torch.randn(shape) for _ in range(3)] + [-torch.rand(shape[:3]), torch.rand(shape[:3])*2]
    args = [a.requires_grad_() for a in args]
    y, final = hd.fused_householder_delta(*args, output_final_state=True)
    check(hd.get_last_hd_backend() == "triton_interpret", "Fallback during HD check")
    ref, state = hd.householder_delta_ref_fp64(*args, output_final_state=True)
    dy, ds = torch.randn_like(y), torch.randn_like(final)
    grads = torch.autograd.grad((y, final), args, (dy, ds))
    gold = torch.autograd.grad((ref, state), args, (dy.double(), ds.double()))
    err = max((a.double()-b).abs().max().item() for a, b in zip((y, final, *grads), (ref, state, *gold)))
    check(err < 2e-5, f"HD VJP mismatch {err}")
    y2, final2 = hd.fused_householder_delta(*args, output_final_state=True)
    grads2 = torch.autograd.grad((y2, final2), args, (dy, ds))
    check(all(torch.equal(l, r) for l, r in zip((y, final, *grads), (y2, final2, *grads2))), "HD repeat")
    print(f"HD C=D=32 interpreter repeat exact, max FP64 reference forward/state/VJP error {err:.2e}")


def decode_probe():
    h, d, n, splits = 4, 32, 520, 16
    q = torch.randn(h, d).bfloat16()
    k, v = [torch.randn(h, n, d).bfloat16() for _ in range(2)]
    slopes = torch.tensor([.0625, .015625, 0., 0.])
    slot = torch.tensor([514])
    def step():
        m, l = torch.empty(h, splits), torch.empty(h, splits)
        acc, out = torch.empty(h, splits, d), torch.empty(h, d)
        decode._alibi_decode_split_kernel[(h, splits)](
            q, k, v, slopes, slot, m, l, acc, *q.stride(), *k.stride(), *v.stride(),
            *m.stride(), *acc.stride(), n, d, 32, splits, 64)
        decode._alibi_decode_reduce_kernel[(h,)](
            m, l, acc, out, *m.stride(), *acc.stride(), *out.stride(), d, splits)
        return out
    out = step()
    ref = decode.alibi_decode_ref(q.float(), k.float(), v.float(), slopes, slot)
    check(torch.equal(out, step()), "ALiBi repeat")
    err = (out-ref).abs().max().item()
    check(err < 1e-5 and torch.equal(out.bfloat16(), ref.bfloat16()), f"ALiBi difference {err}")
    print(f"ALiBi BF16 reads, FP32 error {err:.2e}, BF16 rounded bits match")


def sparse_probe():
    q = torch.randn(2, 32)
    k, v = [torch.randn(2, 4, 8, 32) for _ in range(2)]
    kb, vb = [torch.randn(2, 3, 32) for _ in range(2)]
    bias = torch.randn(2, 4, 8)
    bb = torch.randn(2, 3)
    keep = torch.tensor([[True, False, True, False], [True, True, False, False]])
    mask = torch.arange(8)[None, None, :] < torch.tensor([[7, 6, 2, 1], [5, 8, 6, 4]])[:, :, None]
    def run():
        return sparse.fused_sparse_gather_attn(
            q, splits=2, k_clus=k, v_clus=v, clus_mask=mask, kept_cluster_mask=keep,
            k_base=kb, v_base=vb, base_bias=bb, clus_bias=bias, logit_accum_dtype="float32")
    out = run()
    sel = keep.unsqueeze(-1) & mask
    sc = ((k*q[:, None, None, :]).sum(-1)+bias).masked_fill(~sel, -torch.inf)
    scores = torch.cat((sc.flatten(1), (kb*q[:, None]).sum(-1)+bb), 1)
    ref = (scores.softmax(-1)[:, :, None]*torch.cat((v.flatten(1, 2), vb), 1)).sum(1)
    check(torch.equal(out, run()) and (out-ref).abs().max().item() < 1e-5, "Sparse preselection")
    print("Sparse gather masked reference and exact repeat PASS")


if __name__ == "__main__":
    torch.set_num_threads(1)
    torch.manual_seed(370)
    for name, digest in (
        ("fused_bf16_alibi_decode.py", "2bc70bdd3369bb37f632ff44ef75438bbb46aa18cc0237172d85c39661c657c8"),
        ("fused_sparse_gather_attn.py", "b203b4483eb072499cfa50eff08ceb24ff02a67a56fe23f29cad471f4cb675d9"),
    ):
        check(hashlib.sha256((HERE/name).read_bytes()).hexdigest() == digest, "Changed decode kernel")
    if "--compile" in sys.argv:
        compile_hd()
    else:
        hd_probe()
        decode_probe()
        sparse_probe()
