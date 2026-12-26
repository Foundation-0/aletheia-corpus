"""Run with CUDA_VISIBLE_DEVICES="" and python -I -B. No CUDA driver or module load."""
import ast
import importlib.metadata
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

if os.environ.get("CUDA_VISIBLE_DEVICES") != "":
    raise RuntimeError('CPU preflight requires CUDA_VISIBLE_DEVICES="" before Python starts')
ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
os.environ.setdefault("TORCHINDUCTOR_COMPILE_THREADS", "1")

import torch
import triton
from triton.backends.compiler import GPUTarget
from triton.compiler import ASTSource

import fused_householder_delta as hd
import hd_cpu_checks
import roofline
import sparse_cpu_checks


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def structure():
    require(triton.__version__ == importlib.metadata.version("triton"), "mixed Triton installation")
    prior = ROOT.parent / "stage2_fcnet_v2" / "stage2_gpu_results.json"
    arm = json.loads(prior.read_text(encoding="utf-8"))["seeds"]["370"]["arms"]["fc_static_deep"]
    n = arm["eq_time_examples_actual"]
    require(arm["algorithmic_flops_eq_time"] * 16 == n * roofline.ALG_FLOPS and
            arm["executed_flops_eq_time"] * 16 == n * roofline.OLD_LEDGER_FLOPS and
            arm["eq_time_train_s"] == float(roofline.OLD_US * n / 16_000_000),
            "Stage-2 model inputs changed")
    require(os.environ.get("FLA_TILELANG") == "0", "TileLang guard missing")
    hd.check_hopper_compatibility(86, "3.7.0")
    hd.check_hopper_compatibility(90, "3.7.1")
    hd.check_hopper_compatibility(100, triton.__version__)
    for sm, version, tilelang in ((90, "3.7.0", "0"), (100, "3.7.1rc1", "0"), (90, "3.9.0", "1")):
        try:
            os.environ["FLA_TILELANG"] = tilelang
            hd.check_hopper_compatibility(sm, version)
        except RuntimeError:
            pass
        else:
            raise RuntimeError("Hopper guard admitted unsafe configuration")
        finally:
            os.environ["FLA_TILELANG"] = "0"
    files = ("fused_householder_delta.py", "fused_sparse_gather_attn.py", "hd_cpu_checks.py",
             "sparse_cpu_checks.py", "roofline.py", Path(__file__).name)
    jits = []
    for name in files:
        tree = ast.parse((ROOT / name).read_text(encoding="utf-8"), filename=name)
        compile(tree, name, "exec")
        for node in ast.walk(tree):
            require(not isinstance(node, ast.Assert), f"bare assert in {name}")
            if isinstance(node, ast.Call):
                require(not ast.unparse(node.func).endswith("solve_triangular"), "host solve")
            if isinstance(node, ast.For):
                require(ast.unparse(node.iter) != "range(nc)", "host per-chunk loop")
            if isinstance(node, ast.FunctionDef) and "triton.jit" in map(ast.unparse, node.decorator_list):
                jits.append(node.name)
    require(set(jits) >= {"_hd_forward", "_hd_backward", "_select", "_gather", "_merge"},
            "missing JIT entry point")
    return {"torch": str(torch.__version__), "triton": triton.__version__, "files": len(files),
            "bare_asserts": 0, "hopper_negative_checks": 3, "jit_functions": jits}


def assemble_report(ptx):
    # The tool assembles a file for an explicit target. No device selection.
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "hd.ptx"
        path.write_text(ptx, encoding="utf-8")
        result = subprocess.run([triton.knobs.nvidia.ptxas.path, "-v", "-arch=sm_86",
                                 str(path), "-o", str(path.with_suffix(".cubin"))],
                                check=True, capture_output=True, text=True)
    stats = re.search(r"(\d+) bytes spill stores, (\d+) bytes spill loads", result.stderr)
    regs = re.search(r"Used (\d+) registers", result.stderr)
    require(stats and regs, "unrecognized ptxas resource report")
    return [int(regs[1]), int(stats[1]), int(stats[2])]


def compile_hd():
    report = {}
    for fn, signature, missing in (
        (hd._hd_forward, "bf16 bf16 bf16 fp32 fp32 fp32 bf16 fp32 fp32", ("S0", "SN")),
        (hd._hd_backward, "bf16 bf16 bf16 fp32 fp32 fp32 bf16 fp32 bf16 bf16 bf16 fp32 fp32 fp32",
         ("DSN", "DS0")),
    ):
        for full in (False, True):
            const = [4, 16, 16, 192, 192, 192]
            const.extend([full, True, full] if fn is hd._hd_forward else [True, full, full])
            types = ["*" + s for s in signature.split()] + ["i32"] + ["constexpr"] * len(const)
            sig = dict(zip(fn.arg_names, types, strict=True))
            values = dict(zip(fn.arg_names[-len(const):], const, strict=True))
            if not full:
                for name in missing:
                    sig[name] = "constexpr"
                    values[name] = None
            attrs = {(i,): [["tt.divisibility", 16]] for i, ty in enumerate(sig.values())
                     if ty.startswith("*")}
            src = ASTSource(fn, signature=sig, constexprs=values, attrs=attrs)
            obj = triton.compile(src, target=GPUTarget("cuda", 86, 32),
                                 options={"num_warps": 4 if fn is hd._hd_forward else 8,
                                          "num_stages": 1, "enable_fp_fusion": True})
            require(obj.asm["cubin"] and ".target sm_86" in obj.asm["ptx"], "sm86 emission failed")
            regs, stores, loads = assemble_report(obj.asm["ptx"])
            require(stores == loads == 0, f"{fn.__name__} register spill {stores}, {loads}")
            report[fn.__name__ + ("_state" if full else "_train")] = {
                "shared_bytes": obj.metadata.shared, "registers": regs, "spill_bytes": stores + loads}
    return report


def interpret_hd():
    """Actual JIT interpreter + torch.autograd.Function, with reduced-precision storage."""
    peaks = {"fp32": 0., "bf16": 0.}
    for i, (storage, mode) in enumerate(((torch.float32, "full"), (torch.bfloat16, "full"),
                                         (torch.bfloat16, "train"), (torch.float32, "state"))):
        b, n, h, d = 2, 35, 2, 16
        gen = torch.Generator(device="cpu").manual_seed(43 + i)
        q, k, v = torch.randn((b, n, 3, h, d), dtype=storage, generator=gen).unbind(2)
        g = -torch.rand(b, n, h, generator=gen) * 0.1
        rate = 2 * torch.rand(b, n, h, generator=gen)
        s = torch.randn(b, h, d, d, generator=gen)
        xs = [q, k, v, g, rate] + ([] if mode == "train" else [s])
        xs = [x.detach().requires_grad_() for x in xs]
        expected = hd.householder_delta_ref_fp64(*xs[:5], initial_state=s if mode != "train" else None,
                                                  output_final_state=True)
        y, sn = hd.fused_householder_delta(*xs[:5], initial_state=xs[-1] if mode != "train" else None,
                                           output_final_state=mode != "train")
        dy = torch.randn(y.shape, dtype=storage, generator=gen)
        ds = torch.randn(s.shape, generator=gen)
        if mode == "train":
            require(sn is None, "unexpected state")
            ds.zero_()
            grad = torch.autograd.grad(y, xs, dy)
        elif mode == "state":
            dy.zero_()
            grad = torch.autograd.grad(sn, xs, ds)
        else:
            grad = torch.autograd.grad((y, sn), xs, (dy, ds))
        want = hd.householder_delta_adjoint_fp64(*xs[:5], None if mode == "train" else s, dy, ds)
        for a, ref in zip((y, sn, *grad), (*expected, *want[:len(xs)]), strict=True):
            if a is None:
                continue
            err = (a.double() - ref).abs()
            bf = a.dtype == torch.bfloat16
            # Include one BF16 ulp for storage. Masking, normalization and
            # the state VJP are audited separately in FP64 at 1e-12.
            require((err <= (3e-5 + (0.008 if bf else 3e-5) * ref.abs())).all(),
                    f"HD interpreter {mode} {a.dtype} error {err.max().item()}")
            key = "bf16" if bf else "fp32"
            peaks[key] = max(peaks[key], err.max().item())
    # Perturb the suffix and check the VJP for a loss on the first 17 rows.
    leaves = xs[:5]
    cut = 17
    full, _ = hd.fused_householder_delta(*leaves)
    grads = torch.autograd.grad(full[:, :cut].square().sum(), leaves)
    require(all(not torch.count_nonzero(g[:, cut:]) for g in grads), "noncausal VJP")
    with torch.no_grad():
        changed = [x.clone() for x in leaves]
        for x in changed[:3]:
            x[:, cut:] *= -3
        alternate, _ = hd.fused_householder_delta(*changed)
        require(torch.equal(full[:, :cut], alternate[:, :cut]), "noncausal output")
    return peaks


def run_cpu_suite():
    require(not torch.cuda.is_initialized(), "unexpected CUDA context")
    torch.set_num_threads(1)
    if sys.argv[1:] == ["--interpret"]:
        require(os.environ.get("TRITON_INTERPRET") == "1", "interpreter disabled")
        result = {"hd_interpreter_max_abs": interpret_hd(),
                  "sparse_interpreter": sparse_cpu_checks.run_sparse_interpreter_checks()}
    else:
        require(os.environ.get("TRITON_INTERPRET", "0") == "0", "parent must use JIT for offline build")
        result = {"structure": structure(), "sm86": compile_hd(),
                  "sparse": sparse_cpu_checks.run_sparse_checks(), "hd": hd_cpu_checks.run_hd_checks(),
                  "roofline": roofline.run_roofline_checks()}
        flags = ["-I", "-B"] + ["-O"] * sys.flags.optimize
        for option in sys.warnoptions:
            flags += ["-W", option]
        proc = subprocess.run([sys.executable, *flags, str(Path(__file__).resolve()), "--interpret"],
                              env={**os.environ, "TRITON_INTERPRET": "1"},
                              check=True, stdout=subprocess.PIPE, text=True)
        result.update(json.loads(proc.stdout))
        sparse = result["sparse_interpreter"]
        require(sparse["seeds"] == 100 and sparse["violations"] == 0 and
                sparse["heads"] == sparse["fp64_matches"] == sparse["bf16_matches"],
                "sparse coverage or argmax failed")
    require(not torch.cuda.is_initialized(), "unexpected CUDA initialization")
    return result


if __name__ == "__main__":
    print(json.dumps(run_cpu_suite(), sort_keys=True, allow_nan=False, indent=2))
