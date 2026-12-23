"""LPI-301B deterministic verifier: exact synthetic algebraic identities + captured JSON & tamper checks.

Zero bare `assert` statements (all checks raise AssertionError explicitly).
Deterministic identical stdout across:
  - python3 -I -B verify_neon_deep_interp.py
  - python3 -I -O -B verify_neon_deep_interp.py
  - python3 -I -B -W error verify_neon_deep_interp.py
No model weights are loaded during verification.
"""
from __future__ import annotations

import ast
import base64
import copy
import hashlib
import json
import math
import sys
import warnings
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

import torch
import torch.nn.functional as F

with warnings.catch_warnings():
    # PyTorch lazily imports torch._decomp.decompositions_for_jvp on first JVP,
    # tripping PyTorch's own internal torch.jit.script FutureWarning under -W error.
    warnings.simplefilter("ignore", FutureWarning)
    import torch._decomp.decompositions_for_jvp  # noqa: F401

import deep_interp_instruments as D

torch.manual_seed(0)
torch.set_num_threads(1)
torch.set_grad_enabled(False)
torch.set_default_dtype(torch.float64)

N_PASS = 0


def check(name: str, cond: bool) -> None:
    global N_PASS
    if not bool(cond):
        raise AssertionError(f"FAILED: {name}")
    N_PASS += 1
    print("PASS", name)


class ToyDeepNet:
    """Synthetic pre-norm/post-norm RoPE transformer supporting exact Leibniz split & continuous pos JVP."""
    L, H, d, dh = 3, 4, 24, 6

    def __init__(self, causal: bool = True, Q: torch.Tensor | None = None,
                 mode: str = "nonlinear", postnorm: bool = False):
        g = torch.Generator().manual_seed(42)
        r = lambda *s: torch.randn(*s, generator=g, dtype=torch.float64) / math.sqrt(self.d)
        Q = torch.eye(self.d, dtype=torch.float64) if Q is None else Q
        self.Q = Q
        self.causal = causal
        self.mode = mode  # "nonlinear" | "linear" | "decoupled" | "planted_rank1"
        self.postnorm = postnorm
        self.inv_freq = 1.0 / (10000.0 ** (torch.arange(0, self.dh, 2, dtype=torch.float64) / self.dh))
        self.attn_scaling = 1.0
        self.mask: torch.Tensor | None = None
        self.pos_ids: torch.Tensor | None = None
        self.p = []
        for _ in range(self.L):
            self.p.append(dict(
                wq=r(self.H, self.dh, self.d) @ Q.T,
                wk=r(self.H, self.dh, self.d) @ Q.T,
                wv=r(self.H, self.dh, self.d) @ Q.T,
                wo=Q @ r(self.H, self.d, self.dh) * 2.5,
                w1=r(48, self.d) @ Q.T,
                w2=r(48, self.d) @ Q.T,
                w3=Q @ r(self.d, 48) * 2.5,
                ln1_g=torch.ones(self.d, dtype=torch.float64),
                ln2_g=torch.ones(self.d, dtype=torch.float64),
                u_plant=Q @ F.normalize(r(self.d), dim=0),
            ))

    def _norm(self, x: torch.Tensor) -> torch.Tensor:
        if self.postnorm:
            mu = x.mean(-1, keepdim=True)
            v = (x - mu).pow(2).mean(-1, keepdim=True)
            return (x - mu) * torch.rsqrt(v + 1e-6)
        return x * torch.rsqrt(x.pow(2).mean(-1, keepdim=True) + 1e-6)

    def rope_cos_sin(self, pos: torch.Tensor, dtype: torch.dtype) -> tuple[torch.Tensor, torch.Tensor]:
        inv = self.inv_freq.to(dtype=pos.dtype)
        freqs = torch.einsum("bt,k->btk", pos, inv)
        emb = torch.cat([freqs, freqs], dim=-1)
        return emb.cos().to(dtype), emb.sin().to(dtype)

    def _mask_for(self, T: int, dtype: torch.dtype) -> torch.Tensor:
        m = torch.zeros(1, 1, T, T, dtype=dtype)
        if self.causal:
            m = m.masked_fill(torch.triu(torch.ones(T, T, dtype=torch.bool), 1), -1e30)
        return m

    def attn_split_eval(self, i: int, h_res: torch.Tensor, h_v: torch.Tensor, h_qk: torch.Tensor,
                        pos: torch.Tensor | None = None, mask: torch.Tensor | None = None) -> torch.Tensor:
        p = self.p[i]
        B, T, _ = h_res.shape
        if self.mode == "decoupled":
            # Strictly token-local nonlinear map (zero cross-token interaction)
            return h_res + 0.1 * torch.tanh(h_v)
        if self.mode == "linear":
            # Fixed dense linear mixing across tokens (purely affine in h)
            W_mix = torch.tril(torch.ones(T, T, dtype=h_res.dtype)) if self.causal else torch.ones(T, T, dtype=h_res.dtype)
            W_mix = W_mix / W_mix.sum(-1, keepdim=True)
            v = torch.einsum("hkd,btd->bhtk", p["wv"], h_v)
            ctx = torch.einsum("ts,bhsk->bhtk", W_mix, v)
            out = torch.einsum("hdk,bhtk->btd", p["wo"], ctx)
            return h_res + out
        if self.mode == "planted_rank1":
            # Attention writes purely along u_plant
            u = p["u_plant"]
            coeff = (h_v @ u).unsqueeze(-1)
            return h_res + 0.5 * coeff * u

        x_qk = h_qk if self.postnorm else self._norm(h_qk)
        x_v = h_v if self.postnorm else self._norm(h_v)
        q = torch.einsum("hkd,btd->bhtk", p["wq"], x_qk)
        k = torch.einsum("hkd,btd->bhtk", p["wk"], x_qk)
        v = torch.einsum("hkd,btd->bhtk", p["wv"], x_v)
        p_use = torch.arange(T, dtype=h_res.dtype)[None].expand(B, -1) if pos is None else pos
        cos, sin = self.rope_cos_sin(p_use, h_res.dtype)
        cos_u, sin_u = cos.unsqueeze(1), sin.unsqueeze(1)
        q = q * cos_u + D._rotate_half(q) * sin_u
        k = k * cos_u + D._rotate_half(k) * sin_u
        scores = torch.matmul(q, k.transpose(-1, -2)) / math.sqrt(self.dh)
        m_use = self._mask_for(T, h_res.dtype) if mask is None else mask
        scores = scores + m_use
        probs = F.softmax(scores, dim=-1)
        ctx = torch.matmul(probs, v)
        out = torch.einsum("hdk,bhtk->btd", p["wo"], ctx)
        return self._norm(h_res + out) if self.postnorm else (h_res + out)

    def FA(self, i: int, h: torch.Tensor) -> torch.Tensor:
        return self.attn_split_eval(i, h, h, h)

    def FM(self, i: int, h: torch.Tensor) -> torch.Tensor:
        p = self.p[i]
        if self.mode == "linear":
            return h + h @ (p["w3"] @ p["w1"]).T
        if self.mode == "planted_rank1":
            # MLP strongly reacts specifically along u_plant (10x gain along u_plant)
            u = p["u_plant"]
            return h + 10.0 * torch.tanh((h @ u).unsqueeze(-1)) * u + 0.2 * torch.tanh(h)
        x = h if self.postnorm else self._norm(h)
        out = (F.silu(x @ p["w1"].T) * (x @ p["w2"].T)) @ p["w3"].T
        return self._norm(h + out) if self.postnorm else (h + out)


# ======================================================================================
# 0. Zero bare `assert` AST gate
# ======================================================================================
for fname in ("deep_interp_instruments.py", "verify_neon_deep_interp.py"):
    tree = ast.parse((ROOT / fname).read_text())
    n_assert = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
    check(f"AST zero bare assert in {fname}", n_assert == 0)

# ======================================================================================
# 1. Strike 1 synthetic identities (Haar O(d) static alignment, Grassmann, Unemb, Post-norm)
# ======================================================================================
g = torch.Generator().manual_seed(101)
d_syn = 32
A_syn = torch.randn(64, d_syn, generator=g)
B_syn = torch.randn(d_syn, 40, generator=g)
Q_rot = D.haar_orthogonal(d_syn, g, dtype=torch.float64)
Qs_null = [D.haar_orthogonal(d_syn, g, dtype=torch.float64) for _ in range(32)]

# Exact isotropic identity: A = I_d => rho_frob == 1.0 identically!
id_res = D.frobenius_static_alignment(torch.eye(d_syn), B_syn, Qs=Qs_null)
check("S1 exact Haar identity rho_frob(I_d, B) == 1.0", abs(id_res["rho_frob"] - 1.0) < 1e-12)

# Exact rank-1 planted alignment: A = u v^T, B = v w^T => rho_frob == sqrt(d) identically!
u_r1 = F.normalize(torch.randn(48, 1, generator=g), dim=0)
v_r1 = F.normalize(torch.randn(d_syn, 1, generator=g), dim=0)
w_r1 = F.normalize(torch.randn(24, 1, generator=g), dim=0)
r1_res = D.frobenius_static_alignment(u_r1 @ v_r1.T, v_r1 @ w_r1.T, Qs=Qs_null)
check("S1 exact rank-1 alignment rho_frob == sqrt(d)", abs(r1_res["rho_frob"] - math.sqrt(d_syn)) < 1e-12)

# Rotation invariance of static Frobenius alignment
f1 = D.frobenius_static_alignment(A_syn, B_syn, Qs=Qs_null)
f2 = D.frobenius_static_alignment(A_syn @ Q_rot.T, Q_rot @ B_syn, Qs=Qs_null)
check("S1 frobenius alignment is O(d) rotation invariant", abs(f1["rho_frob"] - f2["rho_frob"]) < 1e-12)
check("S1 empirical Haar null mean matches analytical 1.0", abs(f1["null_mean"] - 1.0) < 0.05)

# Grassmannian exact identities (identical => d/k, orthogonal => 0.0)
U_g = D.haar_orthogonal(d_syn, g, dtype=torch.float64)
gr_same = D.grassmann_subspace_overlap(U_g[:, :8], U_g[:, :8], ks=(8,))
gr_orth = D.grassmann_subspace_overlap(U_g[:, :8], U_g[:, 8:16], ks=(8,))
check("S1 Grassmann identical subspaces give enrichment d/k", abs(gr_same["k8"]["enrichment"] - d_syn / 8.0) < 1e-12)
check("S1 Grassmann orthogonal subspaces give enrichment 0", abs(gr_orth["k8"]["enrichment"]) < 1e-12)

# Unembedding singular basis exact Gram reconstruction
Wu_syn = torch.randn(120, d_syn, generator=g)
gf_syn = torch.rand(d_syn, generator=g) + 0.5
ub = D.unembedding_singular_basis(Wu_syn, gf_syn)
G_rec = ub["V_eff"] @ torch.diag(ub["sigma_eff"].pow(2)) @ ub["V_eff"].T
G_true = (Wu_syn * gf_syn[None, :]).T @ (Wu_syn * gf_syn[None, :])
check("S1 unembedding effective Gram reconstruction exact", float((G_rec - G_true).abs().max()) < 1e-10)

# Post-norm 4-way telescoping identity
pn = ToyDeepNet(causal=False, postnorm=True)
h_pn = torch.randn(1, 6, ToyDeepNet.d, generator=g)
W4 = [h_pn[0]]
x_pn = h_pn
for l in range(pn.L):
    x_ln1 = pn._norm(x_pn)
    fa = pn.FA(l, x_pn)
    x_ln2 = pn._norm(fa)
    fm = pn.FM(l, fa)
    W4.extend([(x_ln1 - x_pn)[0], (fa - x_ln1)[0], (x_ln2 - fa)[0], (fm - x_ln2)[0]])
    x_pn = fm
W4_t = torch.stack(W4)
check("S1 post-norm 4-way split telescopes exactly to h_L", float((W4_t.sum(0) - x_pn[0]).abs().max()) < 1e-12)

# ======================================================================================
# 2. Strike 2 synthetic identities (radial-matched null + surgical necessity & sufficiency)
# ======================================================================================
h_syn = torch.randn(1, 7, ToyDeepNet.d, generator=g)
da_syn = torch.randn(1, 7, ToyDeepNet.d, generator=g)
rm_draw = D.radial_matched_random(da_syn, h_syn, g)
check("S2 radial-matched random matches norm exactly", float((D.rms(rm_draw) - D.rms(da_syn)).abs().max()) < 1e-12)
check("S2 radial-matched random matches radial dot <d,h> exactly",
      float(((rm_draw * h_syn).sum(-1) - (da_syn * h_syn).sum(-1)).abs().max()) < 1e-12)

planted = ToyDeepNet(causal=True, mode="planted_rank1")
u_basis = planted.p[0]["u_plant"].unsqueeze(1)  # [d, 1]
sp_res = D.surgical_subspace_patch_layer(planted, 0, h_syn, u_basis, ks=(1,), gen=g)
check("S2 planted rank-1 excess > 2.0 before patching", sp_res["k0_mlp_vs_random"] > 2.0)
check("S2 planted rank-1 sufficiency reproduces excess > 2.0", sp_res["by_k"]["k1"]["sufficiency_rand_in_Uk"] > 2.0)
check("S2 planted rank-1 random-subspace null stays > 2.0", sp_res["by_k"]["k1"]["null_rand_subspace_removed"] > 2.0)

# ======================================================================================
# 3. Strike 3 synthetic identities (exact 3-way Leibniz JVP + continuous pos JVP)
# ======================================================================================
Q_toy = D.haar_orthogonal(ToyDeepNet.d, g, dtype=torch.float64)
net_c = ToyDeepNet(causal=True)
net_b = ToyDeepNet(causal=False)
net_r = ToyDeepNet(causal=True, Q=Q_toy)
v_syn = D.content_tangent(h_syn)
pos_syn = torch.arange(h_syn.shape[1], dtype=torch.float64)[None]

lc_c = D.leibniz_light_cone(net_c, 0, h_syn, v_syn, pos=pos_syn)
lc_r = D.leibniz_light_cone(net_r, 0, h_syn @ Q_toy.T, v_syn @ Q_toy.T, pos=pos_syn)
check("S3 exact 3-way Leibniz identity J_tot = J_res + J_V + J_QK", lc_c["leibniz_identity_err"] < 1e-12)
check("S3 exact off-diagonal energy closure off_tot = V + QK + cross", lc_c["offdiag_closure_err"] < 1e-12)
eye_t = torch.eye(h_syn.shape[1], dtype=torch.bool)
check("S3 J_res has identically zero off-diagonal transport", float(lc_c["F_res"][~eye_t].abs().max()) == 0.0)
check("S3 causal Leibniz cone has identically zero backward flux", float(torch.triu(lc_c["F_total"], 1).abs().max()) == 0.0)
check("S3 Leibniz cone is O(d) rotation invariant",
      float((lc_c["F_total"] - lc_r["F_total"]).abs().max()) < 1e-10 and
      float((lc_c["F_v"] - lc_r["F_v"]).abs().max()) < 1e-10 and
      float((lc_c["F_qk"] - lc_r["F_qk"]).abs().max()) < 1e-10)

# Continuous positional-phase JVP matches central finite differences in float64
pj_c = D.positional_phase_jvp_cone(net_c, 0, h_syn, pos=pos_syn)
pj_b = D.positional_phase_jvp_cone(net_b, 0, h_syn, pos=pos_syn)
eps_fd = 1e-5
mean_e_syn = float(h_syn[0, 1:].pow(2).sum(-1).mean())
fd_cols = []
for s_pos in range(h_syn.shape[1]):
    dp = torch.zeros_like(pos_syn)
    dp[0, s_pos] = eps_fd
    yp = net_b.FM(0, net_b.attn_split_eval(0, h_syn, h_syn, h_syn, pos=pos_syn + dp))
    ym = net_b.FM(0, net_b.attn_split_eval(0, h_syn, h_syn, h_syn, pos=pos_syn - dp))
    dy = (yp - ym)[0] / (2.0 * eps_fd)
    fd_cols.append(dy.pow(2).sum(-1) / mean_e_syn)
F_pos_fd = torch.stack(fd_cols, dim=1)
check("S3 continuous positional-phase JVP agrees with central differences",
      float((pj_b["F_pos"] - F_pos_fd).abs().max()) < 1e-7)
check("S3 causal positional-phase JVP has zero backward flux",
      float(torch.triu(pj_c["F_pos"], 1).abs().max()) == 0.0)

# ======================================================================================
# 4. Strike 4 synthetic identities (Concept 5 LIVE — Interaction Plaquettes)
# ======================================================================================
net_lin = ToyDeepNet(causal=False, mode="linear")
net_dec = ToyDeepNet(causal=False, mode="decoupled")
pl_lin = D.interaction_plaquettes(net_lin, 0, h_syn, v_syn, eps_rel=0.2, two_layer=True)
pl_dec = D.interaction_plaquettes(net_dec, 0, h_syn, v_syn, eps_rel=0.2, two_layer=True)
pl_cau = D.interaction_plaquettes(net_c, 0, h_syn, v_syn, eps_rel=0.2, two_layer=True)
pl_rot = D.interaction_plaquettes(net_r, 0, h_syn @ Q_toy.T, v_syn @ Q_toy.T, eps_rel=0.2, two_layer=True)
pl_bid = D.interaction_plaquettes(net_b, 0, h_syn, v_syn, eps_rel=0.2, two_layer=True)
pl_half = D.interaction_plaquettes(net_c, 0, h_syn, v_syn, eps_rel=0.1, two_layer=True)

check("S4 plaquette vanishes identically on linear dense-mixing model", float(pl_lin["C_tot"].abs().max()) < 1e-12)
check("S4 plaquette vanishes identically on nonlinear token-decoupled model", float(pl_dec["C_tot"].abs().max()) < 1e-12)
check("S4 causal plaquette has exact zero acausal leak (r < t)", pl_cau["causal_leak_max"] == 0.0)
check("S4 causal plaquette has exact zero backward readout", pl_cau["interior_bwd_mean"] == 0.0)
check("S4 nonlinear causal plaquette has genuine forward curvature", pl_cau["interior_fwd_mean"] > 1e-4)
check("S4 bidirectional plaquette has genuine backward curvature", pl_bid["interior_bwd_mean"] > 1e-4)
check("S4 plaquette curvature is O(d) rotation invariant",
      float((pl_cau["C_dir"] - pl_rot["C_dir"]).abs().max()) < 1e-10 and
      float((pl_cau["C_tot"] - pl_rot["C_tot"]).abs().max()) < 1e-10)
# Normalized curvature C = ||Pi|| / sqrt(||dY_s|| ||dY_t||) ~ O(eps_rel) => halving eps_rel halves C!
scale_ratio = pl_cau["interior_tot_mean"] / max(pl_half["interior_tot_mean"], D.EPS)
check("S4 plaquette bilinear scaling (halving eps_rel halves normalized C)", abs(scale_ratio - 2.0) < 0.15)

# ======================================================================================
# 5. Strike 6 synthetic identities (Weight-Delta Spectral Tomography)
# ======================================================================================
W0 = torch.randn(40, 24, generator=g)
sd_zero = D.matrix_delta_spectrum(W0, W0, k_sub=8)
check("S6 zero weight delta gives rel_frob == 0", sd_zero["rel_frob"] == 0.0 and sd_zero["rel_spec"] == 0.0)
_, _, Vh0 = torch.linalg.svd(W0, full_matrices=False)
u_d = F.normalize(torch.randn(40, 1, generator=g), dim=0)
v_d = Vh0[0:1, :].T  # aligned with top right singular vector of W0
sd_r1 = D.matrix_delta_spectrum(W0, W0 + 3.0 * (u_d @ v_d.T), k_sub=8)
check("S6 rank-1 planted delta gives exact erank=1 & spec=3",
      abs(sd_r1["delta_erank_entropy"] - 1.0) < 1e-10 and abs(sd_r1["spec_delta"] - 3.0) < 1e-10)
check("S6 aligned rank-1 delta puts 100% energy in base top-k", abs(sd_r1["delta_energy_in_base_topk"] - 1.0) < 1e-10)

# ======================================================================================
# 6. Captured JSON verification + >= 8 explicit tamper rejections
# ======================================================================================
findings_path = ROOT / "deep_gap_findings.json"
gui_path = ROOT / "neon_deep_gui_stream.json"
check("captured deep_gap_findings.json exists", findings_path.exists())
check("captured neon_deep_gui_stream.json exists", gui_path.exists())

F_JSON = json.loads(findings_path.read_text())
G_JSON = json.loads(gui_path.read_text())


def seal_ok(d: dict) -> bool:
    return D.seal_payload(d) == d.get("sha256_body")


check("findings sha256_body seal valid", seal_ok(F_JSON))
check("gui stream sha256_body seal valid", seal_ok(G_JSON))

# Tamper #1: findings scalar perturbation
t1 = copy.deepcopy(F_JSON)
t1["strike1_3_4_core_models"]["smollm2-360m"]["strike1_summary"]["median_rho_frob_with_ln"] += 1e-6
check("tamper #1 findings scalar rejected by digest", not seal_ok(t1))

# Tamper #2: gui plaquette base64 bit flip
t2 = copy.deepcopy(G_JSON)
z = t2["frames"][0]["plaquette_curvature"]["b64"]
t2["frames"][0]["plaquette_curvature"]["b64"] = ("A" if z[0] != "A" else "B") + z[1:]
check("tamper #2 gui plaquette b64 flip rejected by digest", not seal_ok(t2))

# Tamper #3: gui static weight cloud scalar flip
t3 = copy.deepcopy(G_JSON)
t3["static_weight_cloud"][0]["rho_frob_with_ln"] += 1e-5
check("tamper #3 gui static cloud flip rejected by digest", not seal_ok(t3))

# Check all 6 models present & untouched
expected_core = ("smollm2-360m", "qwen2.5-0.5b", "qwen3-0.6b-bd3lm", "me5-small")
core = F_JSON["strike1_3_4_core_models"]
check("all 4 core models present in strike1_3_4", all(k in core for k in expected_core))
check("both 1.5B Base and Instruct present",
      F_JSON["strike6_live_15b_base"]["model"] == "qwen2.5-1.5b" and
      F_JSON["strike6_live_15b_inst"]["model"] == "qwen2.5-1.5b-instruct")


def all_weights_unchanged(data: dict) -> bool:
    flags = [m["weights_unchanged"] for m in data["strike1_3_4_core_models"].values()]
    flags += [m["weights_unchanged"] for m in data["strike2_b1_parallel_ablation"].values()]
    flags.append(data["strike5_diffusion_denoising_and_cut"]["weights_unchanged"])
    flags.append(data["strike6_live_15b_base"]["weights_unchanged"])
    flags.append(data["strike6_live_15b_inst"]["weights_unchanged"])
    return all(bool(x) for x in flags)


check("all 6 models full-parameter digests unchanged", all_weights_unchanged(F_JSON))

# Tamper #4: weights_unchanged tamper rejected
t4 = copy.deepcopy(F_JSON)
t4["strike6_live_15b_inst"]["weights_unchanged"] = False
check("tamper #4 weights_unchanged=False rejected", not all_weights_unchanged(t4))


def causal_invariants_ok(data: dict) -> bool:
    for k in ("smollm2-360m", "qwen2.5-0.5b"):
        m = data["strike1_3_4_core_models"][k]
        if m["strike3_rope_summary"]["max_causal_leak_cone"] != 0.0:
            return False
        # Normalized backward plaquette curvature is zero up to float32 BLAS batching roundoff (<1e-5)
        if m["strike4_plaquette_summary"]["median_content_bwd"] >= 1e-5:
            return False
    for k15 in ("strike6_live_15b_base", "strike6_live_15b_inst"):
        m = data[k15]
        if m["max_causal_leak_cone"] != 0.0 or m["max_causal_leak_plaquette_rel"] >= 1e-5:
            return False
    return True


check("zero acausal leak in all causal cones and plaquettes", causal_invariants_ok(F_JSON))

# Tamper #5: causal plaquette leak tamper rejected
t5 = copy.deepcopy(F_JSON)
t5["strike1_3_4_core_models"]["smollm2-360m"]["strike4_plaquette_summary"]["median_content_bwd"] = 1e-4
check("tamper #5 causal plaquette leak rejected", not causal_invariants_ok(t5))


def algebraic_closures_ok(data: dict) -> bool:
    for m in data["strike1_3_4_core_models"].values():
        if m["replay_error"] >= 1e-4 or m["split_attn_error"] >= 1e-4:
            return False
        if m["max_bracket_identity_error"] >= 1e-3:
            return False
        if m["strike3_rope_summary"]["max_leibniz_identity_err"] >= 1e-4:
            return False
        if m["strike3_rope_summary"]["max_offdiag_closure_err"] >= 1e-4:
            return False
    pn_dec = data["strike1_3_4_core_models"]["me5-small"]["strike1_postnorm_decouple"]
    if pn_dec is None or pn_dec["max_telescoping_err"] >= 1e-4:
        return False
    for k15 in ("strike6_live_15b_base", "strike6_live_15b_inst"):
        m = data[k15]
        if m["replay_error"] >= 1e-4 or m["max_leibniz_identity_error"] >= 1e-4:
            return False
    return True


check("all live replay, bracket, Leibniz, and post-norm closures exact", algebraic_closures_ok(F_JSON))

# Tamper #6: Leibniz identity error tamper rejected
t6 = copy.deepcopy(F_JSON)
t6["strike1_3_4_core_models"]["qwen2.5-0.5b"]["strike3_rope_summary"]["max_leibniz_identity_err"] = 1e-2
check("tamper #6 Leibniz identity tamper rejected", not algebraic_closures_ok(t6))

# Tamper #7: Post-norm 4-way telescoping tamper rejected
t7 = copy.deepcopy(F_JSON)
t7["strike1_3_4_core_models"]["me5-small"]["strike1_postnorm_decouple"]["max_telescoping_err"] = 1e-2
check("tamper #7 post-norm telescoping tamper rejected", not algebraic_closures_ok(t7))

# Verify Strike 2B (24 disjoint prompts, right-padding equivalence, 20 depth-matched sets)
for k2 in ("smollm2-360m", "qwen2.5-0.5b"):
    b1 = F_JSON["strike2_b1_parallel_ablation"][k2]
    check(f"B1 {k2}: 24 test prompts & right-pad equivalence < 1e-4",
          b1["n_test"] == 24 and b1["right_padding_equiv_max_err"] < 1e-4)

# Verify Strike 5 (all 4 noise levels & cut ablation present)
s5 = F_JSON["strike5_diffusion_denoising_and_cut"]
check("S5 Qwen3-diffusion covers p_mask in {0, 25, 50, 75} + cut ablation",
      all(pk in s5["mask_sweep"] and pk in s5["cut_ablation"] for pk in ("p00", "p25", "p50", "p75")) and
      len(s5["iterative_denoise_trajectory"]) == 5)


# Verify GUI stream byte shapes + Tamper #8
def gui_shapes_ok(g_doc: dict) -> bool:
    for f in g_doc["frames"]:
        for field in ("bracket", "mlp_vs_random", "mlp_vs_swapped", "flux", "flux_random_null",
                      "head_coupling", "plaquette_curvature", "plaquette_random_null"):
            if field in f:
                n = 1
                for dim in f[field]["shape"]:
                    n *= dim
                if len(base64.b64decode(f[field]["b64"])) != n:
                    return False
    for field in ("ledger_cos", "write_energy", "ribbons_xyz"):
        n = 1
        for dim in g_doc[field]["shape"]:
            n *= dim
        if len(base64.b64decode(g_doc[field]["b64"])) != n:
            return False
    return True


check("gui stream all int8 base64 buffers match declared shapes", gui_shapes_ok(G_JSON))

t8 = copy.deepcopy(G_JSON)
t8["frames"][0]["plaquette_curvature"]["shape"] = [99, 99]
check("tamper #8 gui shape mismatch rejected", not gui_shapes_ok(t8))

print("ALL", N_PASS, "CHECKS PASSED")
