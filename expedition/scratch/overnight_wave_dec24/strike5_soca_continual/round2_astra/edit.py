from pathlib import Path
p=Path('gpu_bench_soca_continual.py')
s=Path('round2_astra/original/'+p.name).read_text()
def sub(a,b):
 global s
 if a not in s: raise ValueError(a)
 s=s.replace(a,b)
def block(a,b,v=''):
 global s
 i=s.index(a)
 j=s.index(b,i)
 s=s[:i]+v+s[j:]
block('"""Strike','from __future__','''"""Compare merged LoRA adapters on synthetic trajectories and offline Qwen domains.

Use run_guarded.sh for GPU runs. See README.md for sampling, controls and gates.
"""
''')
sub('import copy\n','')
sub('import sys\n','')
block('TRACK_A_CORE_ARMS','def check','''CORE = ("seq_lora", "ewc_diag_lora", "rand_subspace_lora", "soca_viterbi")
EWC_GRID = {"A": (0.05, 0.5, 5.0, 50.0), "B": (5.0, 50.0, 500.0, 5000.0)}


''')
sub('self.t0_ns = 0','self.t0_ns = 0\n        self.error = None')
sub('        while not self.done.wait(0.05):\n            self._sample()', '''        try:
            while not self.done.wait(0.05):
                self._sample()
        except Exception as exc:
            self.error = exc''')
sub('        s = self.samples','        if self.error is not None:\n            raise self.error\n        s = self.samples')
sub('self.rho: float = 0.0','self.rho: float = 0.0\n        self.tail_max = 0.0')
sub('self.U = evecs[:, :k].contiguous()', 'self.U = evecs[:, :k].contiguous()\n        self.tail_max = float(evals[k].item()) if k < self.d_in else 0.0')
sub('self.lam = evals[:k].contiguous()', 'self.lam = evals[:k].clone()')
sub('Exact rank-k merge','Truncated merge')
sub('a_ridge: float) -> tuple[float, float]:','a_ridge: float, use_tail_max: bool = False) -> tuple[float, float]:')
sub('Theorem 2.3 leak mu_leak','leak proxy mu_leak')
sub('(exact AM-GM + tail residual drift ceiling!).','using the mean tail as a proxy.')
sub('max(0.25 * alpha, self.rho)','max(0.25 * alpha, self.tail_max if use_tail_max else self.rho)')
sub('Theorem 2.3 residual leakage','estimated leakage')
sub('Theorem 2.3 leak floor','leak estimate')
sub('eliminating AdamW coordinate-wise momentum leakage into forbidden subspaces!', 'so the filter also applies after adaptive optimizer rescaling.')
block('        dW = self.delta_weight()', '# ---------------------------------------------------------------- Track A: Synthetic','''        # Round the sum once. Measure the actual represented change for cosine.
        old = self.base.weight.float().clone()
        self.base.weight.copy_(old + self.delta_weight())
        return self.base.weight.float() - old


class EWCKroneckerDiag:
    """Online anchor at the last merge, with a sum of diagonal Kronecker products."""

    def __init__(self):
        self.factors = []

    def accumulate(self, f_out, c_in):
        def normalize(v):
            return v / v.mean().clamp_min(torch.finfo(v.dtype).tiny)
        self.factors.append({k: (normalize(f_out[k]), normalize(c_in[k])) for k in c_in})

    def penalty(self, adapters):
        terms = []
        entries = 0
        for name, ad in adapters.items():
            A, B = ad.effective_A(), ad.lora_B
            for factors in self.factors:
                fo, ci = factors[name]
                left = (B * fo[:, None]).T @ B
                right = (A * ci[None, :]) @ A.T
                terms.append((left * right).sum() * ad.scale**2)
            entries += ad.in_features * ad.out_features
        return 500.0 * torch.stack(terms).sum() / entries


''')
sub('input_ids: torch.Tensor, return_layer0_hidden: bool = False','input_ids: torch.Tensor')
block('        h0 = None','        return logits\n','''        for blk in self.layers:
            x = blk(x)
        logits = self.lm_head(self.norm_f(x))
''')
block('    """Generate deterministic','    rng = np.random','''    """All trajectories start with the same token. Dynamics and actions are observable."""
''')
for val in [96,97,98,99]: sub(f'data[i, 0] = {val}', 'data[i, 0] = 95')
sub('flip (r -> -r mod 16, f -> 1-f)','right reflection (f -> 1-f)')
sub('                    r = (-r) % 16\n','')
sub('    do_merge: bool = True,\n','')
sub(' (if do_merge)','')
sub('ad.merge_into_base() if do_merge else ad.delta_weight()','ad.merge_into_base()')
block('    if hasattr(model, "enable_input_require_grads")','@torch.no_grad()\ndef collect_tap_grams','\n\n')
sub('_ = model(input_ids=inp, use_cache=False)','model.model(input_ids=inp, use_cache=False)')
sub('"""Collect exact Kronecker-diagonal Fisher (f_out, c_in) on Task t calibration batches."""','"""Estimate diagonal factors using token activations and loss gradients."""')
block('    # Track requires_grad','    saved_req = {}')
block('        if had_gc:', '    c_in_out')
sub('loss = F.cross_entropy(logits.reshape(-1, logits.shape[-1]), inp[:, 1:].reshape(-1))','loss = F.cross_entropy(logits[:, 3:].reshape(-1, logits.shape[-1]), inp[:, 4:].reshape(-1))')
sub('            loss.backward()','            loss.backward()\n            del loss\n            if is_hf_model:\n                del out')
block('    routed_bank:',') -> tuple[float, float]:\n    """Evaluate')
block('        if routed_bank is None:', '        # Score positions','        logits = model(inp)\n\n')
block('@torch.no_grad()\ndef fit_task_key_basis','# ---------------------------------------------------------------- Track B:')
sub('if fp and len(fp) >= 120:', 'if fp and len(fp) >= 120 and fp.strip() not in lean_texts:')
block('def run_track_b(', '# ---------------------------------------------------------------- Preregistered')
s=s[:s.index('# ---------------------------------------------------------------- Main Guarded')]
sub('    core_arms: tuple[str, ...],\n','')
sub('soca_gain / max(seq_gain, 1e-6) if seq_gain > 0 else 1.0','soca_gain / seq_gain if seq_gain > 0 else None')
sub('bool(plasticity_ratio >= 0.60)','bool(plasticity_ratio is not None and plasticity_ratio >= 0.60)')
sub('    all_pass = all(','''    if "soca_uniform" in results_by_arm:
        wins = sum(s["final_avg_loss"] < b["final_avg_loss"]
                   for s, b in zip(soca_runs, results_by_arm["soca_uniform"], strict=True))
        gates["diagnostic_wins_vs_uniform"] = {"wins": wins, "total": n_seeds}
    all_pass = all(''')
p.write_text(s)
