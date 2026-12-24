from pathlib import Path
p=Path('gpu_bench_hodge_attention.py')
s=Path('../'+p.name).read_text()
def splice(a,b,c):
    global s
    i=s.index(a)
    s=s[:i]+c+s[s.index(b,i):]
splice('"""Strike','from __future__','''"""Five tied attention models on graph equilibria. Run GPU jobs via run_guarded.sh."""
''')
s=s.replace('ARMS = ("std_mha",','ARMS = ("std_mha", "std_mha_prenorm",').replace('all 4 arms','all arms').replace('ALL 4 arms','all arms')
s=s.replace('self.done =','self.poll_error = None\n        self.done =').replace('        while not self.done.wait(0.05):\n            self._sample()', '''        try:
            while not self.done.wait(0.05):
                self._sample()
        except Exception as exc:
            self.poll_error = exc''').replace('        s = self.samples','        if self.poll_error:\n            raise self.poll_error\n        s = self.samples')
s=s.replace('"energy_j": joules,','''"energy_j": joules,
            "energy_j_per_step": joules / steps,
            "scope": "Whole GPU, includes setup and evaluation, no idle subtraction. Steps count optimizer updates.",''')
splice('# ---------------------------------------------------------------- Exact Spectral','# ---------------------------------------------------------------- Attention','''def norm_upper(matrix: torch.Tensor, skew: bool = False) -> torch.Tensor:
    """Schatten-32 upper bound for a real symmetric or skew matrix.

    For normal matrices ||A^16||_F^2 = sum sigma_i^32. Each nonzero
    singular value of a skew matrix occurs at least twice. Scale first
    to keep powers in range and avoid synchronizing a CUDA eigensolver.
    """
    scale = torch.linalg.vector_norm(matrix, dim=(-2, -1), keepdim=True).clamp_min(1e-12)
    power = matrix / scale
    for _ in range(4):
        power = power @ power
    total = power.square().sum(dim=(-2, -1)) / (2 if skew else 1)
    return scale[..., 0, 0] * total.clamp_min(1e-32).pow(1 / 32)


def sharp_ceiling(h: float, m: float, rho: float, gamma: float) -> float:
    """Return sqrt(12) times the allowed skew norm with slack on its square."""
    check(h > 0 and m > 0 and rho >= 0 and 0 < gamma < 1, "invalid gate")
    beta_sq = 2 * m / h - m * m - m * rho
    check(beta_sq > 0, "no strict stability budget")
    return math.sqrt(12 * gamma * beta_sq)


''')
splice('        check(step_h *','        self.arm = arm','')
splice('        # Exact Lean','        scale = 1.0','''        self.w_max = sharp_ceiling(step_h, damp_m, rho_pot, gate_gamma)

''')
s=s.replace('sym_spectral_norm_upper(M_raw)','norm_upper(M_raw)').replace('        M = 0.5 * (Wv_h @ Wo_h + Wo_h.T @ Wv_h.T)','        M = Wv_h @ Wo_h')
s=s.replace('    def forward(\n        self,\n        X: torch.Tensor,','''    def channels(self, diagnostics: bool):
        """Only the spatial matrices vary with depth."""
        if self.arm.startswith("std_mha"):
            return None
        dp = self.d_model if self.arm == "kf_rev_attn" else self.n_pot * self.d_head
        pot = self._compute_sym_psd_channel_map(self.W_V[:, :dp], self.W_O[:dp])
        curl = []
        for i in range(dp, self.d_model, self.d_head):
            j = i + self.d_head
            M = self._compute_sym_curl_channel_map(self.W_V[:, i:j], self.W_O[i:j])
            bound = norm_upper(M) if diagnostics or self.arm == "hsa_gated" else None
            curl.append((M, bound))
        return pot, curl

    def forward(
        self,
        X: torch.Tensor,
        channels,''')
s=s.replace('if self.arm == "std_mha":','if self.arm.startswith("std_mha"):').replace('            V = (X @','            values = X_qk if self.arm == "std_mha_prenorm" else X\n            V = (values @')
s=s.replace('self._compute_sym_psd_channel_map(self.W_V, self.W_O)','channels[0]').replace('self._compute_sym_psd_channel_map(self.W_V[:, :dp], self.W_O[:dp, :])','channels[0]')
splice('        # Exact positive degree','        d_half =','''        # A common scalar preserves detailed balance. Clipping individual degrees would break it.
        log_d = torch.logsumexp(L_mix, dim=-1)
        log_d_centered = log_d - log_d.mean(dim=-1, keepdim=True)
''')
s=s.replace('torch.sqrt(torch.sum(d_half * d_half, dim=-1, keepdim=True) + 1e-12)','torch.linalg.vector_norm(d_half, dim=-1, keepdim=True)')
splice('        # Exact spectral curl','        # Compute channel','''        need_bound = self.arm == "hsa_gated" or return_diag
        if need_bound:
            k_spec_heads = norm_upper(K_tilde, skew=True)

''')
splice('        for idx in range(self.n_curl):','            KX_w =','''        for idx, (M_c, m_spec_c) in enumerate(channels[1]):
            if need_bound:
                w_curl_total = w_curl_total + g_curl[idx] * math.sqrt(12.0) * k_spec_heads[:, idx] * m_spec_c
''')
s=s.replace('        for t in range(depth):\n            X_qk = self.norm_qk(X + X_in)','''        channels = self.attn.channels(return_metrics)
        for t in range(depth):
            X_qk = self.norm_qk(X if self.arm == "std_mha_prenorm" else X + X_in)''').replace('self.attn(X, X_qk,','self.attn(X, channels, X_qk,')
splice('def estimate_attn_macs_per_step', '# ---------------------------------------------------------------- Synthetic','''def estimate_attn_macs_per_step(arm: str, n_tokens: int, d_model: int, n_heads: int,
                                batch: int, depth: int) -> float:
    """Forward matrix products per example per loop, amortizing shared channel work."""
    n, d, c = n_tokens, d_model, n_heads // 2
    if arm.startswith("std_mha"):
        return 4 * n * d**2 + 2 * n**2 * d
    if arm == "kf_rev_attn":
        return 3 * n * d**2 + 3 * n**2 * d + 6 * d**3 / (batch * depth)
    # Q,K, potential and c curl maps. Two matvecs and two outer products per projection.
    base = (3+c) * n*d**2 + (2.5+c) * n**2*d + 4*c*n**2
    # Gram maps and channel norm powers once per batch. Four powers per spatial skew.
    gated = arm == "hsa_gated"
    return base + (5.5 + 4*c*gated)*d**3 / (batch*depth) + 4*c*n**3*gated


''')
s=s.replace('    screen_lambda: float = 0.22,','    screen_lambda: float = 0.22,\n    hub_max: float = 3.0,').replace('rng.uniform(0.3, 3.0,','rng.uniform(0.3, hub_max,')
s=s.replace('    alpha: float = 0.75,','    alpha: float = 0.75,\n    longer: bool = False,').replace('    in_dim = 2 * n_nodes + 2','    width = 9 if longer else n_nodes\n    in_dim = 2 * width + 2')
s=s.replace('        part = partitions','''        if longer:
            # Keep the trained input width. A random projection gives unit, nonorthogonal IDs.
            Q_orth = Q_orth[:, :width]
            Q_orth /= np.linalg.norm(Q_orth, axis=1, keepdims=True)

        part = partitions''')
s=s.replace('        s[j0, 1] =','        if longer:\n            j0 = int(rng.integers(n_nodes))\n        s[j0, 1] =')
s=s.replace(':n_nodes] = Q_orth',':width] = Q_orth').replace('n_nodes : 2 * n_nodes] = Q_orth','width : 2 * width] = Q_orth').replace('2 * n_nodes :] = s','2 * width :] = s')
s=s.replace('    val_data: tuple[torch.Tensor, ...],','    val_data: tuple[torch.Tensor, ...],\n    ood_data: tuple[torch.Tensor, ...],').replace('seed * 100 + ARMS.index(arm)','seed * 100')
s=s.replace('estimate_attn_macs_per_step(arm, n_nodes, d_model, n_heads)','estimate_attn_macs_per_step(arm, n_nodes, d_model, n_heads, batch_size, train_depth)')
splice('    model.train()', '    mse_6 =','''    model.train()
    graph = None
    # Capture only forward/backward. Optimizer, permutation and schedule stay eager.
    # The first three batches are ordinary updates. Capture records, replay executes.
    static_z, static_y = torch.empty_like(Z_tr[:batch_size]), torch.empty_like(Y_tr[:batch_size])

    def gradients(z, y):
        opt.zero_grad(set_to_none=True)
        pred, _ = model(z, depth=train_depth)
        loss = F.mse_loss(pred, y)
        loss.backward()
        torch.nn.utils.clip_grad_norm_(model.parameters(), 2.0)
        return loss

    check(n_tr % batch_size == 0, "need whole batches")
    start_time = time.perf_counter()
    for ep in range(epochs):
        perm = torch.randperm(n_tr, device=device)
        losses = []
        for idx in perm.split(batch_size):
            static_z.copy_(Z_tr[idx])
            static_y.copy_(Y_tr[idx])
            if device.type == "cuda" and total_steps >= 3:
                if graph is None:
                    graph = torch.cuda.CUDAGraph()
                    with torch.cuda.graph(graph, stream=torch.cuda.current_stream()):
                        captured_loss = gradients(static_z, static_y)
                graph.replay()
                loss = captured_loss
            else:
                loss = gradients(static_z, static_y)
            opt.step()
            losses.append(loss.detach().clone())
            total_steps += 1
            total_tokens += batch_size * n_nodes * train_depth
        scheduler.step()
        final_train_mse = torch.stack(losses).mean().item()
        check(math.isfinite(final_train_mse), f"nonfinite training loss {arm} {seed} {ep}")
    train_seconds = time.perf_counter() - start_time

    model.eval()
    def evaluate(data, depth):
        Z, Y, *indices = (x.to(device) for x in data)
        pred, diag = model(Z, depth=depth, return_metrics=True)
        mse = F.mse_loss(pred, Y).item()
        check(math.isfinite(mse), f"nonfinite evaluation {arm} {seed} {depth}")
        if regime == "B":
            rows = torch.arange(len(Z), device=device)
            gap = pred[rows, indices[0], 0] - pred[rows, indices[1], 0]
            diag.update(dir_acc=(gap > 0).float().mean().item(), dir_margin=gap.mean().item())
        return dict(mse=mse, **diag)

    with torch.no_grad():
        eval_by_depth = {f"T{T}": evaluate(val_data, T) for T in EVAL_DEPTHS}
        ood = evaluate(ood_data, 48)

''')
s=s.replace('        "arm": arm,','        "arm": arm,\n        "train_seconds": train_seconds,\n        "ood_T48": ood,')
s=s.replace('            va = generate_regime_a','            ood = generate_regime_a_dataset(n_val, n_nodes, 5000 + seed, screen_lambda=0.08, hub_max=9)\n            va = generate_regime_a').replace('            va = generate_regime_b','            ood = generate_regime_b_dataset(n_val, 18, 6000 + seed, longer=True)\n            va = generate_regime_b')
s=s.replace('                val_data=va,','                val_data=va,\n                ood_data=ood,').replace('            per_arm_runs[arm].append(res)','            print(regime, seed, arm, round(res["train_seconds"], 2), "s", flush=True)\n            per_arm_runs[arm].append(res)')
s=s.replace('    return {\n        "regime": regime,','''    # Retain the original mean checks above and test each paired seed separately.
    paired = []
    for i, seed in enumerate(seeds):
        runs = {a: per_arm_runs[a][i] for a in ARMS}
        def metric(a, t, k):
            return runs[a]["eval_by_depth"][t][k]
        checks = {f"lower_mse_than_{a}": metric("hsa_gated","T48","mse") < metric(a,"T48","mse")
                  for a in ("std_mha", "std_mha_prenorm")}
        if regime == "A":
            checks.update(stable=runs["hsa_gated"]["extrap_ratio_48_over_6"] < 2,
                          reversible=metric("kf_rev_attn","T48","kolm_3cycle_gap") < 1e-6)
        else:
            control = metric("kf_rev_attn","T24","dir_acc")
            checks.update(near_chance=abs(control - 0.5) < 0.12,
                          separates=metric("hsa_gated","T24","dir_acc") > control + 0.20,
                          higher_direction=metric("hsa_gated","T48","dir_acc") >
                          max(metric(a,"T48","dir_acc") for a in ("std_mha", "std_mha_prenorm")))
        paired.append(dict(seed=seed, checks=checks, passed=all(checks.values())))
    verdict["paired_passes"] = sum(r["passed"] for r in paired)
    verdict["all_seeds_pass"] = all(r["passed"] for r in paired)
    return {
        "paired": paired,
        "regime": regime,''')
s=s.replace('Strike 6 ','').replace('K-06 violation: ','')
s=s.replace('        check(torch.cuda.is_available(),','''        check(os.environ.get("ALETHEIA_RESOURCE_GUARD_ACTIVE") == "1", "use run_guarded.sh")
        check(torch.cuda.is_available(),''').replace('        nvml_enabled = True','''        check(seeds and len(set(seeds)) == len(seeds), "need distinct seeds")
        torch.cuda.set_stream(torch.cuda.Stream())
        nvml_enabled = True''')
s=s.replace('        "torch": torch.__version__,','''        "torch": torch.__version__,
        "numpy": np.__version__,
        "python": os.sys.version.split()[0],''')
s=s.replace('    entry["status"] = "flushed_before_teardown"','    entry["pre_teardown_checkpoint"] = True\n    entry["status"] = "flushed_before_teardown"')
p.write_text(s)
