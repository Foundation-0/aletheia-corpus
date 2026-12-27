from pathlib import Path
p=Path('verify_cdqi_v4.py')
s=p.read_text()
def sub(a,b,new):
    global s
    i=s.index(a)
    s=s[:i]+new+s[s.index(b,i):]
def read(name):return Path('../../../'+name).read_text()
s=s.replace('        q15_limit =', '        bias = cert.get("abs_bias", Fraction(0))\n        q15_limit =').replace('            and isinstance(claimed_bound, Fraction)','            and isinstance(bias, Fraction) and bias >= 0\n            and isinstance(claimed_bound, Fraction)').replace('true_bound = Fraction(8, 1) * g_max * acc','true_bound = Fraction(8, 1) * g_max * acc + bias')
sub('def infer_and_check_rational_suite','    # 2. Cert-2',read('rows'))
sub('        "v4_certified_linear_rows":','        "core_certificates_proved"', '        "projections": row_stats,\n')
s=s.replace('def run_suite3_and_5_neural_and_silicon',read("stress")+read("sweep")+'def run_suite3_and_5_neural_and_silicon')
s=s.replace('    for arm in ["rope", "alibi", "hd", "v4"]:', '''    data_gen = torch.Generator().manual_seed(777)
    training = [sample_direct_kv_batch(28, 32, data_gen, 8) for _ in range(280)]
    for arm in ["rope", "alibi", "hd", "v4"]:''').replace('        data_gen = torch.Generator().manual_seed(777)\n','')
sub('        opt = torch.optim.AdamW(m.parameters(), lr=4.2e-3','        models[arm] = m','        final_loss = train_arm(m, training)\n')
sub('    # Live WD-CSD v6 Sparse','    # Suite 5:', '    checkpoint_results = checkpoint_study(m4, training)\n\n')
s=s.replace('"live_wd_csd_v6_sparse": sparse_v6_results','"paired_study": checkpoint_results')
s=s.replace('cdqi_v4.verify.v1",','cdqi_v4.verify.v2",\n        "bandwidth_crossover": check_crossover(),')
s=s.replace('repds_shrink: float = 1.0, audit=None','repds_shrink: float = 1.0, audit=None, last_only=False')
s=s.replace('*, control_gen=None','*, control_gen=None, last_only=False')
s=s.replace('h, z = self._forward_core(h, sparse_v6=False, repds_shrink=repds_shrink)','h, z = self._forward_core(h, repds_shrink=repds_shrink, last_only=last_only)')
sub('            kk_sim = torch.matmul(k, k.transpose(-2, -1))','            dots = torch.matmul(q, k.transpose(-2, -1))', '''            alpha_occ = 4.0 + 60.0 * torch.sigmoid(self.raw_occ)
            alpha_rmd = 2.0 * torch.sigmoid(self.raw_alpha)
            pos = torch.arange(T, dtype=h.dtype)
            final = sparse_v6 or last_only
            times = pos[-1:] if final else pos
            dt = (times[:, None] - pos[None, :]).clamp(min=0.0)
            hd_rmd = (dt[:, :, None] / (dt[:, :, None] + self.dyadic_taus[None, None, :])).mean(dim=-1)
            if final:
                # Only writes strictly between the archived key and final query
                # contribute. Tile the quadratic work to bound peak memory.
                occ = torch.zeros(B, self.h, T - 1)
                for start in range(0, T - 1, 128):
                    end = min(T - 1, start + 128)
                    sim = k[:, :, start:end] @ k[:, :, :end].transpose(-2, -1)
                    pair = 0.5 * beta[:, :, start:end, None] * F.relu(sim - 0.5).square()
                    occ[:, :, :end] += pair.tril(diagonal=start - 1).sum(-2)
                gk = gamma_h * kappa[0, 0, -1, 0]
                penalty = -(alpha_occ * kappa[0, 0, -1, 0])[:, None] * occ
                lag = -alpha_rmd[:, None] * hd_rmd[0, :-1]
                sink = self.theta0 * kappa[0, 0, -1, 0]
                if sparse_v6:
                    y_last, totals = self._sparse_wd_csd_v6_last(
                        q[:, :, -1], k[:, :, :-1], v[:, :, :-1], penalty, lag,
                        y_rec[:, :, -1], gk, sink, audit,
                    )
                else:
                    scores = gk[:, None] * (q[:, :, -1:] * k[:, :, :-1]).sum(-1) + penalty + lag
                    pr = torch.cat((sink.expand(B, -1).unsqueeze(-1), scores), -1).softmax(-1)
                    y_last = pr[..., :1] * y_rec[:, :, -1] + (pr[..., 1:, None] * v[:, :, :-1]).sum(-2)
                h = h[:, -1:]
                y = y_last.unsqueeze(2)
            else:
                kk_sim = torch.matmul(k, k.transpose(-2, -1))
                tril_strict = torch.tril(torch.ones(T, T, dtype=torch.bool), diagonal=-1)
                occ_pair = 0.5 * beta.unsqueeze(-1) * (F.relu(kk_sim - 0.5) ** 2)
                occ_pair = occ_pair.masked_fill(~tril_strict[None, None, :, :], 0.0)
                occ_cum = torch.cumsum(occ_pair, dim=-2)
                occ_before_t = torch.cat([torch.zeros(B, self.h, 1, T, dtype=h.dtype), occ_cum[:, :, :-1, :]], dim=-2)
''')
i=s.index('            dots = torch.matmul(q, k.transpose(-2, -1))')
j=s.index('            phi1 = self.out_ball1',i)
s=s[:i]+''.join('    '+x if x.strip() else x for x in s[i:j].splitlines(True))+s[j:]
s=s.replace('self.wo(y.transpose(1, 2).contiguous().view(B, T, D))','self.wo(y.transpose(1, 2).contiguous().view(B, -1, D))',1)
s=s.replace('            return h, z\n\n        u = self.norm1(h)','            return (h, z, totals) if sparse_v6 else (h, z)\n\n        u = self.norm1(h)')
s=s.replace('                    corr += int((logits.argmax(-1) == tb).sum().item())','''                    if arm == "v4" and tot == 0:
                        last, _ = m(kb, vb, last_only=True)
                        _require((last - logits).abs().max() < 1e-4, "tiled final query mismatch")
                    corr += int((logits.argmax(-1) == tb).sum().item())''')
p.write_text(s)
