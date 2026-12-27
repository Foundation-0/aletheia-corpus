from pathlib import Path
p=Path('verify_cdqi_v4.py')
s=p.read_text()
def sub(a,b,new):
    global s
    i=s.index(a)
    s=s[:i]+new+s[s.index(b,i):]
s=s.replace('from fractions import Fraction','from collections import Counter\nfrom fractions import Fraction')
s=s.replace('post-norm ANE','post-norm').replace('ane_q15_16_overflow','q15_16_overflow')
s=s.replace('def quant4_h64_group64(x: torch.Tensor)', 'def quant4_group64(x: torch.Tensor, rotate: bool = True)').replace('quant4_h64_group64(', 'quant4_group64(')
s=s.replace('torch.matmul(xb, H64_CPU)','xb @ H64_CPU if rotate else xb').replace('torch.matmul(xq, H64_CPU)','xq @ H64_CPU if rotate else xq')
sub('    def forward(self, x: torch.Tensor, repds_shrink', 'class RMSNormStd', '''    def forward(self, x: torch.Tensor, repds_shrink: float = 1.0, *, up=None) -> torch.Tensor:
        if x.dtype == torch.float16:
            # Each finite half operand is scaled BEFORE multiplication. The scale
            # product may exceed 65504. Keep it and the reduction in FP32.
            def prescale(t):
                block = t.float().reshape(-1, 64)
                scale = block.abs().amax(-1, keepdim=True)
                scale = torch.where(scale == 0, 1.0, scale)
                return block / scale, scale

            xb, scale = prescale(x)
            if up is not None:
                _require(up.dtype == x.dtype and up.shape == x.shape, "mismatched gated operands")
                ub, up_scale = prescale(up)
                xb = xb * ub
                scale = scale * up_scale
            # Preserve the additive 1 even for small and zero products.
            yb = xb * (scale * torch.rsqrt(1 + scale.square() * xb.square().mean(-1, keepdim=True)))
            return (yb.reshape_as(x) * (self.gain().float() * repds_shrink)).half()

        if up is not None:
            x = x * up
        xb = x.view(*x.shape[:-1], -1, 64)
        yb = xb * torch.rsqrt(1.0 + (xb * xb).mean(dim=-1, keepdim=True))
        return yb.view_as(x) * (self.gain() * repds_shrink)


''')
s=s.replace('class DirectKVModel',Path('../../../part1').read_text()+'class DirectKVModel')
sub('    def _sparse_wd_csd_v6_last(', '    def forward_full_sequence', '''    def _sparse_wd_csd_v6_last(
        self, q, k, v, occ, lag, rec, gamma, sink, audit=None, prune_margin=6.5
    ):
        """Default routing sees only projected keys. Controls run separately on the same scores."""
        out = torch.empty_like(rec)
        totals = {}
        for b in range(len(k)):
            for h in range(self.h):
                keys = k[b, h].double()
                args = (keys, q[b, h].double(), occ[b, h].double(), lag[h].double(),
                        gamma[h].double(), sink[h].double(), prune_margin)
                groups = pca_groups(keys)
                keep, scores, counts = screen(groups, *args)
                totals.setdefault("pca", Counter()).update(counts)
                logits = torch.cat((sink[h:h+1].double(), scores[keep]))
                pr = logits.softmax(0)
                out[b, h] = pr[0] * rec[b, h].double() + pr[1:] @ v[b, h, keep].double()
                if audit is not None:
                    ids, generator = audit
                    controls = control_groups(ids[b], occ[b, h], generator)
                    controls["shuffled_pca"] = groups[torch.randperm(len(groups), generator=generator)]
                    for name, labels in controls.items():
                        _, _, stats = screen(labels, *args)
                        totals.setdefault(name, Counter()).update(stats)
        return out, totals

''')
s=s.replace('self._forward_core(h, keys, sparse_v6=', 'self._forward_core(h, sparse_v6=')
s=s.replace('self, h: torch.Tensor, keys: torch.Tensor, sparse_v6: bool = False, repds_shrink: float = 1.0','self, h: torch.Tensor, sparse_v6: bool = False, repds_shrink: float = 1.0, audit=None')
sub('                y_last, p_frac,', '                h_last = h', '''                y_last, totals = self._sparse_wd_csd_v6_last(
                    q[:, :, -1], k[:, :, :-1], v[:, :, :-1], occ_last, rmd_last,
                    y_rec[:, :, -1], gk_last.flatten(), sink_last.flatten(), audit,
                )
''')
s=s.replace('return h_last, z, p_frac, top_h_p, viol','return h_last, z, totals')
s=s.replace('self, keys: torch.Tensor, vals: torch.Tensor, sparse_v6: bool = False, repds_shrink: float = 1.0','self, keys: torch.Tensor, vals: torch.Tensor, sparse_v6: bool = False, repds_shrink: float = 1.0, *, control_gen=None')
s=s.replace('h_last, _, p_frac, top_h_p, viol = self._forward_core(h, sparse_v6=True, repds_shrink=repds_shrink)', '''audit = (keys[:, :-1], control_gen) if control_gen is not None else None
            h_last, _, totals = self._forward_core(h, sparse_v6=True, repds_shrink=repds_shrink, audit=audit)''')
s=s.replace('return out, p_frac, top_h_p, viol','return out, totals')
s=s.replace('F.silu(self.w_gate(u2)) * self.w_up(u2),','F.silu(self.w_gate(u2)), up=self.w_up(u2),')
sub('            # (Dory','            w_up_w', '            # Common post-normalisation stress, norm 54.5 * sqrt(64).\n')
sub('                # Even if u2 enters','            else:', '''                z_adv = m.ffn_ball(F.silu(m.w_gate(u_aligned[None])), up=m.w_up(u_aligned[None]))
''')
p.write_text(s)
