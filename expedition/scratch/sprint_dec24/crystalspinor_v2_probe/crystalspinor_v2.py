"""Scratch implementation of the L6 split-spin model and causal codecs."""

import math
from pathlib import Path
import sys

import torch
from torch import nn
from torch.nn import functional as F

# Python -I excludes the script directory and PYTHONPATH.
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "crystalspinor_v0"))
from crystalspinor_l6_split import CrystalSpinorL6, SplitBlock, SplitConfig, base


def symmetric_store(x, qmax, scope="row", *, archive_margin=False):
    """Nearest-even symmetric quantization, with a unit step for zero rows."""
    axis = -1 if scope == "row" else None
    peak = x.abs().amax(dim=axis, keepdim=True)
    step = peak / qmax
    if archive_margin:
        step = step * (1 + 2**-22)
    step = torch.where(step > 0, step, 1.)
    return (x / step).round().clamp(-qmax, qmax) * step


class CausalPrecision:
    """Evaluation codec. Global mode reproduces the archived CPU evaluator.

    Row Q1.15 uses a symmetric int16 activation codebook by default. The
    pow2 option retains the archived signed Q1.15 endpoints and scale rounding.
    Recurrent and sphere stores retain their original fixed-point formats.
    """

    def __init__(self, name, scope="row", *, archive_q115=False, archive_w8=False):
        if name not in ("w8a8", "q115") or scope not in ("global", "row"):
            raise ValueError("Unknown codec or scale scope")
        self.name = name
        self.scope = scope
        self.archive_q115 = archive_q115 or scope == "global"
        self.archive_w8 = archive_w8 or scope == "global"
        self.weights = {}

    @property
    def mode(self):
        return base.NEAREST if self.name == "q115" else None

    def activation(self, x):
        if self.name == "w8a8":
            return symmetric_store(x, 127, self.scope, archive_margin=self.archive_w8)
        if self.archive_q115:
            return base.pow2_q115(x, -1 if self.scope == "row" else None)[0]
        return symmetric_store(x, 32767)

    def linear(self, module, x, *, weight=None):
        if module not in self.weights:
            w = module.weight if weight is None else weight
            bias = module.bias
            if self.name == "w8a8":
                groups = F.pad(w, (0, (-w.size(-1)) % 128)).unflatten(-1, (-1, 128))
                quant = symmetric_store(groups, 127, archive_margin=True).flatten(1)[:, :w.size(-1)]
            else:
                quant = base.pow2_q115(w)[0]
                if bias is not None:
                    bias = base.pow2_q115(bias)[0]
            self.weights[module] = quant, bias
        quant, bias = self.weights[module]
        result = F.linear(self.activation(x), quant, bias)
        return self.activation(result) if self.name == "q115" else result

    def boundary(self, name, x):
        return base.q214(x) if self.name == "q115" else x


def balanced_write(bank, key, value, s, gate, *, carrier=1):
    """Apply H_v(s) M H_u(s) + gate * carrier * v u*, for unit columns.

    Inputs can be batched, real or complex. The certified gate is 1 - s**2.
    Fraction-valued NumPy arrays can exercise the identical arithmetic.
    """
    bra_u = key.conj().swapaxes(-1, -2)
    bra_v = value.conj().swapaxes(-1, -2)
    right = bank - ((bank @ key) * (1 - s)) @ bra_u
    left = right - (value * (1 - s)) @ (bra_v @ right)
    return left + (gate * carrier * value) @ bra_u


def bank_step(bank, key, query, value, gate, write, decay=1., mode=None, before=False):
    prior = decay * bank
    if write == "balanced":
        # The head's packed spin values have fixed amplitude sqrt(dv/3) in
        # FP32. Store their unit direction and charge that gain at readout.
        u = key.unsqueeze(-1)
        v = base.project_unit_sphere(value).unsqueeze(-1)
        s = (1 - gate).sqrt()[..., None, None]
        stored = balanced_write(prior, u, v, s, 1 - s.square())
    else:
        v = value / math.sqrt(value.size(-1) // 3)
        if write == "delta":
            v = value
        error = v - (prior * key.unsqueeze(-2)).sum(-1)
        stored = prior + (gate.unsqueeze(-1) * error).unsqueeze(-1) * key.unsqueeze(-2)
    if mode is not None:
        stored = base.q411(stored)
    read = bank if before else stored
    read = (read * query.unsqueeze(-2)).sum(-1)
    if write != "delta":
        read = read * math.sqrt(value.size(-1) // 3)
    return read, stored


class ProbeBlock(SplitBlock):
    def __init__(self, cfg, write, dynamics):
        super().__init__(cfg)
        self.write = write
        self.dynamics = dynamics

    def factors(self, state, anchor, read, linear, boundary, dt, alpha_scale, state_gain=1.):
        if self.dynamics == "bounded":
            return super().factors(state, anchor, read, linear, boundary, dt, alpha_scale, state_gain)

        # Frozen-field Strang split: half exact damping, midpoint/Cayley
        # precession, half exact damping. Shared-axis factors commute, so
        # the two half steps combine into a single attenuation.
        def midpoint(direction, alpha, gamma, step, field):
            size = field.square().sum(-1).clamp_min(1e-24).sqrt()
            angle = step * gamma * size
            gamma_cayley = 2 * torch.atan(angle / 2) / (step * size)
            return base.build_pcs_factors(direction, alpha, gamma_cayley, step, field)

        a, b = state.chunk(2, -1)
        dyn_a = linear(self.fields[0], a)
        if read is not None:
            reciprocal = boundary("sphere_ewald_out", base.stereographic_to_s2(
                linear(self.ewald_out, read.flatten(-2))))
            dyn_a = dyn_a + 1.5 * linear(self.field_from_ewald, reciprocal)
        dynamic = torch.cat((dyn_a, linear(self.fields[1], b)), -1)
        fixed = linear(self.field_from_anchor, anchor)
        field = (fixed + dynamic).unflatten(-1, (-1, 3))
        direction = (fixed + state_gain * dynamic).unflatten(-1, (-1, 3))
        raw = torch.cat((linear(self.alphas[0], a), linear(self.alphas[1], b)), -1)
        alpha = (F.softplus(raw) + .05) * alpha_scale
        return midpoint(direction, alpha, self.gamma(b, linear), dt, field)

    def forward(self, state, anchor, linear, boundary, mode=None, audit=None,
                dt=None, alpha_scale=1., alpha_recip=1., zero_bank=False, state_gain=1.):
        if self.write == "delta":
            return super().forward(state, anchor, linear, boundary, mode, audit, dt,
                                   alpha_scale, alpha_recip, zero_bank, state_gain)
        if mode not in (None, base.NEAREST) or audit is not None:
            raise ValueError("The new bank supports FP32 and unaudited nearest stores")
        initial = self.initial(state.size(0))
        read = None
        if not zero_bank:
            bank = initial.bank
            path = []
            for event in zip(*(x.unbind(1) for x in self.bank_inputs(state, linear, boundary))):
                row, bank = bank_step(bank, *event, self.write, alpha_recip, mode)
                path.append(row)
            read = torch.stack(path, 1)
        dt = self.cfg.dt if dt is None else dt
        u, beta, _ = self.factors(self.convolve(state), anchor, read, linear, boundary,
                                  dt, alpha_scale, state_gain)
        if mode is None:
            scan = base.pcs_wy_scan_triton if u.is_cuda else base.pcs_wy_scan_chunked
            spins, _ = scan(u, beta, initial.spin, self.cfg.chunk_size)
        else:
            psi = base.q115(initial.spin * base.RADIUS, mode)
            path, _ = base.pcs_recurrent(base.pcs_matrices(u, beta), psi, mode, self.cfg.chunk_size)
            spins = base.hopf(path)
        return self.mix(spins, linear, boundary, read)

    def event(self, state, anchor, carry, tick, mode, alpha_recip, zero_bank, read_before_write):
        if self.write == "delta":
            return super().event(state, anchor, carry, tick, mode, alpha_recip, zero_bank, read_before_write)
        if mode not in (None, base.NEAREST):
            raise ValueError("The new bank supports FP32 and nearest stores")
        linear, boundary = base.direct_linear, base.identity_boundary
        history = torch.cat((carry.history[:, 1:], state), 1)
        read, bank = None, carry.bank
        if not zero_bank:
            inputs = self.bank_inputs(state, linear, boundary, carry.history)
            read, bank = bank_step(bank, *(x[:, 0] for x in inputs), self.write,
                                   alpha_recip, mode, read_before_write)
            read = read.unsqueeze(1)
        u, beta, _ = self.factors(self.convolve(state, carry.history), anchor, read,
                                  linear, boundary, self.cfg.dt, 1.)
        psi = base.pcs_write(base.pcs_matrices(u[:, 0], beta[:, 0]), carry.spin, mode,
                             tick % self.cfg.chunk_size == 0)
        return self.mix(base.hopf(psi).unsqueeze(1), linear, boundary, read), base.LayerState(psi, bank, history)


class CrystalSpinorV2(CrystalSpinorL6):
    def __init__(self, *, write="balanced", dynamics="bounded", cfg=None):
        if write not in ("delta", "delta_scaled", "balanced") or dynamics not in ("bounded", "symp"):
            raise ValueError("Unknown write or dynamics")
        nn.Module.__init__(self)
        self.cfg = cfg = cfg or SplitConfig(ewald_heads=2, ffn_spins=264)
        self.token_embed = nn.Embedding(cfg.vocab_size, cfg.d_model)
        self.blocks = nn.ModuleList(ProbeBlock(cfg, write, dynamics) for _ in range(cfg.n_layers))
        self.exit_head = base.BlockExit(cfg.n_spins)
        self.lm_head = nn.Linear(cfg.d_model, cfg.vocab_size, bias=False)
        nn.init.normal_(self.lm_head.weight, std=1 / math.sqrt(cfg.d_model))
        with torch.no_grad():
            for block in self.blocks:
                block.fields[1].bias.normal_(std=.5)

    def forward(self, ids, depth=6, *, precision=None, return_states=False):
        if depth < 1:
            raise ValueError("Depth must be positive")
        linear = precision.linear if precision else base.direct_linear
        boundary = precision.boundary if precision else base.identity_boundary
        mode = precision.mode if precision else None
        anchor = state = self.embed(ids, boundary)
        for _ in range(depth):
            previous = state
            state = self.refine(state, anchor, linear, boundary, mode)
        logits = self.readout(state, None, linear, boundary)
        return (logits, previous, state) if return_states else logits


def fp_loss(current, previous):
    """Mean squared Euclidean residual per Bloch triple."""
    return (current - previous).unflatten(-1, (-1, 3)).square().sum(-1).mean()
