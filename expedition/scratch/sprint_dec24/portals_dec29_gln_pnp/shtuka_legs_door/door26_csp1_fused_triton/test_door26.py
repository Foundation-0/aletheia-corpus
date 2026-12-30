"""CPU unit and negative tests. Uses no CUDA runtime or board sampler."""
import contextlib
import io
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

os.environ['CUDA_VISIBLE_DEVICES'] = ''
ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import torch
import torch.nn.functional as F

import csp1_models as m
import door26_tasks as t
import run_door26_gpu_bench as r
import triton_csp1_scan as s
import verify_door26_exact as v


def interpreter():
    # Force the body of the actual custom Function through Triton's host interpreter.
    v.require(os.environ.get('TRITON_INTERPRET') == '1', 'interpreter only')
    maxima = []
    for diagonal in (False, True):
        for n in (1, 128, 259):
            a, b, g = v.inputs(n, 'diagonal' if diagonal else 'contractive')
            a, b, g = (x[:, :, :1] for x in (a,b,g))
            if diagonal:
                a, b, g = (x[..., :1] for x in (a,b,g))
            fn = lambda x, y: s._Fused.apply(x, y, diagonal)
            z = v.derivatives(fn, a, b, g)
            ref = v.derivatives(lambda x,y:v.sequential(x,y,diagonal),
                                a.double(), b.double(), g.double())
            maxima.append(max(v.error(x,y) for x,y in zip(z,ref,strict=True)))
    v.require(max(maxima) < 1e-5, 'interpreter error')
    print(json.dumps(maxima))


class ScanTests(unittest.TestCase):
    def test_ir(self):
        self.assertEqual(len(v.static_audit()['ttir']), 4)

    def test_interpreter(self):
        proc = subprocess.run([sys.executable, '-I', '-B', '-W', 'error', __file__, 'interpret'],
                              env={**os.environ, 'TRITON_INTERPRET':'1'}, text=True,
                              stdout=subprocess.PIPE, check=True)
        self.assertLess(max(json.loads(proc.stdout)), 1e-5)

    def test_order(self):
        w,i,j,k = torch.eye(4)
        self.assertTrue(torch.equal(s.hamilton(i,j), k))
        self.assertTrue(torch.equal(s.hamilton(j,i), -k))
        a, b = s.compose(i, j, j, w)
        self.assertTrue(torch.equal(a, k) and torch.equal(b, i+j))
        self.assertEqual(v.rational()['affine_triples'], 1728)

    def test_contraction(self):
        q = F.normalize(torch.randn(2, 7, 4, dtype=torch.double), dim=-1)
        alpha = torch.randn(2, 7, 1, dtype=torch.double).sigmoid()
        a, b = q*alpha
        self.assertLess(v.error(s.hamilton(a,b).norm(dim=-1), alpha.prod(0).squeeze(-1)), 1e-14)
        self.assertEqual(s.csp1_scan_ref(torch.zeros_like(q), q).tolist(), q.tolist())

    def test_diagonal_slice(self):
        a,b,_ = v.inputs(65, 'diagonal')
        alpha = a[..., :1]
        q = F.pad(alpha,(0,3))
        self.assertTrue(torch.equal(s.csp1_scan(q, b), s.diag_scan(alpha.expand_as(b), b)))

    def test_gradcheck(self):
        x,y,_ = v.inputs(5, 'contractive')
        args = tuple(vv[:1,:,:1].double().requires_grad_() for vv in (x,y))
        self.assertTrue(torch.autograd.gradcheck(s.csp1_scan_ref, args))

    def test_odd_gradients(self):
        for n in (1,2,3,17,129,259):
            for case in v.CASES:
                self.assertLess(max(v.scan_probe(n,case).values()), 1e-5)

    def test_invalid(self):
        z = torch.zeros(1,4,4)
        for bad in (z[:,:0], z[:,:,:3], z.int()):
            with self.assertRaises(ValueError):
                s.csp1_scan(bad, bad)
        with self.assertRaises(ValueError):
            s.csp1_scan(z, z.double())


class ModelTests(unittest.TestCase):
    def test_sizes(self):
        table = m.architecture_table()
        for arm,row in table.items():
            self.assertEqual(row['parameters'], 139744 if arm in m.GATED else 139584)
            self.assertEqual(row['group_parameters'], row['parameters']+128)
        for n in (128,512,1024):
            self.assertLess(m.audit(m.PURE,2*n)['modeled_forward_flops'],
                            2*m.audit(m.PURE,n)['modeled_forward_flops'])

    def test_positive_gate_gradient_and_unit_limit(self):
        x = torch.randn(2, 37, m.D)
        bank = m.Transport(True)
        bank(x).square().mean().backward()
        self.assertGreater(bank.alpha.weight.grad.norm(dim=1).min().item(), 0.)
        old = m.Bank(m.HEADS, calibrated=True)
        old.incoming.load_state_dict(bank.incoming.state_dict())
        old.outgoing.load_state_dict(bank.outgoing.state_dict())
        with torch.no_grad():
            bank.alpha.bias.fill_(100.)
            self.assertLess(v.error(bank(x), old(x)), 1e-5)

    def test_causal_and_controls(self):
        self.assertTrue(v.model_checks()['passed'])

    def test_sliding(self):
        from shtuka_stage2_models import sliding
        q,k,val = torch.randn(3, 1, 3, 69, 16)
        loc = torch.arange(69)
        lag = loc[:,None]-loc
        ref = F.scaled_dot_product_attention(q, k, val, attn_mask=(lag >= 0) & (lag < 32))
        self.assertLess(v.error(sliding(q,k,val),ref), 1e-6)

    def test_data(self):
        train,val,proof = r.corpus()
        self.assertEqual(train.shape,(84778,129))
        self.assertEqual(val.shape,(60,2049))
        self.assertEqual(proof['excluded'],62)
        self.assertEqual(proof['train_windows_sha256'],
                         '2981e8f4f93244d532dd5f2f076822d4319d9815a8992713b68742952d42d647')
        self.assertEqual(proof['validation_windows_sha256'],
                         '7c508c189ad5912add44132c82a71d6260829cb5ab1f3082a0972784f0b4f2a7')

    def test_group_law(self):
        for word, involutions in ((t.Words(),1),(t.S4Words(),9)):
            self.assertEqual(int((word.table.diagonal()==0).sum())-1,involutions)
            self.assertFalse(torch.equal(word.table,word.table.T))
            p = s.hamilton(word.atoms[:,None], word.atoms[None,:])
            dots = p @ word.atoms.T
            if isinstance(word, t.S4Words):
                dots = dots.abs()
            self.assertTrue(torch.equal(dots.argmax(-1),word.table))

    def test_crossed_null(self):
        for word in (t.Words(),t.S4Words()):
            x, null, y = word.test(30017, 257, 'cpu')
            def labels(z):
                return word.product((z @ word.atoms.T).argmax(-1))
            self.assertTrue(torch.equal(labels(x), y))
            pairs = 24*y+labels(null)
            self.assertTrue(torch.equal(pairs.sort().values,torch.arange(576)))


class ProtocolTests(unittest.TestCase):
    def test_cli(self):
        with contextlib.redirect_stderr(io.StringIO()):
            for args in ([], ['--device','cpu'], ['--device','cuda','--smoke'],
                         ['--device','cpu','--smoke','--check-triton-on-gpu']):
                with self.assertRaises(SystemExit):
                    r.arguments(args)
        self.assertEqual(r.arguments(['--check-triton-on-gpu']).device, 'cuda')

    def test_allowlist(self):
        self.assertEqual(r.DEVICES, ('NVIDIA GeForce RTX 3080', 'GeForce RTX 3080',
                                     'NVIDIA GeForce RTX 3080 Laptop GPU'))

    def test_speed_boundaries(self):
        grid = {str(n):{m.PURE:dict(tok_s=15,energy_tok_per_j=14),
                        m.ROPE:dict(tok_s=10,energy_tok_per_j=10)} for n in m.SPEED}
        self.assertTrue(t.speed_pass(t.speed_ratios(grid)))
        for metric in grid['2048'][m.PURE]:
            ratios = t.speed_ratios(grid)
            ratios['2048'][metric] -= .0001
            self.assertFalse(t.speed_pass(ratios))

    def test_single_winner(self):
        data = {str(seed):{arm:dict(bpb={str(n):3.+{m.UNIT:.25,m.DIAG:-.05}.get(arm,0.)
                                         for n in t.EVAL}) for arm in m.ARMS} for seed in t.LM_SEEDS}
        self.assertEqual(t.lm_compare(data)['satisfying_arms'], list(m.GATED))
        data['2303'][m.PURE]['bpb']['128'] += .0001
        data['2333'][m.HYBRID]['bpb']['512'] += .0001
        self.assertFalse(t.lm_compare(data)['satisfying_arms'])

    def test_group_threshold(self):
        data = {str(seed):{arm:dict(scores={str(n):dict(accuracy=.95 if arm==m.PURE else .19)
                                            for n in t.LONG}) for arm in m.ARMS}
                for seed in t.WORD_SEEDS}
        self.assertTrue(t.group_pass(data))
        data['823'][m.ROPE]['scores']['1024']['accuracy'] = .2
        self.assertFalse(t.group_pass(data))

    def test_energy(self):
        samples = [(i*.1, 100., 1024) for i in range(10)]
        report = r.energy(samples, 0., .9, 900)
        self.assertAlmostEqual(report['energy_tok_per_j'], 10.)
        for bad in (samples[:4], samples[:3]+samples[-2:]):
            with self.assertRaises(ValueError):
                r.energy(bad, 0., .9, 900)
        res = dict(**report, raw_s_w_bytes=samples, power_source='nvidia-smi', peak_allocated_bytes=1,
                   peak_reserved_bytes=2, peak_sampled_board_bytes=1024, suite_wall_s=20.,
                   exit_allocated_bytes=0)
        d = dict(resources=res,gpu=r.DEVICES[-1])
        self.assertTrue(r.resources_ok(d))
        for key, value in [('exit_allocated_bytes',1), ('suite_wall_s',540),
                           ('peak_reserved_bytes',r.LIMIT)]:
            self.assertFalse(r.resources_ok(dict(d, resources={**res,key:value})))
        res['energy_tok_per_j'] += 1
        with self.assertRaises(ValueError):
            r.resources_ok(d)

    def test_complete_protocol_and_replay(self):
        # Construct synthetic telemetry to exercise the CUDA decision code on the CPU.
        samples = [(i/10, 100., 1024) for i in range(321)]
        res = dict(**r.energy(samples,0.,32.,100),raw_s_w_bytes=samples,power_source='nvidia-smi',
                   peak_allocated_bytes=1,peak_reserved_bytes=2,peak_sampled_board_bytes=1024,
                   suite_wall_s=35.,exit_allocated_bytes=0)
        d = dict(gpu=r.DEVICES[-1], resources=res, gpu_preflight=dict(passed=True),
                 oracle=dict(passed=True), speed={}, lm={}, groups={})
        start = 0.
        for n in m.SPEED:
            cells = d['speed'][str(n)] = {}
            for arm in m.ARMS:
                loops = 8 if arm == m.PURE else 4
                reading = r.energy(samples,start,start+1.5,loops*8*n)
                cells[arm] = dict(**reading,iterations=loops,peak_allocated_bytes=1,
                                  tok_s=reading['tokens']/reading['wall_s'])
                start += 1.5
        for seed in t.LM_SEEDS:
            d['lm'][str(seed)] = {
                a:dict(train=dict(steps=192,batch=16),validation_bytes=61440,
                       bpb={str(n):3. if a==m.HYBRID else 4. for n in t.EVAL}) for a in m.ARMS}
        for group in t.GROUPS:
            d['groups'][group] = {str(seed):{
                a:dict(train=dict(steps=256,batch=64),scores={str(n):dict(
                    examples=576,correct=576 if a==m.PURE else 0,accuracy=float(a==m.PURE),
                    null_correct=24,null_accuracy=24/576) for n in t.LONG}) for a in m.ARMS}
                for seed in t.WORD_SEEDS}
        r.decide(d, True, False)
        self.assertTrue(d['stage2b_pass'])
        self.assertFalse(d['pure_all_gates'])
        d['groups']['S4']['811'][m.PURE]['scores']['1024'].update(correct=0,accuracy=0.)
        r.decide(d, True, False)
        self.assertEqual(d['gates']['KG-4'],'KILL')
        self.assertFalse(d['stage2b_pass'])
        del d['speed']['1024'][m.DIAG]
        with self.assertRaises(ValueError):
            r.decide(d, True, False)

    def test_atomic_and_seal(self):
        self.assertIn('PREREG_SHA256SUMS', r.seal())
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder)/'verdict'
            r.atomic(path, dict(status='INCOMPLETE'))
            with self.assertRaises(ValueError):
                r.atomic(path, dict(status=math.nan))
            self.assertEqual(json.loads(path.read_bytes())['status'], 'INCOMPLETE')


if __name__ == '__main__':
    torch.set_num_threads(1)
    torch.use_deterministic_algorithms(True)
    if sys.argv[1:] == ['interpret']:
        interpreter()
    else:
        unittest.main(verbosity=2)
