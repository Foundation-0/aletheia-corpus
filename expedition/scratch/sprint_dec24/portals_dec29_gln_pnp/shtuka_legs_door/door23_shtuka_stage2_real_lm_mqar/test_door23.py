"""Offline CPU tests, including negative controls for the decision rule."""
from pathlib import Path
import json
import sys
import tempfile
import unittest

sys.path.insert(0,str(Path(__file__).resolve().parent))
import torch
import torch.nn.functional as F
from door23_data import corpus, digest, multiply, recall, table_ids, recall_holdout
from door23_decisions import compare
from door23_meter import DEVICES, energy
from door23_tasks import (EVAL, SPEED, STEPS_A, STEPS_B, EPISODES, POLICIES, WALL,
                          PEAK, expand, rates, optimizer, recall_batches)
from run_door23_gpu_bench import atomic, FILES, seal
from shtuka_stage2_models import (ARMS, PURE, HYBRID, ROPE, DIAG, UNCAL, ByteLM,
                                  architecture_table, diagonal_scan, sliding, gauge, su2_scan)
from verify_door23_exact import SEEDS, verify, valid

torch.set_num_threads(1)
torch.use_deterministic_algorithms(True)


class Algebra(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = verify()

    def test_scan(self):
        self.assertTrue(valid(self.report))
        for row in self.report['seeds'].values():
            for entry in row['scan'].values():
                self.assertLess(entry['max_abs_err'], 1e-5)
                self.assertLess(entry['gram_frobenius'], 1e-5)
        i,j = [0.,1.,0.,0.], [0.,0.,1.,0.]
        q = torch.tensor([[i,j,[0.]*4]])
        self.assertEqual(su2_scan(q)[0,-1].tolist(),[0.,0.,0.,1.])

    def test_birth(self):
        for row in self.report['seeds'].values():
            for entry in row['birth'].values():
                self.assertEqual(entry['max_abs_logit_diff'],0)
                self.assertEqual(entry['delta_loss'],0)
                self.assertGreater(entry['step1_in_min'],0)

    def test_causal(self):
        for row in self.report['seeds'].values():
            self.assertEqual(row['causal'],dict.fromkeys(ARMS,0))

    def test_diagonal(self):
        a,b = torch.rand(2,77,9).double(),torch.randn(2,77,9).double()
        state = torch.zeros_like(a[:,0])
        truth = []
        for i in range(77):
            state = a[:,i]*state+b[:,i]
            truth.append(state)
        torch.testing.assert_close(diagonal_scan(a,b),torch.stack(truth,1),rtol=0,atol=1e-13)

    def test_sliding_boundary(self):
        n = 67
        q,k,v = torch.randn(3,2,3,n,16,dtype=torch.float64)
        i = torch.arange(n)
        distance = i[:,None]-i
        expected = F.scaled_dot_product_attention(q,k,v,attn_mask=(distance>=0)&(distance<32))
        torch.testing.assert_close(sliding(q,k,v),expected,rtol=0,atol=1e-12)

    def test_metric_inverse_and_ablation(self):
        a,w = gauge(torch.randn(64,64,dtype=torch.float64))
        torch.testing.assert_close(w @ w.mT,torch.linalg.inv(a),rtol=0,atol=1e-13)
        x = torch.randint(256,(1,64))
        pure,off = ByteLM(PURE),ByteLM(UNCAL)
        off.load_state_dict(pure.state_dict())
        self.assertGreater((pure(x)-off(x)).abs().max().item(),1e-5)
        for block in pure.blocks:
            block.banks[0].calibrated = False
        self.assertTrue(torch.equal(pure(x),off(x)))

    def test_parameter_and_gradient_parity(self):
        table = architecture_table()
        self.assertEqual({t['parameters'] for t in table.values()},{139584})
        x = torch.randint(256,(2,64))
        for arm in ARMS:
            m = ByteLM(arm)
            m(x).square().mean().backward()
            for name,p in m.named_parameters():
                self.assertIsNotNone(p.grad,name)
                self.assertGreater(p.grad.norm().item(),0,name)
            for entry in table[arm]['lengths'].values():
                self.assertEqual(entry['modeled_forward_flops'],sum(entry['components'].values()))

    def test_held_calibration(self):
        x = torch.randint(256,(2,64))
        y = x.clone()
        y[:,32:] = 0
        for arm in ARMS:
            m = ByteLM(arm).eval()
            out = m(x)
            m.quantize(torch.randint(256,(2,64)))
            quant = m(x)
            self.assertFalse(torch.equal(out,quant))
            self.assertTrue(torch.equal(quant[:,:32],m(y)[:,:32]))

    def test_growth_rates(self):
        for p in POLICIES[:3]:
            m = ByteLM(PURE,8)
            opt = optimizer(m)
            old = list(m.parameters())
            shock = expand(m,opt,p,torch.randint(256,(2,129)))
            self.assertEqual(shock,dict(delta_loss=0,max_abs_logit_diff=0))
            rates(opt,p,0.5,True)
            expected = {'differential':[0.35*PEAK, PEAK],'naive_freeze':[0.,PEAK],
                        'single_cosine':[PEAK/2,PEAK/2]}[p]
            self.assertEqual([g['lr'] for g in opt.param_groups],expected)
            self.assertTrue(all(q.requires_grad == (p != 'naive_freeze') for q in old))


class DataAndEvidence(unittest.TestCase):
    def test_corpus(self):
        train,val,proof = corpus()
        self.assertEqual(train.shape,(84778,129))
        self.assertEqual(val.shape,(60,2049))
        self.assertEqual(proof['excluded'],62)
        self.assertEqual(proof['train_windows_sha256'],
                         '2981e8f4f93244d532dd5f2f076822d4319d9815a8992713b68742952d42d647')
        self.assertEqual(proof['validation_windows_sha256'],
                         '7c508c189ad5912add44132c82a71d6260829cb5ab1f3082a0972784f0b4f2a7')

    def test_q8_and_queries(self):
        for a in range(8):
            for b in range(8):
                for c in range(8):
                    self.assertEqual(multiply(multiply(a,b),c),multiply(a,multiply(b,c)))
        for stress in (True,False):
            x,y,z,random = recall(1,128,512,stress)
            self.assertFalse(torch.equal(y,random))
            self.assertFalse(torch.equal(x,z))
            self.assertTrue(torch.equal(x[:,16:],z[:,16:]))
            for row,targets in zip(x.tolist(),y.tolist()):
                def key(pair):
                    a,b = pair
                    if stress:
                        self.assertNotEqual(multiply(a-40,b-40),multiply(b-40,a-40))
                        return multiply(a-40,b-40)
                    return a
                bindings = {key(row[j+1:j+3]):row[j+3]-64 for j in range(0,16,4)}
                self.assertEqual(len(bindings),4)
                self.assertEqual([bindings[key(row[j+1:j+3])] for j in range(-16,0,4)],targets)

    def test_unseen_semantic_tables(self):
        for seed in SEEDS:
            x,_ = recall_batches(seed,STEPS_B,16)
            seen = set(table_ids(x.flatten(0,1)))
            for tensors,proof in recall_holdout(x,seed,EVAL,EPISODES).values():
                keys = list(table_ids(tensors[0]))
                self.assertEqual(len(set(keys)),EPISODES)
                self.assertTrue(seen.isdisjoint(keys))
                self.assertEqual(digest(b''.join(keys)),proof['table_sha256'])
                seen.update(keys)

    def test_atomic_and_seal_rejection(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d)/'out.json'
            atomic(path,dict(stage2_pass=False))
            with self.assertRaises(ValueError):
                atomic(path,dict(bad=float('nan')))
            self.assertFalse(json.loads(path.read_text())['stage2_pass'])
            self.assertEqual(list(Path(d).iterdir()),[path])
            for name in FILES:
                (Path(d)/name).write_bytes(b'abc')
            (Path(d)/'PREREG_SHA256SUMS').write_text(''.join(f"{digest(b'abc')}  {f}\n" for f in FILES))
            seal(Path(d))
            (Path(d)/FILES[1]).write_bytes(b'abd')
            with self.assertRaises(ValueError):
                seal(Path(d))

    def test_meter(self):
        samples = [(i/10,20+2*i,1234) for i in range(11)]
        report = energy(samples,0.,1.,60)
        self.assertEqual(report['energy_tok_per_j'],2.)
        self.assertEqual(report['energy_j_per_tok'],0.5)
        self.assertAlmostEqual(report['nvml_avg_power_w'],30.)
        with self.assertRaises(ValueError):
            energy(samples[:2],0.,1.,1)
        with self.assertRaises(ValueError):
            energy(samples[:3]+samples[-3:],0.,1.,1)


def fixture():
    # Construct explicit synthetic numbers in memory. No hardware or receipt writes.
    samples = [(i/10,40.,1024) for i in range(21)]
    d = dict(A={},B={},C={},gpu=DEVICES[-1], architectures=architecture_table(),
             resources=dict(raw_s_w_bytes=samples,exit_allocated_bytes=0,suite_wall_s=400.,
                            peak_allocated_bytes=16,peak_reserved_bytes=32,peak_sampled_board_bytes=1024),
             oracle=dict(rational_triples=216,seeds={}))
    for seed in map(str,SEEDS):
        d['A'][seed],d['B'][seed],d['C'][seed] = {},{},{}
        d['oracle']['seeds'][seed] = dict(causal=dict.fromkeys(ARMS,0),metric_max_abs=0.,
            scan={str(n):dict(max_abs_err=0.,gram_frobenius=0.) for n in (16,64,256,1024)},
            birth={arm:dict(delta_loss=0.,max_abs_logit_diff=0.,step0_in_max=0.,outgoing_max_abs=0.,
                            step1_in_min=1.,step0_out_min=1.,incoming_min_norm=1.) for arm in (PURE,HYBRID)})
        for arm in ARMS:
            speed = {}
            for n in SPEED:
                loops = 8 if arm==PURE else 4
                tokens = loops*4*n
                speed[str(n)] = dict(**energy(samples,0.,2.,tokens),forwards=loops,
                                     tok_s=tokens/2,peak_allocated_bytes=16)
            score = dict.fromkeys(map(str,EVAL),3. if arm==PURE else 4.)
            d['A'][seed][arm] = dict(speed=speed,train=dict(steps=STEPS_A),validation_bytes=61440,
                                      bpb=score,w8a8_bpb=score,delta_bpb=dict.fromkeys(score,0.))
            hits = dict(correct=256 if arm==PURE else 64,scrambled_input=60,random_label=25)
            total = EPISODES*4
            scores = {kind:{n:dict(hits=hits,queries=total,**{k:h/total for k,h in hits.items()})
                            for n in score} for kind in ('mqar','q8')}
            d['B'][seed][arm] = dict(scores=scores,train=dict(steps=STEPS_B))
        for p in POLICIES:
            d['C'][seed][p] = dict(validation_bpb=2. if p==POLICIES[0] else 3., train=dict(steps=5),
                final_parameters=139584,elapsed_s=WALL,birth_time_s=WALL*.4,budget_s=WALL,
                shock=None if p==POLICIES[-1] else dict(delta_loss=0.,max_abs_logit_diff=0.),
                phases=[dict(steps=2,last_step_s=3.),dict(steps=3,last_step_s=8.99)])
    return d


class Decisions(unittest.TestCase):
    def test_kg_thresholds_and_ties(self):
        d = fixture()
        compare(d,True)
        self.assertTrue(d['stage2_pass'])
        s = str(SEEDS[0])
        d['C'][s]['differential']['shock']['delta_loss'] = 1e-5
        d['A'][s][PURE]['speed']['2048'] = d['A'][s][ROPE]['speed']['2048']
        d['A'][s][PURE]['bpb']['512'] = 4.
        d['B'][s][PURE]['scores']['q8']['512'] = d['B'][s][DIAG]['scores']['q8']['512']
        compare(d,True)
        self.assertFalse(d['stage2_pass'])
        self.assertEqual(set(d['gates'].values()),{'KILL'})

    def test_separate_failures(self):
        s = str(SEEDS[-1])
        d = fixture()
        d['C'][s]['single_cosine']['validation_bpb'] = 2.
        d['C'][s]['full_scratch']['validation_bpb'] = 1.
        compare(d,True)
        self.assertEqual(d['gates']['KG-5'],'KILL')
        self.assertEqual(d['comparisons']['growth'][s]['full_scratch']['delta_bpb'],1.)
        d['B'][s][PURE]['scores']['mqar']['1024']['scrambled_input'] = 0.5
        d['B'][s][PURE]['scores']['mqar']['1024']['hits'] = dict(correct=256,scrambled_input=256,random_label=25)
        compare(d,True)
        self.assertEqual(d['gates']['KG-4'],'KILL')
        d['resources']['exit_allocated_bytes'] = 1
        with self.assertRaises(ValueError):
            compare(d,True)
        d['resources']['exit_allocated_bytes'] = 0
        del d['A'][s]
        with self.assertRaises(ValueError):
            compare(d,True)


if __name__ == '__main__':
    unittest.main(verbosity=2)
