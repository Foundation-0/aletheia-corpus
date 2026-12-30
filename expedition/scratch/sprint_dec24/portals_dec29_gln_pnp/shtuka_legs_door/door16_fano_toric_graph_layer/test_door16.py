#!/usr/bin/env python3
"""CPU-only structural and decision tests. Synthetic fixtures are not run evidence."""
import ast
import hashlib
import os
from pathlib import Path
import sys
import tempfile
import unittest

os.environ["CUDA_VISIBLE_DEVICES"] = ""
ROOT = Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
import torch
import run_door16_gpu_bench as runner
from door16_engine import audit, finite, t1_probes
from door16_protocol import FULL, CASES, MEMORY_LIMIT, SEEDS, assess, paired
from door16_tasks import batch, EVAL
from fano_toric_layer import ARMS, FanoToricApexLayer, PairCell, WIDTH, Reasoner, budget


class OperatorTests(unittest.TestCase):
    def test_exact_source(self):
        nodes = list(ast.walk(ast.parse((ROOT/runner.VERIFIER).read_text())))
        self.assertFalse(any(isinstance(x,ast.Assert) or
                             (isinstance(x,ast.Constant) and isinstance(x.value,(float,complex))) or
                             (isinstance(x,ast.Name) and x.id == "float") or
                             (isinstance(x,ast.BinOp) and isinstance(x.op,ast.Div)
                              and isinstance(x.left,ast.Constant) and isinstance(x.right,ast.Constant))
                             for x in nodes))

    def test_full_audit(self):
        self.assertEqual(len(audit("cpu",FULL)),18)
        self.assertFalse(torch.cuda.is_initialized())

    def test_cross_gradient_and_cost(self):
        torch.random.default_generator.manual_seed(1)
        core = FanoToricApexLayer()
        pair = tuple(torch.randn(2,14,dtype=torch.double,requires_grad=True) for _ in range(2))
        self.assertTrue(torch.autograd.gradcheck(core.cross,pair))
        self.assertEqual(sum(p.numel() for p in core.parameters()),0)
        with self.assertRaises(ValueError):
            core.cross(torch.ones(13),torch.ones(13))
        with self.assertRaises(RuntimeError):
            finite(torch.tensor([float("nan")]),"test")
        # Count actual calls to dense operators per example via hooks. MHA
        # itself is a fused module, all four matrices see both tokens.
        for arm in ARMS:
            cell = PairCell(arm,SEEDS[0])
            macs = []
            def meter(module,inputs,output):
                x = inputs[0]
                if isinstance(module,torch.nn.MultiheadAttention):
                    macs.append(4*x.numel()*WIDTH)
                else:
                    macs.append(x.numel()*module.out_features)
            for module in cell.modules():
                if isinstance(module,(torch.nn.Linear,torch.nn.MultiheadAttention)):
                    module.register_forward_hook(meter)
            cell(torch.ones(1,WIDTH),torch.randn(1,WIDTH))
            self.assertEqual(sum(macs),14*WIDTH*WIDTH)
            for task in EVAL:
                m = Reasoner(task,arm,SEEDS[0])
                self.assertEqual(sum(p.numel() for p in m.parameters()),budget(task,arm,12,True)["params"])

    def test_only_intended_ablation(self):
        for seed in SEEDS:
            states = []
            for arm in ("F","C","D"):
                torch.random.default_generator.manual_seed(seed)
                model = Reasoner("T2",arm,seed)
                states.append(dict(model.named_parameters()))
            for name,param in states[0].items():
                for alt in states[1:]:
                    self.assertTrue(torch.equal(param,alt[name]))

    def test_balanced_and_scrambled(self):
        for task,lengths in EVAL.items():
            for length in lengths:
                x,e,y,p = batch(task,FULL["test"],length,719+length,True)
                self.assertFalse(bool((p == torch.arange(p.size(1))).any()))
                if task == "T1":
                    self.assertEqual(t1_probes(x,e,y)["core_hits"],[384]*4)
                    y[0] = 1-y[0]
                    with self.assertRaises(RuntimeError):
                        t1_probes(x,e,y)

    def test_seal_rejection(self):
        with tempfile.TemporaryDirectory(dir=ROOT) as name:
            try:
                runner.ROOT = Path(name)
                (runner.ROOT/"probe").write_bytes(b"a")
                (runner.ROOT/"seal").write_text(hashlib.sha256(b"a").hexdigest()+"  probe\n")
                runner.manifest("seal",{"probe"},True)
                (runner.ROOT/"probe").write_bytes(b"b")
                with self.assertRaises(RuntimeError):
                    runner.manifest("seal",{"probe"},True)
                with self.assertRaises(ValueError):
                    runner.write_receipt(runner.ROOT/"json",dict(v=float("nan")))
            finally:
                runner.ROOT = ROOT


class DecisionTests(unittest.TestCase):
    def setUp(self):
        n = FULL["test"]
        self.rows = []
        self.times = []
        for seed in SEEDS:
            for arm in ARMS:
                for case in CASES:
                    chance = n//{"T1":2,"T2":24,"T3":4}[case[:2]]
                    self.rows.append(dict(arm=arm,case=case,seed=seed,scrambled=[chance]*4,
                                          gram_hits=[n//2]*4,core_hits=[n]*4,
                                          hits=[n if arm == "F" else n//2]*4))
                for task in EVAL:
                    self.times.append(dict(arm=arm,task=task,seed=seed,ms_per_step=1))
        self.mock = dict(board="NVIDIA GeForce RTX 3080",nvml_samples=50,exit_allocated_bytes=0,
                         nvml_avg_power_w=10,energy_j_per_tok=1,energy_wh_run=1,
                         peak_allocated_bytes=100,peak_reserved_bytes=200,nvml_board_peak_bytes=300)

    def decision(self):
        return assess(self.rows,self.times,False,self.mock)

    def test_sign_test(self):
        self.assertFalse(paired([8]*3,384)["significant"])
        self.assertFalse(paired([7]*8,384)["significant"])
        self.assertFalse(paired([8]*7+[0],384)["significant"])
        self.assertTrue(paired([8]*8,384)["significant"])

    def test_grid_and_hardware(self):
        self.assertTrue(self.decision()["stage1_pass"])
        self.mock["peak_reserved_bytes"] = MEMORY_LIMIT
        self.assertFalse(self.decision()["stage1_pass"])
        self.mock["exit_allocated_bytes"] = 1
        with self.assertRaises(RuntimeError):
            self.decision()
        self.mock["exit_allocated_bytes"] = 0
        self.mock["nvml_samples"] = 0
        with self.assertRaises(RuntimeError):
            self.decision()
        self.rows.pop()
        with self.assertRaisesRegex(RuntimeError,"incomplete accuracy grid"):
            self.decision()

    def test_weakest_view_speed_and_null(self):
        self.rows[0]["hits"][3] = 350
        self.assertEqual(self.decision()["gates"]["KG-2"],"KILL")
        for row in self.rows:
            if row["case"] == "T2/32" and row["arm"] == "C":
                row["scrambled"] = [200]*4
        for item in self.times:
            if item["arm"] == "F" and item["task"] == "T3":
                item["ms_per_step"] = 1.11
        gates = self.decision()["gates"]
        self.assertEqual((gates["KG-3"],gates["KG-5"]),("KILL","KILL"))

    def test_random_tie(self):
        for row in self.rows:
            if row["arm"] == "C" and row["case"] == "T3/32":
                row["hits"] = [FULL["test"]]*4
        self.assertEqual(self.decision()["gates"]["KG-4"],"FANO_SPECIFICITY_FALSIFIED")
        self.assertFalse(self.decision()["stage1_pass"])


if __name__ == "__main__":
    torch.set_num_threads(1)
    unittest.main(verbosity=2)
