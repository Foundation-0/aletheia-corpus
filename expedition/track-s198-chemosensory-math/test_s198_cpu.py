#!/usr/bin/env python3
"""CPU-only unit, exact-oracle, R5-tamper, and 3x -I parity test suite for Track S198."""
from __future__ import annotations

from fractions import Fraction
import json
import math
from pathlib import Path
import random
import shutil
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import s198_chemosensory_probe as probe


class TestS198ChemosensoryMath(unittest.TestCase):
    """Exact pure-Python, R5 adversarial, and verdict integrity tests."""

    def test_smiles_parser_exact_and_r5_rejections(self) -> None:
        cases = [
            ("c1ccccc1", 6, 6, 1, 1, 27),
            ("c1ccc2ccccc2c1", 10, 11, 1, 2, 109),
            ("CCO", 3, 2, 1, 0, 4),
            ("CC(=O)Oc1ccccc1C(=O)O", 13, 13, 1, 1, 246),
            ("Cn1cnc2c1c(=O)n(C)c(=O)n2C", 14, 15, 1, 2, 258),
            ("[NH4+].[Cl-]", 2, 0, 2, 0, 0),
            ("C%10CCCCC%10", 6, 6, 1, 1, 27),
            ("C[C@@H](O)/C=C/C", 6, 5, 1, 0, 32),
        ]
        for smi, ev, ee, ec, eb1, ew in cases:
            atoms, edges = probe.parse_smiles_graph(smi)
            ex = probe.exact_graph_invariants_int(atoms, edges)
            self.assertEqual(ex["n_v"], ev, smi)
            self.assertEqual(ex["n_e"], ee, smi)
            self.assertEqual(ex["n_comp"], ec, smi)
            self.assertEqual(ex["beta_1"], eb1, smi)
            self.assertEqual(ex["wiener"], ew, smi)

        bad_smiles = ["", "   ", "c1ccccc", "CC(=O", "C?C", "1CCC1", "[NH4+"]
        for bad in bad_smiles:
            with self.assertRaises(probe.ChemosensoryError):
                probe.parse_smiles_graph(bad)

    def test_jacobi_and_lanczos_laplacian_accuracy(self) -> None:
        # Verify Jacobi reconstruction on a 5x5 symmetric matrix
        rng = random.Random(42)
        raw = [[rng.gauss(0.0, 1.0) for _ in range(5)] for _ in range(5)]
        sym = [[0.5 * (raw[i][j] + raw[j][i]) for j in range(5)] for i in range(5)]
        evals, evecs = probe.jacobi_eigen_sym(sym)
        for i in range(5):
            for j in range(5):
                dot = sum(evecs[r][i] * evecs[r][j] for r in range(5))
                self.assertAlmostEqual(dot, 1.0 if i == j else 0.0, places=8)
                recon = sum(evals[k] * evecs[i][k] * evecs[j][k] for k in range(5))
                self.assertAlmostEqual(recon, sym[i][j], places=8)

        # Verify Lanczos (m=30 path + chords) matches exact dense Jacobi for lambda_2
        n_v = 30
        edges = [(i, i + 1, 2) for i in range(n_v - 1)] + [(0, 15, 2), (7, 22, 2)]
        lam2_lanczos, lmax_lanczos = probe.normalized_laplacian_gaps_lcc(n_v, edges)
        adj = [[] for _ in range(n_v)]
        for u, v, _ in edges:
            adj[u].append(v)
            adj[v].append(u)
        lsym = [[1.0 if i == j else 0.0 for j in range(n_v)] for i in range(n_v)]
        for i in range(n_v):
            for j in adj[i]:
                lsym[i][j] -= 1.0 / math.sqrt(len(adj[i]) * len(adj[j]))
        exact_evs, _ = probe.jacobi_eigen_sym(lsym, max_sweeps=80)
        self.assertAlmostEqual(lam2_lanczos, exact_evs[-2], places=5)
        self.assertAlmostEqual(lmax_lanczos, exact_evs[0], places=5)

    def test_synthetic_tree_vs_flat_grid_geometry(self) -> None:
        # 1. Flat 2D 4x4 Euclidean grid must achieve near-zero CAT(0) stress
        pts_grid = [(float(i), float(j)) for i in range(4) for j in range(4)]
        d_grid = [
            [math.hypot(pts_grid[a][0] - pts_grid[b][0], pts_grid[a][1] - pts_grid[b][1]) for b in range(16)]
            for a in range(16)
        ]
        st_euc = probe.fit_constant_curvature_mds(d_grid, 2, "euclidean_cat_0", steps=80)
        self.assertLess(st_euc, 1e-4)

        # 2. Regular binary tree depth=3 (15 nodes) has exact delta=0 and lower CAT(-1) stress than CAT(0) in 2D
        edges_tree = [(i, 2 * i + 1) for i in range(7)] + [(i, 2 * i + 2) for i in range(7)]
        n_t = 15
        adj_t = [[] for _ in range(n_t)]
        for u, v in edges_tree:
            adj_t[u].append(v)
            adj_t[v].append(u)
        d_tree = [[0.0] * n_t for _ in range(n_t)]
        for s in range(n_t):
            dist = [-1] * n_t
            dist[s] = 0
            q = [s]
            head = 0
            while head < len(q):
                u = q[head]
                head += 1
                for w in adj_t[u]:
                    if dist[w] == -1:
                        dist[w] = dist[u] + 1
                        q.append(w)
            for j in range(n_t):
                d_tree[s][j] = float(dist[j])
        g_tree = probe.gromov_and_ultrametric_stats(d_tree, random.Random(1))
        self.assertAlmostEqual(g_tree["delta_rel_max"], 0.0, places=10)
        st_tree_h = probe.fit_constant_curvature_mds(d_tree, 2, "hyperbolic_cat_minus1", steps=90, init_scale=2.0)
        st_tree_e = probe.fit_constant_curvature_mds(d_tree, 2, "euclidean_cat_0", steps=90)
        self.assertLess(st_tree_h, st_tree_e)

    def test_pure_q_gromov_and_r5_metric_axioms(self) -> None:
        # 2-adic Z/8Z ultrametric must yield exact Fraction(0)
        padic = []
        for x in range(8):
            row = []
            for y in range(8):
                if x == y:
                    row.append(Fraction(0))
                else:
                    diff = abs(x - y)
                    v2 = (diff & -diff).bit_length() - 1
                    row.append(Fraction(1, 1 << v2))
            padic.append(row)
        self.assertEqual(probe.exact_gromov_delta_rational(padic), Fraction(0))

        # C4 must yield exact Fraction(1)
        c4 = [
            [Fraction(0), Fraction(1), Fraction(2), Fraction(1)],
            [Fraction(1), Fraction(0), Fraction(1), Fraction(2)],
            [Fraction(2), Fraction(1), Fraction(0), Fraction(1)],
            [Fraction(1), Fraction(2), Fraction(1), Fraction(0)],
        ]
        self.assertEqual(probe.exact_gromov_delta_rational(c4), Fraction(1))

        # R5 must-fail controls on broken metrics
        bad_tri = [[Fraction(0), Fraction(1), Fraction(3)], [Fraction(1), Fraction(0), Fraction(1)], [Fraction(3), Fraction(1), Fraction(0)]]
        with self.assertRaises(probe.ChemosensoryError):
            probe.exact_gromov_delta_rational(bad_tri)
        bad_neg = [[Fraction(0), Fraction(-1)], [Fraction(-1), Fraction(0)]]
        with self.assertRaises(probe.ChemosensoryError):
            probe.exact_gromov_delta_rational(bad_neg)

    def test_verdict_check_and_r5_tamper_controls(self) -> None:
        track_dir = Path(__file__).resolve().parent
        verdict_path = track_dir / "STAGE1_VERDICT.json"
        res = probe.check_verdict(verdict_path)
        self.assertEqual(res["status"], "CHECK_PASS")

        with tempfile.TemporaryDirectory() as tmp:
            tdir = Path(tmp)
            for fn in ("PREREG_W22_S198_CHEMOSENSORY.json", "STAGE1_VERDICT.json", "STAGE1_REPORT.md"):
                shutil.copy2(track_dir / fn, tdir / fn)
            self.assertEqual(probe.check_verdict(tdir / "STAGE1_VERDICT.json")["status"], "CHECK_PASS")

            # Tamper 1: mutate verdict metric without updating report -> REPORT_BIJECTION_MISMATCH
            v_obj = json.loads((tdir / "STAGE1_VERDICT.json").read_text(encoding="utf-8"))
            v_tamper1 = json.loads(json.dumps(v_obj))
            v_tamper1["kg_chem_3_evolutionary_taste"]["cov_trace_ratio_bitter_over_sweet"] += 0.5
            (tdir / "STAGE1_VERDICT.json").write_text(json.dumps(v_tamper1), encoding="utf-8")
            with self.assertRaises(probe.ChemosensoryError):
                probe.check_verdict(tdir / "STAGE1_VERDICT.json")

            # Tamper 2: delete required immutable anchor key -> KeyError or ChemosensoryError
            v_tamper2 = json.loads(json.dumps(v_obj))
            del v_tamper2["immutable_anchors"]["hallem_door_commit"]
            (tdir / "STAGE1_VERDICT.json").write_text(json.dumps(v_tamper2), encoding="utf-8")
            with self.assertRaises((probe.ChemosensoryError, KeyError)):
                probe.check_verdict(tdir / "STAGE1_VERDICT.json")

            # Tamper 3: duplicate JSON key in verdict
            (tdir / "STAGE1_VERDICT.json").write_text('{"schema": "s198.stage1_verdict.v1", "schema": "bad"}', encoding="utf-8")
            with self.assertRaises(probe.ChemosensoryError):
                probe.check_verdict(tdir / "STAGE1_VERDICT.json")


if __name__ == "__main__":
    unittest.main(verbosity=2)
