"""Unit tests & R5 must-fail controls for S239 Atlas + Erdos #142 SA-1."""

import sys

sys.dont_write_bytecode = True

import json
import os
import tempfile
import unittest
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)

from oracle_s239_independent import (
    oracle_biconnectivity,
    oracle_retraction_check,
    oracle_verify_sa1_dual,
)
from s239_atlas_sa_core import (
    exact_r3_exhaustive,
    normalize_atlas_graph,
    propagate_retractions,
    resolve_alias_canonical,
    tarjan_biconnectivity,
    verify_3ap_free_subset,
    verify_sa1_dual_certificate,
)
from verify_s239_f0_atlas_sa import ast_audit_exact_q


class TestS239AtlasAndSA1(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with open(os.path.join(HERE, "sa1_dual_certs.json"), "r", encoding="utf-8") as f:
            cls.certs = json.load(f)
        with open(os.path.join(HERE, "f0_atlas_slice.json"), "r", encoding="utf-8") as f:
            cls.f0_slice = json.load(f)

    def test_alias_normalization_and_idempotence(self):
        alias_map = {"a1": "a", "a2": "a1", "b1": "b", "c": "c"}
        self.assertEqual(resolve_alias_canonical("a2", alias_map), "a")
        self.assertEqual(resolve_alias_canonical("a", alias_map), "a")
        self.assertEqual(resolve_alias_canonical("c", alias_map), "c")
        norm = normalize_atlas_graph(
            ["a2", "a1", "a", "b1", "b", "c"],
            [["a2", "b1"], ["a1", "b"], ["b", "c"], ["c", "a"], ["a", "a1"]],
            alias_map,
        )
        self.assertEqual(norm["nodes"], ["a", "b", "c"])
        self.assertEqual(norm["edges"], [("a", "b"), ("a", "c"), ("b", "c")])
        self.assertEqual(norm["raw_edge_count"], 5)
        self.assertEqual(norm["dedup_edge_count"], 3)

    def test_tarjan_vs_oracle_biconnected_and_bridges(self):
        # Triangle (biconnected)
        nodes = ["a", "b", "c"]
        edges = [("a", "b"), ("b", "c"), ("a", "c")]
        t_res = tarjan_biconnectivity(nodes, edges)
        o_res = oracle_biconnectivity(nodes, edges)
        self.assertTrue(t_res["is_biconnected"])
        self.assertEqual(t_res["bridges"], o_res["bridges"])
        self.assertEqual(t_res["articulation_points"], o_res["articulation_points"])
        self.assertEqual(t_res["components"], 1)
        self.assertEqual(t_res["bcc_count"], 1)

        # Bridge graph: (a,b)-(b,c)-(c,d)-(d,b) -> (a,b) is bridge, b is AP
        nodes2 = ["a", "b", "c", "d"]
        edges2 = [("a", "b"), ("b", "c"), ("c", "d"), ("b", "d")]
        t2 = tarjan_biconnectivity(nodes2, edges2)
        o2 = oracle_biconnectivity(nodes2, edges2)
        self.assertFalse(t2["is_biconnected"])
        self.assertEqual(t2["bridges"], [("a", "b")])
        self.assertEqual(t2["articulation_points"], ["b"])
        self.assertEqual(t2["bridges"], o2["bridges"])
        self.assertEqual(t2["articulation_points"], o2["articulation_points"])
        self.assertEqual(t2["bcc_count"], 2)

        # Disconnected with isolated vertex
        t3 = tarjan_biconnectivity(["a", "b", "c"], [("a", "b")])
        o3 = oracle_biconnectivity(["a", "b", "c"], [("a", "b")])
        self.assertEqual(t3["components"], 2)
        self.assertEqual(t3["components"], o3["components"])
        self.assertEqual(t3["bridges"], o3["bridges"])
        self.assertFalse(t3["is_connected"])

        # Bowtie: two triangles sharing "c" (no bridges, but articulation point "c")
        bowtie_nodes = ["a", "b", "c", "d", "e"]
        bowtie_edges = [("a", "b"), ("b", "c"), ("a", "c"), ("c", "d"), ("d", "e"), ("c", "e")]
        tb = tarjan_biconnectivity(bowtie_nodes, bowtie_edges)
        ob = oracle_biconnectivity(bowtie_nodes, bowtie_edges)
        self.assertEqual(tb["bridges"], [])
        self.assertEqual(tb["articulation_points"], ["c"])
        self.assertEqual(tb["articulation_points"], ob["articulation_points"])
        self.assertFalse(tb["is_biconnected"])

    def test_f0_atlas_slice_parity(self):
        nodes = [n["id"] for n in self.f0_slice["nodes"]]
        raw_edges = self.f0_slice["edges"]
        norm = normalize_atlas_graph(nodes, raw_edges, {})
        t_res = tarjan_biconnectivity(norm["nodes"], norm["edges"])
        o_res = oracle_biconnectivity(norm["nodes"], norm["edges"])
        self.assertEqual(t_res["components"], o_res["components"])
        self.assertEqual(t_res["bridges"], o_res["bridges"])
        self.assertEqual(t_res["articulation_points"], o_res["articulation_points"])
        self.assertEqual(t_res["is_biconnected"], o_res["is_biconnected"])

    def test_retraction_propagation_parity(self):
        status_map = {
            "root_bad": "RETRACTED",
            "root_q": "QUARANTINED",
            "root_ok": "PROVED",
            "mid": "PROVED",
            "leaf": "PROVED",
            "clean_leaf": "PARTIAL",
        }
        deps_map = {
            "root_bad": [],
            "root_q": [],
            "root_ok": [],
            "mid": ["root_bad"],
            "leaf": ["mid", "root_ok"],
            "clean_leaf": ["root_ok"],
        }
        res = propagate_retractions(status_map, deps_map)
        ores = oracle_retraction_check(status_map, deps_map)
        self.assertEqual(res["effective_status"], ores)
        self.assertEqual(res["effective_status"]["leaf"], "COMPROMISED")
        self.assertEqual(res["effective_status"]["root_q"], "COMPROMISED")
        self.assertEqual(res["effective_status"]["clean_leaf"], "PARTIAL")
        self.assertEqual(res["compromised_roots"]["leaf"], ["root_bad"])
        # Idempotence: re-feeding effective_status into propagate_retractions must succeed
        res_idem = propagate_retractions(res["effective_status"], deps_map)
        self.assertEqual(res_idem["effective_status"], res["effective_status"])

        # Exercise real f0_slice retraction propagation
        f0_status = {n["id"]: n["status"] for n in self.f0_slice["nodes"]}
        f0_deps = {n["id"]: [] for n in self.f0_slice["nodes"]}
        for u, v in self.f0_slice["edges"]:
            if u != v:
                f0_deps[v].append(u)
        f0_clean = propagate_retractions(f0_status, f0_deps)
        self.assertEqual(f0_clean["effective_status"], oracle_retraction_check(f0_status, f0_deps))
        f0_sim = dict(f0_status)
        f0_sim["portal:P001"] = "RETRACTED"
        f0_ret = propagate_retractions(f0_sim, f0_deps)
        self.assertEqual(f0_ret["effective_status"], oracle_retraction_check(f0_sim, f0_deps))
        self.assertEqual(f0_ret["effective_status"]["portal:P001"], "COMPROMISED")

    def test_exact_r3_and_3ap_free(self):
        expected_r3 = {1: 1, 2: 2, 3: 2, 4: 3, 5: 4, 6: 4, 7: 4, 8: 4, 9: 5, 10: 5, 11: 6}
        for n_val, exp in expected_r3.items():
            val, subset = exact_r3_exhaustive(n_val)
            self.assertEqual(val, exp)
            self.assertEqual(verify_3ap_free_subset(n_val, subset), exp)

    def test_sa1_dual_certificates_exact_q_and_oracle(self):
        for n_str, cert in self.certs.items():
            n_val = int(n_str)
            res = verify_sa1_dual_certificate(n_val, cert)
            o_obj = oracle_verify_sa1_dual(n_val, cert)
            self.assertEqual(res["dual_obj"], o_obj)
            if n_val == 10:
                self.assertEqual(res["dual_obj"], Fraction(166, 29))
                self.assertFalse(res["le_4n_7"])
            else:
                self.assertEqual(res["dual_obj"], Fraction(4 * n_val, 7))
                self.assertEqual(res["slack_to_4n_7"], Fraction(0))
                self.assertTrue(res["le_4n_7"])

    def test_sa1_all_constraint_kinds_exercised(self):
        # Minimal N=3 certificate exercising y_le_xi, y_le_xj, McCormick, ap
        cert = [
            [["ap", 0, 1, 2], [1, 1]],
        ]
        res = verify_sa1_dual_certificate(3, cert)
        self.assertEqual(res["dual_obj"], Fraction(2, 1))
        self.assertEqual(oracle_verify_sa1_dual(3, cert), Fraction(2, 1))

        # Certificate with 0-numerator entry skipped cleanly + y_le_xi + y_le_xj + McCormick
        cert2 = [
            [["ap", 0, 1, 2], [0, 1]],
            [["y_le_xi", 0, 1], [1, 2]],
            [["y_le_xj", 0, 1], [1, 2]],
            [["McCormick", 0, 1], [1, 1]],
            [["ap", 0, 1, 2], [1, 1]],
        ]
        res2 = verify_sa1_dual_certificate(3, cert2)
        self.assertEqual(res2["dual_obj"], Fraction(3, 1))
        self.assertEqual(res2["nonzero_multipliers"], 4)
        self.assertEqual(oracle_verify_sa1_dual(3, cert2), Fraction(3, 1))

        # Synthetic certificate exercising sa_xk and sa_1mxk
        cert3 = [
            [["sa_xk", 0, 0, 1, 2], [1, 1]],
            [["sa_1mxk", 0, 0, 1, 2], [1, 1]],
            [["ap", 0, 1, 2], [1, 1]],
        ]
        res3 = verify_sa1_dual_certificate(3, cert3)
        self.assertEqual(res3["dual_obj"], Fraction(4, 1))
        self.assertEqual(res3["nonzero_multipliers"], 3)
        self.assertEqual(oracle_verify_sa1_dual(3, cert3), Fraction(4, 1))

    def test_r5_must_fail_controls(self):
        # >= 30 domain-valid R5 must-fail controls
        with self.assertRaises(ValueError):
            resolve_alias_canonical("", {})
        with self.assertRaises(ValueError):
            resolve_alias_canonical(123, {})
        with self.assertRaises(ValueError):
            resolve_alias_canonical("a", {"a": ""})
        with self.assertRaises(ValueError):
            resolve_alias_canonical("a", {"a": 123})
        with self.assertRaises(ValueError):
            resolve_alias_canonical("a", {"a": "b", "b": "a"})
        with self.assertRaises(ValueError):
            resolve_alias_canonical("a", {"a": "b", "b": "c", "c": "a"})
        with self.assertRaises(ValueError):
            verify_sa1_dual_certificate(4, [[["ap", 0, 1, 3], [0, 1]]])
        with self.assertRaisesRegex(ValueError, "INVALID_TAG"):
            verify_sa1_dual_certificate(3, [[[], [1, 1]]])
        with self.assertRaisesRegex(ValueError, "INVALID_TAG"):
            verify_sa1_dual_certificate(3, [[123, [1, 1]]])
        with self.assertRaisesRegex(ValueError, "INVALID_TAG_ARITY"):
            verify_sa1_dual_certificate(3, [[["ap", 0, 1], [1, 1]]])
        with self.assertRaisesRegex(ValueError, "INVALID_TAG_ARITY"):
            verify_sa1_dual_certificate(3, [[["y_le_xi", 0, 1, 2], [1, 1]]])
        with self.assertRaisesRegex(ValueError, "INVALID_TAG_ARITY"):
            verify_sa1_dual_certificate(3, [[["sa_xk", 0, 0, 1], [1, 1]]])
        with self.assertRaisesRegex(ValueError, "UNKNOWN_CONSTRAINT_KIND"):
            verify_sa1_dual_certificate(3, [[["bogus", 0, 1, 2], [1, 1]]])
        with self.assertRaises(ValueError):
            oracle_verify_sa1_dual(4, [[["ap", 0, 1, 3], [0, 1]]])
        with self.assertRaises(ValueError):
            oracle_verify_sa1_dual(3, [[["ap", 0, 1], [1, 1]]])
        with self.assertRaises(ValueError):
            normalize_atlas_graph([], [], {})
        with self.assertRaises(ValueError):
            normalize_atlas_graph(["a", "b"], [["a", "b", "c"]], {})
        with self.assertRaises(ValueError):
            normalize_atlas_graph(["a", "b"], ["ab"], {})
        with self.assertRaises(ValueError):
            normalize_atlas_graph(["a", "b"], [["a", "z"]], {})
        with self.assertRaises(ValueError):
            tarjan_biconnectivity([], [])
        with self.assertRaises(ValueError):
            tarjan_biconnectivity(["a", "b"], [("a", "missing")])
        with self.assertRaises(ValueError):
            propagate_retractions({"a": "BOGUS"}, {})
        with self.assertRaises(ValueError):
            propagate_retractions({"a": "PROVED"}, {"missing": []})
        with self.assertRaises(ValueError):
            propagate_retractions({"a": "PROVED"}, {"a": ["missing"]})
        with self.assertRaises(TypeError):
            verify_3ap_free_subset(5, [1.0])
        with self.assertRaises(TypeError):
            verify_3ap_free_subset(5, [True])
        with self.assertRaises(TypeError):
            verify_3ap_free_subset(True, [0])
        with self.assertRaises(ValueError):
            verify_3ap_free_subset(0, [])
        with self.assertRaises(ValueError):
            verify_3ap_free_subset(5, [0, 0])
        with self.assertRaises(ValueError):
            verify_3ap_free_subset(5, [-1])
        with self.assertRaises(ValueError):
            verify_3ap_free_subset(5, [5])
        with self.assertRaises(ValueError):
            verify_3ap_free_subset(5, [0, 2, 4])
        with self.assertRaises(ValueError):
            exact_r3_exhaustive(0)
        with self.assertRaises(ValueError):
            exact_r3_exhaustive(21)
        with self.assertRaisesRegex(ValueError, "N must be >= 3"):
            verify_sa1_dual_certificate(2, [[["ap", 0, 1, 2], [1, 1]]])
        with self.assertRaisesRegex(ValueError, "EMPTY_DUAL_CERTIFICATE"):
            verify_sa1_dual_certificate(3, [])
        with self.assertRaises(ValueError):
            verify_sa1_dual_certificate(3, [[["ap", 0, 1, 2]]])
        with self.assertRaises(ValueError):
            verify_sa1_dual_certificate(3, [[["ap", 0, 1, 2], [1]]])
        with self.assertRaisesRegex(ValueError, "NEGATIVE_DUAL_MULTIPLIER"):
            verify_sa1_dual_certificate(3, [[["ap", 0, 1, 2], [-1, 7]]])
        with self.assertRaises(ValueError):
            verify_sa1_dual_certificate(3, [[["ap", 0, 1, 2], [1, 0]]])
        with self.assertRaises(TypeError):
            verify_sa1_dual_certificate(3, [[["ap", 0, 1, 2], [1.0, 7]]])
        with self.assertRaisesRegex(ValueError, "INVALID_3AP"):
            verify_sa1_dual_certificate(4, [[["ap", 0, 1, 3], [1, 1]]])
        with self.assertRaises(ValueError):
            verify_sa1_dual_certificate(3, [[["y_le_xi", 2, 1], [1, 1]]])
        with self.assertRaises(ValueError):
            verify_sa1_dual_certificate(3, [[["y_le_xj", 2, 1], [1, 1]]])
        with self.assertRaises(ValueError):
            verify_sa1_dual_certificate(3, [[["McCormick", 2, 1], [1, 1]]])
        with self.assertRaises(ValueError):
            verify_sa1_dual_certificate(4, [[["sa_xk", 5, 0, 1, 2], [1, 1]]])
        with self.assertRaises(ValueError):
            verify_sa1_dual_certificate(4, [[["sa_1mxk", 5, 0, 1, 2], [1, 1]]])
        with self.assertRaises(ValueError):
            verify_sa1_dual_certificate(4, [[["ap", 0, 1, 2], [1, 1]]])
        with self.assertRaises(ValueError):
            verify_sa1_dual_certificate(
                3, [[["ap", 0, 1, 2], [1, 1]], [["McCormick", 0, 1], [1, 1]]]
            )
        # N=11 certificate with objective > 44/7 must fail
        with self.assertRaises(ValueError):
            over_cert = [[["ap", i, i + 1, i + 2], [1, 1]] for i in range(9)] + [
                [["ap", 8, 9, 10], [1, 1]]
            ]
            verify_sa1_dual_certificate(11, over_cert)

        # Exact-Q AST audit R5 must-fail controls for ast.Pow (** / **=) and ast.Div (/ / /=)
        with tempfile.TemporaryDirectory() as tmp:
            for idx, snippet in enumerate(
                [
                    "def f(x):\n    return 2 ** -1\n",
                    "def f(x):\n    x **= -1\n    return x\n",
                    "def f(x):\n    return x / 2\n",
                    "def f(x):\n    x /= 2\n    return x\n",
                ]
            ):
                p = os.path.join(tmp, f"bad_{idx}.py")
                with open(p, "w", encoding="utf-8") as f:
                    f.write(snippet)
                violations = ast_audit_exact_q(p)
                self.assertTrue(len(violations) >= 1, f"Expected AST violation for {snippet!r}")


if __name__ == "__main__":
    unittest.main()
