#!/usr/bin/env python3
"""R5 test suite for the Crystal Lattice Research Hub (stdlib unittest).

Run under all three isolated modes (no bare asserts; unittest methods only):
    python3 -I -B test_hub_r5.py
    python3 -I -O -B test_hub_r5.py
    python3 -I -B -W error test_hub_r5.py
"""
from __future__ import annotations

import ast
import hashlib
import http.client
import json
import os
import sqlite3
import sys
import tempfile
import threading
import unittest
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(HERE))
sys.dont_write_bytecode = True

import fluid_cell_backup as fcb  # noqa: E402
import seed_wave33  # noqa: E402
import server  # noqa: E402
import spliceware_orchestrator as so  # noqa: E402

SHA = "sha256:" + "ab" * 32
MATH = {"repo_scope": "Foundation-0/continuum", "tags": "lean", "title": "t", "vector": "v"}
ML = {"repo_scope": "Moissanite-Labs/spliceware", "tags": "", "title": "t", "vector": "v"}


class TmpCase(unittest.TestCase):
    def setUp(self):
        self._td = tempfile.TemporaryDirectory()
        self.tmp = Path(self._td.name)
        self.store = so.Store(self.tmp / "synbios_hub.sqlite")

    def tearDown(self):
        self.store.close()
        for p in self.tmp.rglob("*"):
            if p.is_file():
                os.chmod(p, 0o644)
        self._td.cleanup()

    def mk(self, sid="s1", **kw):
        base = dict(title="slice", vector="V", state="READY_FOR_BLINDED_AUDIT",
                    repo_scope="Foundation-0/continuum", author_family="neon",
                    novelty=1, p_done=1, p_tot=2, c_rem=2)
        base.update(kw)
        return self.store.upsert_slice(sid, **base)


# ---------------------------------------------------------------- policy
class TestPolicy(unittest.TestCase):
    def test_grok_refused_everywhere(self):
        for name in ("grok", "grok-4", "GROK-fast"):
            with self.assertRaises(so.PolicyError) as cm:
                so.check_cli_allowed(name, MATH)
            self.assertEqual(cm.exception.code, "GROK_DISABLED")
        with self.assertRaises(so.PolicyError) as cm:
            so.check_cli_allowed("hermes", MATH, underlying_model="xai/grok-3")
        self.assertEqual(cm.exception.code, "GROK_DISABLED")

    def test_no_claude_on_ml(self):
        for sl, prompt in ((ML, ""), ({"repo_scope": "SiliconCordat/x"}, ""),
                           (MATH, "tune the LoRA adapter"), (MATH, "cuda kernel"),
                           ({"tags": "silqing-2-1"}, ""), (MATH, "RL reward model")):
            with self.assertRaises(so.PolicyError) as cm:
                so.check_cli_allowed("claude", sl, prompt)
            self.assertEqual(cm.exception.code, "HARD_NO_CLAUDE_ON_ML_OR_INFERENCE")

    def test_claude_via_wrappers_blocked_on_ml(self):
        for prof in ("commandcode", "hermes"):
            with self.assertRaises(so.PolicyError):
                so.check_cli_allowed(prof, ML, underlying_model="claude-opus")
        self.assertEqual(so.check_cli_allowed("hermes", ML, underlying_model="qwen"), "hermes:qwen")

    def test_claude_allowed_on_pure_math(self):
        self.assertEqual(so.check_cli_allowed("claude", MATH), "claude")
        self.assertIn("claude", so.eligible_families(MATH))
        self.assertNotIn("claude", so.eligible_families(ML))

    def test_unknown_profile_fail_closed(self):
        with self.assertRaises(so.PolicyError) as cm:
            so.check_cli_allowed("gpt-x", MATH)
        self.assertEqual(cm.exception.code, "UNKNOWN_CLI_PROFILE")

    def test_word_boundary_rl(self):
        self.assertFalse(so.ml_sensitive("world lattice"))
        self.assertTrue(so.ml_sensitive("offline rl run"))


# ---------------------------------------------------------------- exact-Q
class TestExactQ(unittest.TestCase):
    def test_q_refuses_float(self):
        with self.assertRaises(TypeError):
            so.q(float(1))
        with self.assertRaises(TypeError):
            so.q(True)
        with self.assertRaises(ValueError):
            so.q("0.5")
        self.assertEqual(so.q("3/4"), Fraction(3, 4))
        self.assertEqual(so.q([1, 3]), Fraction(1, 3))

    def test_triangular_sum_credit(self):
        for k in range(1, 9):
            d = so.triangular_credit(list(range(1, k + 1)))
            self.assertEqual(sum(d), 1)
            self.assertTrue(all(isinstance(x, Fraction) for x in d))
        self.assertEqual(so.triangular_credit([1, 2, 3]), [Fraction(1, 2), Fraction(1, 3), Fraction(1, 6)])
        tied = so.triangular_credit([1, 1, 3])
        self.assertEqual(tied[0], tied[1])
        self.assertEqual(sum(tied), 1)
        self.assertEqual(tied[0], Fraction(5, 12))

    def test_composite_reward_and_fuel(self):
        self.assertEqual(so.fuel_penalty(10, 100), 0)
        self.assertEqual(so.fuel_penalty(60, 100), Fraction(1, 2))
        self.assertEqual(so.fuel_penalty(95, 100), 1)
        self.assertEqual(so.fuel_penalty(100, 100), 1)
        r = so.composite_reward(Fraction(1, 2), 3, 4, True, Fraction(1, 2))
        self.assertEqual(r, Fraction(1, 4) + Fraction(3, 16) + Fraction(1, 4) - Fraction(1, 16))
        self.assertEqual(so.composite_reward(0, 0, 0, False, 0), 0)

    def test_update_priors_invariants(self):
        fams = sorted(set(so.CLI_PROFILES.values()))
        w = so.uniform_priors(fams)
        so.check_prior_invariants(w)
        lo, hi = so.prior_bounds(len(fams))
        for _ in range(60):  # monoculture pressure: muse always wins
            w = so.update_priors(w, {"muse": Fraction(1), "qwen": Fraction(-1)})
            so.check_prior_invariants(w)
        self.assertLessEqual(w["muse"], hi)
        self.assertGreaterEqual(w["qwen"], lo)
        self.assertTrue(all(v.denominator <= 4096 * 4096 for v in w.values()))

    def test_update_priors_rejects_ineligible(self):
        with self.assertRaises(so.PolicyError):
            so.update_priors({"a": Fraction(1, 2), "b": Fraction(1, 2)}, {"grok": 1})

    def test_sampling_distinct_and_replayable(self):
        w = so.uniform_priors(["a", "b", "c", "d"])
        seed = so.lineage_seed("x", "y", "z", 7)
        s1 = so.sample_k_distinct(w, 3, seed)
        self.assertEqual(s1, so.sample_k_distinct(w, 3, seed))
        self.assertEqual(len(set(s1)), 3)
        with self.assertRaises(so.PolicyError) as cm:
            so.sample_k_distinct(w, 1, seed)
        self.assertEqual(cm.exception.code, "MONOCULTURE_REJECTED")
        with self.assertRaises(so.PolicyError):
            so.sample_k_distinct(w, 5, seed)

    def test_no_float_literals_in_scoring_sources(self):
        for path in (ROOT / "tools" / "spliceware_orchestrator.py",):
            tree = ast.parse(path.read_text())
            floats = [n for n in ast.walk(tree)
                      if isinstance(n, ast.Constant) and isinstance(n.value, float)]
            self.assertEqual(floats, [])
            calls = [n for n in ast.walk(tree) if isinstance(n, ast.Call)
                     and isinstance(n.func, ast.Name) and n.func.id == "float"]
            self.assertEqual(calls, [])


# ---------------------------------------------------------------- honeybee / ants
class TestSwarm(unittest.TestCase):
    def test_waggle_ev(self):
        self.assertEqual(so.waggle_ev(1, 0, 0, 1, 0, False), 2)
        self.assertEqual(so.waggle_ev(3, 1, 3, 2, 1, False), Fraction(1, 2) * Fraction(8, 8))
        self.assertEqual(so.waggle_ev(3, 1, 3, 2, 0, True), 0)
        with self.assertRaises(ValueError):
            so.waggle_ev(4, 0, 0, 1, 0, False)

    def test_stop_signal_requires_witness(self):
        good = {"severity": "HARD_KILL", "defect_code": "COUNTEREXAMPLE_FOUND",
                "witness_sha256": SHA, "repro_cmd": "python3 -I -B x.py", "emitter_family": "qwen"}
        self.assertEqual(so.validate_stop_signal(good)["cross_inhibit_factor"], [0, 1])
        for bad in ({**good, "witness_sha256": "opinion"}, {**good, "repro_cmd": ""},
                    {**good, "severity": "MEH"}, {**good, "emitter_family": "grok"}):
            with self.assertRaises(so.PolicyError):
                so.validate_stop_signal(bad)

    def test_quorum(self):
        h = {f"H{i}": True for i in range(1, 6)}
        rv = lambda f, p=True, b=True: {"family": f, "passed": p, "blinded": b}  # noqa: E731
        self.assertTrue(so.check_quorum_crystallize(h, "neon", [rv("muse"), rv("qwen")], 0)["crystallized"])
        cases = [
            (h, [rv("muse"), rv("muse")], 0, "QUORUM_NOT_MET"),
            (h, [rv("neon"), rv("muse")], 0, "QUORUM_NOT_MET"),        # author excluded
            (h, [rv("muse"), rv("qwen", b=False)], 0, "QUORUM_NOT_MET"),  # unblinded
            (h, [rv("muse"), rv("qwen", p=False)], 0, "QUORUM_NOT_MET"),
            (h, [rv("muse"), rv("grok")], 0, "QUORUM_NOT_MET"),
            (h, [rv("muse"), rv("qwen")], 1, "OPEN_STOP_SIGNAL"),
            ({**h, "H4": False}, [rv("muse"), rv("qwen")], 0, "H1_H5_INCOMPLETE"),
        ]
        for hf, revs, stops, reason in cases:
            res = so.check_quorum_crystallize(hf, "neon", revs, stops)
            self.assertFalse(res["crystallized"])
            self.assertEqual(res["reason"], reason)

    def test_pheromones(self):
        self.assertEqual(so.evaporate(Fraction(1)), Fraction(7, 8))
        self.assertEqual(so.evaporate(so.TAU_MIN), so.TAU_MIN)
        self.assertEqual(so.evaporate(Fraction(1), quarantined=True), 0)
        self.assertEqual(so.evaporate(Fraction(0)), 0)
        self.assertEqual(so.reinforce(Fraction(0), 1, 3), Fraction(1, 2))
        self.assertEqual(so.quarantine(Fraction(1), "REPAIRABLE_DEFECT"), Fraction(1, 4))
        self.assertEqual(so.quarantine(Fraction(1), "HARD_KILL"), 0)
        t = Fraction(1)
        for _ in range(100):
            t = so.evaporate(t)
            self.assertIsInstance(t, Fraction)
        self.assertEqual(t, so.TAU_MIN)


# ---------------------------------------------------------------- store
class TestStore(TmpCase):
    def test_wal_and_chain(self):
        self.mk()
        mode = self.store.conn.execute("PRAGMA journal_mode").fetchone()[0]
        self.assertEqual(mode, "wal")
        self.assertTrue(self.store.verify_chain())
        self.store.conn.execute("UPDATE events SET body='{}' WHERE seq=1")
        self.assertFalse(self.store.verify_chain())

    def test_content_addressed_cell(self):
        a = self.mk("x")
        b = self.mk("x")
        self.assertEqual(a["cell_sha256"], b["cell_sha256"])
        c = self.mk("x", p_done=2)
        self.assertNotEqual(a["cell_sha256"], c["cell_sha256"])

    def test_lane_derivation_and_crystallization(self):
        self.mk(h_flags={f"H{i}": True for i in range(1, 6)})
        self.assertEqual(self.store.slice_view(self.store.get_slice("s1"))["lane"], "PENDING")
        self.store.add_review("s1", "muse", True, True, "0C/0H/0M", "r1")
        self.assertEqual(self.store.slice_view(self.store.get_slice("s1"))["lane"], "PENDING")
        self.store.add_review("s1", "qwen", True, True, "0C/0H/0M", "r2")
        v = self.store.slice_view(self.store.get_slice("s1"))
        self.assertEqual(v["lane"], "PROVEN")
        self.assertEqual(v["quorum"]["quorum"], "2/2")
        dig = self.store.add_stop_signal({"target_slice_id": "s1", "severity": "REPAIRABLE_DEFECT",
                                          "defect_code": "R5_SURVIVOR", "witness_sha256": SHA,
                                          "repro_cmd": "x", "emitter_family": "glm"})
        v = self.store.slice_view(self.store.get_slice("s1"))
        self.assertEqual(v["lane"], "PENDING")
        self.assertEqual(v["waggle_ev"], so.qs(so.waggle_ev(1, 1, 2, 2, 1, False)))
        self.store.resolve_stop(dig)
        self.assertEqual(self.store.slice_view(self.store.get_slice("s1"))["lane"], "PROVEN")
        self.store.add_stop_signal({"target_slice_id": "s1", "severity": "HARD_KILL",
                                    "defect_code": "COUNTEREXAMPLE_FOUND", "witness_sha256": SHA[:-2] + "cd",
                                    "repro_cmd": "x", "emitter_family": "glm"})
        v = self.store.slice_view(self.store.get_slice("s1"))
        self.assertEqual((v["lane"], v["waggle_ev"], v["tau"]), ("KILLED", "0/1", "0/1"))

    def test_self_claimed_crystallized_is_demoted(self):
        self.mk(state="QUORUM_CRYSTALLIZED")
        self.assertEqual(self.store.slice_view(self.store.get_slice("s1"))["lane"], "PENDING")

    def test_grok_review_refused(self):
        self.mk()
        with self.assertRaises(so.PolicyError):
            self.store.add_review("s1", "grok", True, True, "x", "y")

    def test_tournament_updates_priors_exactly(self):
        res = [{"family": "muse", "rank": 1, "killed": 10, "total": 10, "audit_clean": True,
                "used_sec": 10, "cap_sec": 100},
               {"family": "qwen", "rank": 2, "killed": 5, "total": 10, "audit_clean": False,
                "used_sec": 99, "cap_sec": 100}]
        w = self.store.record_tournament("lean_algebra", res)
        so.check_prior_invariants(w)
        self.assertGreater(w["muse"], w["qwen"])
        with self.assertRaises(so.PolicyError):
            self.store.record_tournament("lean_algebra", res[:1])
        rows = self.store.conn.execute("SELECT weight FROM priors").fetchall()
        self.assertTrue(all("/" in r[0] and "." not in r[0] for r in rows))

    def test_assign_kinds_and_guards(self):
        self.mk()
        self.mk("ml", repo_scope="Moissanite-Labs/spliceware")
        r = self.store.assign({"slice_id": "s1", "assignment_kind": "PI_NOTE",
                               "target": {"pi_note_markdown": "try Bernoulli"}})
        self.assertEqual(len(r["blob_sha256"]), 64)
        r = self.store.assign({"slice_id": "s1", "assignment_kind": "MITOSIS_TOURNAMENT",
                               "target": {"mitosis_k": 3}, "task_class": "r5_harden"})
        self.assertEqual(len(set(r["families"])), 3)
        r = self.store.assign({"slice_id": "ml", "assignment_kind": "MITOSIS_TOURNAMENT",
                               "target": {"mitosis_k": 8}})
        self.assertNotIn("claude", r["families"])
        bad = [
            ({"slice_id": "ml", "assignment_kind": "CLI_PEER", "target": {"cli_profile": "claude"}},
             "HARD_NO_CLAUDE_ON_ML_OR_INFERENCE"),
            ({"slice_id": "s1", "assignment_kind": "CLI_PEER", "target": {"cli_profile": "grok"}},
             "GROK_DISABLED"),
            ({"slice_id": "s1", "assignment_kind": "PI_NOTE", "target": {"pi_note_markdown": "use grok"}},
             "GROK_DISABLED"),
            ({"slice_id": "s1", "assignment_kind": "MITOSIS_TOURNAMENT", "target": {"mitosis_k": 1}},
             "MONOCULTURE_REJECTED"),
            ({"slice_id": "ml", "assignment_kind": "MITOSIS_TOURNAMENT", "target": {"mitosis_k": 9}},
             "MONOCULTURE_REJECTED"),
            ({"slice_id": "s1", "assignment_kind": "CLI_PEER", "target": {"cli_profile": "claude",
              "pi_note_markdown": "train the inference model"}}, "HARD_NO_CLAUDE_ON_ML_OR_INFERENCE"),
            ({"slice_id": "nope", "assignment_kind": "PI_NOTE"}, "UNKNOWN_SLICE"),
            ({"slice_id": "s1", "assignment_kind": "PI_NOTE", "target": {}}, "EMPTY_PI_NOTE"),
            ({"slice_id": "s1", "assignment_kind": "X"}, "BAD_ASSIGNMENT_KIND"),
            ({"slice_id": "s1", "assignment_kind": "PI_NOTE", "target": {"pi_note_markdown": "x"},
              "fuel_cap": {"max_turns": 0}}, "BAD_FUEL_CAP"),
        ]
        n_before = len(self.store.assignments("s1")) + len(self.store.assignments("ml"))
        for req, code in bad:
            with self.assertRaises(so.PolicyError) as cm:
                self.store.assign(req)
            self.assertEqual(cm.exception.code, code)
        self.assertEqual(len(self.store.assignments("s1")) + len(self.store.assignments("ml")), n_before)

    def test_seed_is_honest_and_idempotent(self):
        res = seed_wave33.seed(self.store, ROOT)
        self.assertEqual(res["total_slices"], len(seed_wave33.SLICES))
        seq = self.store.last_seq()
        again = seed_wave33.seed(self.store, ROOT)
        self.assertEqual((again["slices_written"], again["reviews_added"]), (0, 0))
        self.assertEqual(self.store.last_seq(), seq)
        views = [self.store.slice_view(s) for s in self.store.list_slices()]
        lanes = {v["slice_id"]: v["lane"] for v in views}
        self.assertNotIn("PROVEN", lanes.values())  # no receipt shows a 2-family quorum
        for sid in ("kill-s190-cellular", "kill-a6-license", "kill-v720-monic"):
            self.assertEqual(lanes[sid], "KILLED")
        self.assertEqual(lanes["strike2-s245"], "PENDING")
        self.assertEqual(lanes["strike1-s244"], "EXPLORING")


# ---------------------------------------------------------------- backup (Plane B)
class TestBackup(TmpCase):
    def test_wal_safe_snapshot_with_uncheckpointed_writes(self):
        self.mk()
        w = sqlite3.connect(str(self.store.path))
        w.execute("PRAGMA wal_autocheckpoint=0")
        w.execute("CREATE TABLE IF NOT EXISTS t(x)")
        w.executemany("INSERT INTO t VALUES (?)", [(i,) for i in range(500)])
        w.commit()
        wal = Path(str(self.store.path) + "-wal")
        self.assertTrue(wal.exists() and wal.stat().st_size > 0)
        stage = self.tmp / "stage"
        snap = fcb.snapshot_sqlite(self.store.path, stage, seq=3)
        w.close()
        self.assertEqual(snap["integrity"], "ok")
        c = sqlite3.connect(str(stage / snap["file"]))
        self.assertEqual(c.execute("SELECT COUNT(*) FROM t").fetchone()[0], 500)
        self.assertEqual(c.execute("SELECT COUNT(*) FROM slices").fetchone()[0], 1)
        c.close()
        p = stage / snap["file"]
        self.assertEqual(fcb.sha256_file(p), snap["sha256"])
        self.assertEqual(p.stat().st_mode & 0o222, 0)
        self.assertTrue(fcb.snapshot_sqlite(self.store.path, stage)["reused"])

    def test_cell_packs_deterministic_and_immutable(self):
        cell = self.tmp / "cell"
        (cell / "sub").mkdir(parents=True)
        (cell / "a.lean").write_text("theorem x : True := trivial\n")
        (cell / "sub" / "b.py").write_text("print(1)\n")
        (cell / "__pycache__").mkdir()
        (cell / "__pycache__" / "junk.pyc").write_bytes(b"x")
        stage = self.tmp / "stage"
        p1 = fcb.pack_cell(cell, stage)
        os.utime(cell / "a.lean", (1, 1))
        p2 = fcb.pack_cell(cell, stage)
        self.assertEqual(p1["sha256"], p2["sha256"])
        self.assertTrue(p2["reused"])
        out = stage / p1["file"]
        self.assertEqual(hashlib.sha256(out.read_bytes()).hexdigest(), p1["sha256"])
        self.assertTrue(fcb.verify_stage(stage)["ok"])
        os.chmod(out, 0o644)
        out.write_bytes(b"tampered")
        self.assertFalse(fcb.verify_stage(stage)["ok"])
        with self.assertRaises(RuntimeError):
            fcb.pack_cell(cell, stage)

    def test_rclone_absent_is_honest(self):
        self.mk()
        st = fcb.run_backup(self.store.path, self.tmp / "stage", remote="gdrive-crypt:x/",
                            which=lambda _n: None)
        self.assertEqual(st["backup_target"], "LOCAL_STAGE_ONLY")
        self.assertIn("rclone not installed", st["reason"])
        self.assertEqual(fcb.read_status(self.tmp / "stage")["backup_target"], "LOCAL_STAGE_ONLY")
        st = fcb.run_backup(self.store.path, self.tmp / "stage2", remote="")
        self.assertEqual(st["backup_target"], "LOCAL_STAGE_ONLY")

    def test_rclone_present_uses_immutable_copy(self):
        self.mk()
        calls = []

        class P:
            returncode = 0
            stderr = ""

        def runner(cmd, **kw):
            calls.append(cmd)
            return P()
        st = fcb.run_backup(self.store.path, self.tmp / "stage", remote="gdrive-crypt:x/",
                            runner=runner, which=lambda _n: "rclone")
        self.assertEqual(st["backup_target"], "REMOTE_SYNCED")
        self.assertEqual(calls[0][:4], ["rclone", "copy", "--immutable", "--checksum"])
        self.assertNotIn("sync", calls[0])

        class F(P):
            returncode = 5
        st = fcb.run_backup(self.store.path, self.tmp / "stage", remote="r:",
                            runner=lambda c, **k: F(), which=lambda _n: "rclone")
        self.assertEqual(st["backup_target"], "LOCAL_STAGE_ONLY")

    def test_debouncer_coalesces(self):
        hits = []
        d = fcb.Debouncer(lambda: hits.append(1) or len(hits), delay_ms=150)
        for _ in range(10):
            d.trigger()
        self.assertTrue(d.wait(5))
        self.assertEqual((len(hits), d.runs), (1, 1))


# ---------------------------------------------------------------- HTTP API
class TestHTTP(TmpCase):
    def setUp(self):
        super().setUp()
        self.mk()
        self.mk("ml", repo_scope="Moissanite-Labs/spliceware")
        self.store.close()
        self.srv, self.hub = server.make_server(self.tmp / "synbios_hub.sqlite",
                                                self.tmp / "stage", port=0)
        self.store = self.hub.store
        self.port = self.srv.server_address[1]
        self.th = threading.Thread(target=self.srv.serve_forever, daemon=True)
        self.th.start()

    def tearDown(self):
        self.srv.shutdown()
        self.srv.server_close()
        self.hub.debouncer.wait(5)
        super().tearDown()

    def req(self, method, path, body=None, headers=None):
        c = http.client.HTTPConnection("127.0.0.1", self.port, timeout=10)
        h = {"Content-Type": "application/json"} if body is not None else {}
        h.update(headers or {})
        c.request(method, path, json.dumps(body) if body is not None else None, h)
        r = c.getresponse()
        data = r.read()
        hdrs = dict(r.getheaders())
        c.close()
        try:
            return r.status, json.loads(data), hdrs
        except ValueError:
            return r.status, data, hdrs

    def test_static_and_csp(self):
        for path in ("/", "/app.js", "/style.css"):
            st, _b, h = self.req("GET", path)
            self.assertEqual(st, 200)
            self.assertIn("default-src 'none'", h["Content-Security-Policy"])
        st, _b, _h = self.req("GET", "/../server.py")
        self.assertEqual(st, 404)

    def test_state(self):
        st, b, _h = self.req("GET", "/api/state")
        self.assertEqual(st, 200)
        self.assertEqual([ln["id"] for ln in b["lanes"]], ["EXPLORING", "PENDING", "PROVEN", "KILLED"])
        self.assertTrue(b["chain_ok"])
        self.assertNotIn("grok", b["policy"]["profiles"])

    def test_priors_endpoint(self):
        st, b, _h = self.req("GET", "/api/priors?slice_id=ml&task_class=lean_algebra")
        self.assertEqual(st, 200)
        self.assertEqual(b["blocked_profiles"]["claude"], "HARD_NO_CLAUDE_ON_ML_OR_INFERENCE")
        self.assertEqual(sum((Fraction(v) for v in b["weights"].values()), Fraction(0)), 1)
        st, b, _h = self.req("GET", "/api/priors?slice_id=s1&task_class=lean_algebra")
        self.assertIn("claude", b["weights"])

    def test_assign_endpoint(self):
        st, b, _h = self.req("POST", "/api/slices/assign",
                             {"slice_id": "s1", "assignment_kind": "CLI_PEER",
                              "target": {"cli_profile": "qwen"}})
        self.assertEqual((st, b["family"]), (200, "qwen"))
        st, b, _h = self.req("POST", "/api/slices/assign",
                             {"slice_id": "ml", "assignment_kind": "CLI_PEER",
                              "target": {"cli_profile": "claude"}})
        self.assertEqual((st, b["code"]), (403, "HARD_NO_CLAUDE_ON_ML_OR_INFERENCE"))
        st, b, _h = self.req("POST", "/api/slices/assign",
                             {"slice_id": "s1", "assignment_kind": "CLI_PEER",
                              "target": {"cli_profile": "grok"}})
        self.assertEqual((st, b["code"]), (403, "GROK_DISABLED"))
        st, b, _h = self.req("POST", "/api/slices/assign",
                             {"slice_id": "s1", "assignment_kind": "MITOSIS_TOURNAMENT",
                              "target": {"mitosis_k": 1}})
        self.assertEqual((st, b["code"]), (403, "MONOCULTURE_REJECTED"))

    def test_post_guards(self):
        st, b, _h = self.req("POST", "/api/slices/assign", {"x": 1},
                             headers={"Origin": "http://evil.example"})
        self.assertEqual((st, b["code"]), (403, "BAD_ORIGIN"))
        st, b, _h = self.req("POST", "/api/slices/assign", {"x": 1},
                             headers={"Content-Type": "text/plain"})
        self.assertEqual((st, b["code"]), (415, "JSON_REQUIRED"))
        st, b, _h = self.req("GET", "/api/state", headers={"Host": "evil.example"})
        self.assertEqual((st, b["code"]), (421, "BAD_HOST"))

    def test_backup_and_export_endpoints(self):
        st, b, _h = self.req("GET", "/api/backup/status")
        self.assertEqual(b["backup_target"], "NONE")
        st, b, _h = self.req("POST", "/api/backup/run", {})
        self.assertEqual(st, 200)
        self.assertIn(b["backup_target"], ("LOCAL_STAGE_ONLY", "REMOTE_SYNCED"))
        st, b, _h = self.req("GET", "/api/export/preview?slice_id=s1")
        self.assertEqual((b["allowed"], b["code"]), (False, "H1_H5_INCOMPLETE"))
        self.store.upsert_slice("s1", h_flags={f"H{i}": True for i in range(1, 6)})
        self.store.add_review("s1", "muse", True, True, "ok", "a")
        self.store.add_review("s1", "kimi", True, True, "ok", "b")
        st, b, _h = self.req("GET", "/api/export/preview?slice_id=s1")
        self.assertEqual((b["allowed"], b["quorum"]["quorum"]), (True, "2/2"))

    def test_stop_signal_endpoint(self):
        st, b, _h = self.req("POST", "/api/stop_signal",
                             {"target_slice_id": "s1", "severity": "HARD_KILL",
                              "defect_code": "MIRAGE_PRIOR_ART", "witness_sha256": SHA,
                              "repro_cmd": "x", "emitter_family": "mistral"})
        self.assertEqual(st, 200)
        st, s, _h = self.req("GET", "/api/state")
        killed = [c["slice_id"] for c in s["lanes"][3]["cards"]]
        self.assertIn("s1", killed)
        st, b, _h = self.req("POST", "/api/stop_signal",
                             {"target_slice_id": "s1", "severity": "HARD_KILL",
                              "defect_code": "MIRAGE_PRIOR_ART", "witness_sha256": "nah",
                              "repro_cmd": "x"})
        self.assertEqual((st, b["code"]), (400, "STOP_SIGNAL_NO_WITNESS"))


# ---------------------------------------------------------------- hygiene
class TestHygiene(unittest.TestCase):
    FILES = [ROOT / "tools" / "spliceware_orchestrator.py", ROOT / "tools" / "fluid_cell_backup.py",
             HERE / "server.py", HERE / "seed_wave33.py", HERE / "test_hub_r5.py",
             HERE / "static" / "index.html", HERE / "static" / "app.js", HERE / "static" / "style.css"]

    def test_no_bare_asserts(self):
        for p in self.FILES:
            if p.suffix == ".py":
                tree = ast.parse(p.read_text())
                self.assertEqual([n for n in ast.walk(tree) if isinstance(n, ast.Assert)], [], p.name)

    def test_no_home_paths_or_secrets(self):
        home = "/" + "home" + "/"
        markers = (home, "/" + "Users" + "/", "ghp" + "_", "sk-" + "ant", "BEGIN " + "PRIVATE")
        for p in self.FILES:
            text = p.read_text()
            for m in markers:
                self.assertNotIn(m, text, f"{m!r} in {p.name}")

    def test_no_pycache_written(self):
        for d in (HERE, ROOT / "tools"):
            self.assertFalse((d / "__pycache__").exists() and any(
                x.name.startswith(("server", "seed_wave33", "spliceware_orchestrator", "fluid_cell_backup"))
                for x in (d / "__pycache__").iterdir()), d.name)


if __name__ == "__main__":
    unittest.main(verbosity=1)
