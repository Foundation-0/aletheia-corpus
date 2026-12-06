import importlib.util
import io
import itertools
import struct
import sys
import unittest
from collections import Counter
from fractions import Fraction
from pathlib import Path


path = Path(__file__).resolve().with_name("w1_ws_compiler.py")
spec = importlib.util.spec_from_file_location("w1_under_test", path)
w = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = w
spec.loader.exec_module(w)


class W1Tests(unittest.TestCase):
    def setUp(self):
        self.s = w.Spec()
        self.weights = w.compile_weights(self.s)
        self.packet = w.archive(self.weights)
        self.model = w.verified(self.packet, self.s)
        self.bus = w.CSR.from_rules((0, 1))

    def test_signed_lane_wire_vectors_and_padding(self):
        for bits, vals, prefix in ((2, (-1, 0, 1, 1), b"\x53"), (4, (-7, 7, -1, 0, 2), b"\x79\x0f\x02")):
            b = w.block(bits, (vals,), -2)
            golden = prefix.ljust(8, b"\0")
            self.assertEqual(w.pack_block(b), golden)
            self.assertEqual(w.unpack_block(bits, (1, len(vals)), (-2,), golden).matrix(),
                             (tuple(Fraction(x, 4) for x in vals),))
            with self.assertRaisesRegex(w.Rejected, "W1_PADDING"):
                w.unpack_block(bits, (1, len(vals)), (-2,), golden[:-1]+b"\x80")
        for width in (2, 4):
            k = (1 << (width-1))-1
            vals = tuple(range(-k, k+1))*35
            b = w.block(width, (vals, vals[::-1]))
            self.assertEqual(w.unpack_block(width, (2, len(vals)), (0, 0), w.pack_block(b)), b)
            with self.assertRaisesRegex(w.Rejected, "W1_LANE"):
                w.pack_block(w.block(width, ((-k-1,),)))

    def test_v5_container_router_and_canonical_tensor_table(self):
        header = struct.unpack_from("<21I4Q4I32s8I60s", self.packet)
        self.assertEqual(header[:3], (0x534c5157, 5, 256))
        self.assertEqual(header[30:32], (10, 37))
        manifest, payload = w.envelope(self.packet)
        router = next(t for t in manifest["tensors"] if t["name"] == "router")
        self.assertEqual((router["codec"], router["shape"]), ("FP32_RAW", [3, 8]))
        floats = struct.unpack_from("<24f", payload, router["offset"])
        for t in (-1, 0, 1):
            x = (t, abs(t), 1, 0, 0, 0, -10000, 10000)
            scores = [sum(a*b for a, b in zip(x, floats[n:n+8], strict=True)) for n in range(0, 24, 8)]
            self.assertEqual(scores.index(max(scores)), self.model.project(t, *x[-2:])[0])
        router["offset"] = 0
        with self.assertRaises(w.Rejected):
            w.verified(w.seal(manifest, payload), self.s)

    def test_arbitrary_spec_all_short_words(self):
        for s in (w.Spec(6, (1, -1, 1), (1, 1, 1)), w.Spec(2, (0, 1, -1), (0, 0, 0)), self.s):
            model = w.verified(w.archive(w.compile_weights(s)), s)
            for n in range(6):
                for seq in itertools.product((-1, 0, 1), repeat=n):
                    self.assertEqual(model.run(seq, 1, self.bus), w.exact_reference_oracle(s, seq, 1, (0, 1)))
        with self.assertRaisesRegex(w.Rejected, "SPEC_DEPTH"):
            w.Spec(7)

    def test_mv_rejects_mismatched_rows(self):
        for bad_row in ((1,), (1, 2, 3)):
            with self.subTest(row=bad_row), self.assertRaises(ValueError):
                w.mv(((3, 4), bad_row), (5, 6))

    def test_boundary_sticky_fault_and_parity(self):
        for seq, state in (((1,)*4, (4, 0, 0)), ((1,)*5+(-1,)*4, (0, 1, 1)),
                           ((-1, 1, 0), (1, 0, 1)), ((1, -1)*32, (0, 0, 0)), ((), (0, 0, 0)),
                           ((0,), (0, 1, 0)), ((-1, 0, 1), (1, 0, 1))):
            self.assertEqual(self.model.run(seq, 0, self.bus)[:3], state)
        for invalid in ((1,)*65, (2,), (True,)):
            with self.assertRaisesRegex(w.Rejected, "W1_TOKENS"):
                self.model.run(invalid, 0, self.bus)

    def test_all_causal_scores_and_adversarial_readout(self):
        audit = Counter()
        seq = (-1, 1, 0, -1, 0, 1, 1, 0)
        noise = tuple((Fraction(-10000, 7)*(i+1), Fraction(10000, 3)-i) for i in range(9))
        dirty = self.model.run(seq, 0, self.bus, noise, audit)
        self.assertEqual(dirty, self.model.run(seq, 0, self.bus))
        self.assertEqual((audit["mla_entries"], audit["mla_max_error"]), (72, 0))
        self.assertEqual(dirty[3:5], (1, -1))
        self.assertEqual(self.model.run((-1, 0, 1), 0, self.bus)[3:5], (1, -1))
        self.assertEqual(self.model.run((1, 0, -1), 0, self.bus)[3:5], (1, -1))

    def test_cow_insert_remove_and_immutable_source(self):
        old = (0, 1, 0, 1, 0)
        base = w.CSR.from_rules(old)
        for t in range(len(old)):
            edited = base.update(t, 1-old[t])
            self.assertEqual(tuple(edited.lookup(i) for i in range(5)), old[:t]+(1-old[t],)+old[t+1:])
            self.assertEqual(edited.update(t, old[t]), base)
            self.assertEqual(tuple(base.lookup(i) for i in range(5)), old)
        with self.assertRaisesRegex(w.Rejected, "W1_ENTITY"):
            base.lookup(-1)

    def test_resealed_bit_flip_really_changes_inference(self):
        changed = w.patched_packet(self.packet, "expert2", xor=1)
        blocks = w.decode(changed, self.weights)
        faulty = w.Machine({k: b.matrix() for k, b in blocks.items()})
        self.assertEqual(self.model.run((1, 1), 0, self.bus)[0], 2)
        self.assertEqual(faulty.run((1, 1), 0, self.bus)[0], 1)
        with self.assertRaisesRegex(w.Rejected, "W1_WEIGHT"):
            w.verified(changed, self.s)

    def test_r5_and_edit_null(self):
        bus = w.CSR.from_rules(w.RULES)
        failures = w.check_controls(self.s, self.packet, bus)
        self.assertEqual(len(set(failures.values())), 8)
        edit = w.edit_experiment(self.model, bus)
        self.assertEqual((edit["unedited"], edit["csr_collateral"], edit["dense_collateral"]), (63, 0, 42))


if __name__ == "__main__":
    if len(sys.argv) > 1:
        unittest.main()
    # Keep the isolated-mode success receipt independent of unittest's wall clock.
    log = io.StringIO()
    result = unittest.main(testRunner=unittest.TextTestRunner(stream=log), exit=False).result
    if not result.wasSuccessful() or not result.testsRun:
        sys.stderr.write(log.getvalue())
        sys.exit(1)
    print(f"OK: {result.testsRun} tests")
