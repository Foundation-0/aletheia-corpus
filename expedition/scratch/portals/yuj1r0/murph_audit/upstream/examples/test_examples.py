"""Finite regression checks. Run with python3 -m unittest discover -s examples -v."""

from fractions import Fraction
from itertools import combinations
import unittest

from evidence import MESSAGE, audit, histories, instrument_trials, janitor, receiver_prefixes, watch_entropies
from relay import lamp_cases, possible_dependencies, routes


class EvidenceTests(unittest.TestCase):
    def test_watch_entropies(self):
        self.assertEqual(watch_entropies(), {
            "Before": (1, 1),
            "Three citations": (0, 1),
            "Citations and log": (0, 0),
        })

    def test_audit(self):
        trials = list(instrument_trials())
        self.assertEqual(len(trials), 32)
        self.assertEqual(sum(t.weight for t in trials), 1)
        self.assertEqual(sum(t.weight for t in trials if t.left_random), Fraction(1, 5))
        before, after, coarse, revised = audit()
        for reading, q in ((0, Fraction(1, 10)), (1, Fraction(9, 10))):
            self.assertEqual(before["L", reading], q)
            self.assertEqual(before["R", reading], q)
            self.assertEqual(coarse[q], q)
            self.assertEqual(after["L", reading], Fraction(1, 2))
            self.assertEqual(after["R", reading], q)
            self.assertEqual(revised[q], Fraction(3 + 4 * reading, 10))

    def test_janitor(self):
        self.assertEqual(janitor(), {
            "prior": Fraction(1, 100),
            "exact message": Fraction(1, 2),
            "affirmative recognition": Fraction(179, 8198),
            "entry with equal crash rates": Fraction(1, 2),
            "entry with fivefold crash ratio": Fraction(5, 6),
        })

    def test_receiver_prefixes(self):
        entry = ("monitor", "ENTRY")
        commit = ("proven", True)
        for payload in (MESSAGE, MESSAGE.lower(), MESSAGE + b" ", MESSAGE[:-1]):
            logs = list(receiver_prefixes(payload))
            self.assertEqual(len(logs), 4 if payload == MESSAGE else 2)
            for log in logs:
                if commit in log:
                    self.assertIn(entry, log)
                if entry in log:
                    self.assertEqual(payload, MESSAGE)
        self.assertEqual(
            {commit in log for log in receiver_prefixes(MESSAGE) if entry in log},
            {False, True},
        )

    def test_sender_erasure(self):
        # Identical full receiver records after ENTRY can coexist with either H.
        visible = (("archive", MESSAGE), ("monitor", "ENTRY"))
        events = {checked for _, checked, log in histories() if log == visible}
        self.assertEqual(events, {True, False})


class RelayTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.runs = routes()

    def test_complete_enumeration(self):
        self.assertEqual(len(self.runs), 4)
        self.assertEqual(sum(run.examined for run in self.runs), 4096)
        for run in self.runs:
            # In the unique full model all ten atoms are true.
            self.assertEqual(run.full_models, ((1,) * 10,))
            # Cross-check the enumerated countermodels against the parity argument.
            if run.a == run.b:
                self.assertEqual(run.without_q, (2, 0))
                self.assertEqual(run.without_bundle, (12, 0))
            else:
                self.assertEqual(run.without_q, (0, 2))
                self.assertEqual(run.without_bundle, (0, 12))

    def test_hidden_routing(self):
        # Equal local records permit both dependence values in every class.
        for observer, count in (("S1", 1), ("M1", 2), ("M2", 2)):
            groups = possible_dependencies(self.runs, observer)
            self.assertEqual(len(groups), count)
            for outcomes in groups.values():
                self.assertEqual(outcomes, {True, False})
        joint = possible_dependencies(self.runs, "M1", "M2")
        self.assertEqual(len(joint), 4)
        for (left, right), outcomes in joint.items():
            self.assertEqual(outcomes, {left[0] == right[0]})

    def test_lamp_cases(self):
        # This tests the disjunction of pairs after assuming exclusivity.
        cases = dict(lamp_cases())
        self.assertEqual(len(cases), 4)
        self.assertTrue(all(cases.values()))
        for pair in combinations((1, 2, 3), 2):
            self.assertIn((pair,), cases.values())
            self.assertTrue(any(pair not in choices for choices in cases.values()))


if __name__ == "__main__":
    unittest.main()
