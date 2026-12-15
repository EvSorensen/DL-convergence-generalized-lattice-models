"""Small offline regression tests for coordination and evidence handling."""
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import plan


def row(key, *deps):
    return dict(id=key, title="Example", source="§1", start=["Model"],
                needs=list(deps), deliver="One result", check="Test the boundary")


class PlanTests(unittest.TestCase):
    def setUp(self):
        self.a = row("IN-01")
        self.b = row("END-04", "IN-01")
        self.names = {"KSZ.Model", "KSZ.Work.IN01", "KSZ.Work.END04"}

    def validate(self, *rows):
        return plan.validate(rows, self.names, "END-04")

    def test_graph_integrity(self):
        for rows, reason in [
            ([self.b], "Unknown dependency"),
            ([self.a, self.a, self.b], "Duplicate"),
            ([self.a, row("LAT-02"), self.b], "No path"),
            ([dict(self.a, start=["Unknown"]), self.b], "unknown KSZ"),
            ([row("IN-01", "END-04"), self.b], "Cycle"),
        ]:
            with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
                self.validate(*rows)

    def test_result_unlocks_one_consumer(self):
        tasks = self.validate(self.a, self.b)
        self.assertEqual(plan.ready(tasks, {}), ["IN-01"])
        with tempfile.TemporaryDirectory() as tmp, patch.object(plan, "PLAN", Path(tmp)):
            folder = Path(tmp) / "landed"
            folder.mkdir()
            result = dict(module="KSZ.Work.END04", exports=["KSZ.example"], review="tested")
            (folder / "END-04.json").write_text(json.dumps(result))
            with self.assertRaisesRegex(ValueError, "unrecorded dependencies"):
                plan.records(tasks, self.names)
            path = folder / "END-04.json"
            path.rename(folder / "IN-01.json")
            with self.assertRaisesRegex(ValueError, "expected KSZ.Work.IN01"):
                plan.records(tasks, self.names)
            result["module"] = "KSZ.Work.IN01"
            (folder / "IN-01.json").write_text(json.dumps(result))
            self.assertEqual(plan.ready(tasks, plan.records(tasks, self.names)), ["END-04"])

    def test_release_requires_a_review_of_the_actual_exports(self):
        tasks = plan.validate([row("END-04"), row("END-99", "END-04")], self.names, "END-99")
        with tempfile.TemporaryDirectory() as tmp, patch.object(plan, "ROOT", Path(tmp)), \
                patch.object(plan, "PLAN", Path(tmp)):
            folder = Path(tmp) / "landed"
            folder.mkdir()
            result = dict(module="KSZ.Work.END04", exports=["KSZ.example"], review="tested")
            for key in tasks:
                (folder / f"{key}.json").write_text(json.dumps(result))
            with self.assertRaisesRegex(ValueError, "Missing release review"):
                plan.records(tasks, self.names)
            review = Path(tmp) / plan.owner("END-99")
            review.parent.mkdir()
            review.write_text("Reviewed")
            self.assertEqual(set(plan.records(tasks, self.names)), set(tasks))
            result["exports"] = ["KSZ.other"]
            (folder / "END-99.json").write_text(json.dumps(result))
            with self.assertRaisesRegex(ValueError, "must cover END-04"):
                plan.records(tasks, self.names)

    @patch("plan.subprocess.check_output")
    def test_claims_from_both_issues_and_prs(self, query):
        query.side_effect = ['[{"title":"[IN-01] Estimate","url":"issue"}]',
                             '[{"title":"Draft [LAT-02]","url":"pr"}]']
        self.assertEqual(plan.claims(), {"IN-01": ["issue"], "LAT-02": ["pr"]})

    def test_current_plan_has_distinct_owners(self):
        _, tasks, _ = plan.load()
        self.assertEqual(len(tasks), len({plan.owner(k) for k in tasks}))


if __name__ == "__main__":
    unittest.main()
