"""Regression for a demonstrated Comparator definition-hole bypass."""
import sys
import unittest
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_sources import definition_hole_errors


class DefinitionHoleTests(unittest.TestCase):
    signatures = "def Model_constructor := @RectangularMM.Model.mk\n"

    def test_constructor_type_anchor_is_allowed(self):
        config = {"definition_names": ["RectangularMM.ModelSignatures.Model_constructor"]}
        self.assertEqual(definition_hole_errors(config, self.signatures), [])

    def test_semantic_predicate_cannot_be_ignored(self):
        config = {"definition_names": ["RectangularMM.MatrixAlgorithm.WordBound"]}
        self.assertEqual(len(definition_hole_errors(config, self.signatures)), 1)

    def test_misnamed_nonconstructor_alias_is_rejected(self):
        config = {"definition_names": ["RectangularMM.ModelSignatures.Model_constructor"]}
        source = "def Model_constructor := @RectangularMM.MatrixAlgorithm.WordBound\n"
        self.assertEqual(len(definition_hole_errors(config, source)), 1)

    def test_no_definition_holes_is_allowed(self):
        self.assertEqual(definition_hole_errors({"definition_names": []}, ""), [])


if __name__ == "__main__":
    unittest.main()
