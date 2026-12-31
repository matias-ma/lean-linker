"""Regression checks for the shipped example and README. Lean is optional here."""

import json
import re
import subprocess
import sys
import tempfile
import unittest
import xml.etree.ElementTree as ET
from pathlib import Path
from unittest.mock import patch

import app
import checks
import declarations
import library
import reader


class HadamardTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.model = app.model_data()

    def test_numbered_results(self):
        expected = [
            ("thm:main", 1, "Paper.main", "hadamard_growth"),
            ("prop:transfer", 3, "Paper.transfer", "transfer"),
            ("lem:compare", 3, "Paper.compare_pivots", "compare_pivots"),
            ("lem:walsh", 4, "Paper.walsh_prefix", "walsh_prefix"),
            ("prop:sign", 8, "Paper.sign_encoding", "sign_encoding"),
            ("lem:rounding", 8, "Paper.rounding", "rounding"),
            ("lem:binary", 10, "Paper.binary", "binary"),
            ("prop:real", 12, "Paper.real_sources", "real_sources"),
        ]
        self.assertEqual(self.model["pages"], 15)
        links = self.model["links"]
        self.assertEqual(
            [(l["label"], l["page"], l["name"], l["construction"]) for l in links], expected
        )
        catalog = self.model["catalog"]
        for link in links:
            self.assertTrue(0 < link["y"] < 1)
            self.assertEqual(link["groupSize"], 8)
            self.assertIn(link["construction"], link["steps"])
            for key in [link["name"], link["construction"], *link["definitions"]]:
                self.assertTrue(catalog[key]["custom"], key)

    def test_written_readings_are_current(self):
        for key, (digest, tex) in library.fragments().items():
            item = self.model["catalog"][key]
            self.assertEqual(digest, library.source_digest(item["code"]), key)
            self.assertEqual(item["tex"], tex)

    def test_math_readings_use_standard_notation(self):
        catalog = self.model["catalog"]
        main = catalog["Paper.main"]
        self.assertIn(r"C\in\mathbb R", main["tex"])
        self.assertIn(r"N^{", main["tex"])
        self.assertEqual(main["targets"]["Gamma"], "Paper.Gamma")
        self.assertEqual(main["targets"]["HadamardOrder"], "HadamardOrder")
        self.assertEqual(catalog["Paper.transfer"]["targets"]["psi"], "psi")
        self.assertEqual(catalog["SU.act_axis"]["targets"]["axis"], "SU.axis")
        self.assertIn(r"\operatorname{axis}", catalog["SU.act_axis"]["tex"])
        for name, item in catalog.items():
            self.assertNotRegex(item["tex"], r"\\operatorname\{[^{}]*\.", name)
            for token in (":", r"\texttt", r"\text{proof}", "atTop", "castSucc", "Finset"):
                self.assertNotIn(token, item["tex"], name)

    def test_module_replay_keeps_the_whole_proof(self):
        source = checks.selected_source("result-Paper.main")
        self.assertIn("namespace HadamardQuasipoly.Paper", source)
        self.assertEqual(source.count("#print axioms "), 8)
        for key in checks.LINKS:
            self.assertIn("#print axioms " + checks.qualified(key) + "\n", source)

    def test_poppler_page(self):
        data, mime = app.render_page(1, None)
        self.assertIn(mime, ("image/png", "image/svg+xml"))
        self.assertGreater(len(data), 1000)

    def test_failed_audit_cannot_pass_the_group(self):
        key = "result-Paper.main"
        for invalid in ("", "'HadamardQuasipoly.Paper.main' depends on axioms: [sorryAx]"):
            output = (
                "\n".join(
                    f"'{checks.qualified(k)}' does not depend on any axioms"
                    for k in checks.LINKS
                    if k != key
                )
                + "\n"
                + invalid
            )
            result = subprocess.CompletedProcess([], 0, stdout=output, stderr="")
            with (
                tempfile.TemporaryDirectory() as folder,
                patch.object(checks, "TICKETS", Path(folder)),
                patch.object(subprocess, "run", return_value=result),
            ):
                checks.run(key)
                for member in checks.LINKS:
                    data = json.loads((Path(folder) / f"{member}.json").read_text())
                    self.assertEqual(data["state"], "failed")


class ProfileTest(unittest.TestCase):
    def test_readme(self):
        readme = (checks.APP / "README.md").read_text()
        paper, links = re.findall(r"^\x60{3}json\n(.*?)\x60{3}", readme, re.S | re.M)
        reading = re.findall(r"^\x60{3}tex\n(.*?)\x60{3}", readme, re.S | re.M)[-1]
        # Keep relative paths as printed, without needing a writable profiles directory.
        with tempfile.TemporaryDirectory() as folder:
            profile = Path(folder)
            config = json.loads(paper)
            config["root"] = str((checks.APP / "profiles/mine" / config["root"]).resolve())
            (profile / "paper.json").write_text(json.dumps(config))
            (profile / "links.json").write_text(links)
            tex = profile / "readings.tex"
            tex.write_text(reading)
            cmd = [sys.executable, str(checks.APP / "app.py"), "--profile", folder, "--check"]
            result = subprocess.run(cmd, text=True, capture_output=True)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("written | %% main 89257f2047d0fc8a", result.stdout)
            tex.write_text(reading.replace("%% main", "%% main 0000000000000000"))
            result = subprocess.run(cmd, text=True, capture_output=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("Stale reading: main", result.stderr)

    def test_namespaces_and_proof_boundary(self):
        text = """/-
theorem same : False := by sorry
-/
namespace A
theorem same : True := trivial
end A
namespace B
section
theorem same (x : Nat) : let y := x; y = x := by rfl
def other := 2
end
end B"""
        _, code = declarations.declaration(text, "same", "B")
        self.assertEqual(
            declarations.split_proof(code), ("theorem same (x : Nat) : let y := x; y = x", "by rfl")
        )
        with self.assertRaisesRegex(ValueError, "Missing"):
            declarations.declaration(text, "same", "C")

    def test_numbered_heading_and_ambiguity(self):
        line = '<line><word xMin="91" yMin="100">Lemma</word><word>2.3.</word></line>'
        page = ET.fromstring('<page height="800">' + line + "</page>")
        link = {"label": "lem:test"}
        reader.locate(link, r"\newlabel{lem:test}{{2.3}{1}}", [page])
        self.assertEqual(link["y"], 0.125)
        page.append(ET.fromstring(line))
        with self.assertRaisesRegex(ValueError, "2 headings"):
            reader.paper_location(page, "Lemma", "2.3")
        with self.assertRaisesRegex(ValueError, "label"):
            reader.locate(link, "", [page])

    def test_reading_precedence(self):
        before = "/- linker:latex\nInline text.\n-/\n/-- Doc. -/\n"
        overrides = {"test": (None, "Sidecar text.")}
        self.assertEqual(
            library.reading("test", before, "code", overrides), ("Inline text.", False)
        )
        self.assertEqual(library.reading("test", "", "code", overrides), ("Sidecar text.", False))
