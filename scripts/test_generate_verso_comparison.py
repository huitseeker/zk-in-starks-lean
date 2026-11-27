"""Regression cases for the paper's nested TeX and the crosswalk's code spans."""

import unittest

import generate_verso_comparison as crosswalk


class PaperConversionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        crosswalk.paper_label_inventory()

    def test_nested_ceiling_and_intertext(self):
        rendered = crosswalk.normalize_latex_text(
            r"\begin{align}x &= \ceil{\frac{a}{b}}, \\\intertext{with $a={b+c}$ and {nested} text}y &= z\end{align}"
        )
        self.assertIn(r"\lceil \frac{a}{b} \rceil", rendered)
        self.assertNotIn(r"\intertext", rendered)
        self.assertEqual(rendered.count(r"\begin{aligned}"), 2)
        self.assertIn("with $`a={b+c}` and {nested} text", rendered)

    def test_prose_and_inline_code(self):
        self.assertEqual(crosswalk.prose("`some_name` and other_name"),
                         r"`some_name` and other\_name")
        self.assertEqual(crosswalk.normalize_latex_text("Set x = y * z."),
                         "Set x = y * z.")

    def test_numbered_references_and_citation(self):
        rendered = crosswalk.normalize_latex_text(
            r"Theorem \ref{thm:zk:air}, Equation \eqref{e:batching}, and \cite{Aurora}."
        )
        self.assertIn("Theorem 6, Equation (2)", rendered)
        self.assertIn("Aurora", rendered)
        self.assertNotIn(r"\ref", rendered)
        self.assertEqual(crosswalk.verso_math(r"x=\eqref{e:batching}"),
                         r"$`x=\text{(2)}`")

    def test_separate_running_product_rows(self):
        _, statements = crosswalk.paper_label_inventory()
        initial = statements["e:running:product:initial:constraint"]
        incremental = statements["e:running:product:incremental:constraint"]
        self.assertNotIn(r"Z(g\cdot x)", initial)
        self.assertIn(r"Z(g\cdot x)", incremental)
        self.assertNotIn("L_1", incremental)
        self.assertEqual(crosswalk.REFERENCES["e:running:product:initial:constraint"], "19")
        self.assertEqual(crosswalk.REFERENCES["e:running:product:incremental:constraint"], "20")

    def test_alignment_keeps_nested_rows(self):
        self.assertEqual(len(crosswalk.alignment_rows(
            r"x &= \begin{matrix}a\\b\end{matrix} \\ y &= {a\\b}")), 2)


if __name__ == "__main__":
    unittest.main()
