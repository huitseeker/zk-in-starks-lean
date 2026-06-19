import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Overview" =>

The comparison project has three inputs:

* the paper source at `../zk-in-starks-paper/main.tex`;
* the Lean sources rooted at `ZkStarks.lean`;
* the curated span ledger at `span/main.lea`.

The main generated comparison file is:

* `ZkStarksCompare/Literate.lean`: the reader-facing paper/formalization view,
  regenerated from `span/main.lea`, extracted paper fragments, and live Lean
  declaration signatures.

The main generated provenance assets are:

* `build/span/compare.txt`: the paper-to-Lean alignment table;
* `build/span/order.txt`: paper reading order against dependency order;
* `build/span/stats.json`: machine-readable coverage statistics;
* `build/span/rendered/deps_statements_rendered.pdf`: the rendered
  paper-facing dependency graph;
* `build/span/rendered/deps_statements_rendered_edges.json`: provenance for
  the displayed edges.

Run the generator before building the Verso manual:

```
python3 scripts/generate_verso_comparison.py
```

Then build and render the manual:

```
lake update verso
lake build generateZkStarksComparison
lake exe generateZkStarksComparison --output build/verso-comparison
```

The generated literate chapter copies the span-selected paper fragments into
this repository, renders their mathematical text with KaTeX, and displays the
current Lean declaration signatures collected with `#check`. Stale Lean anchors
break generation, and CI checks that the tracked literate chapter is fresh.
