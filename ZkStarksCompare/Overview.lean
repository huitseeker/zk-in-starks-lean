import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Overview" =>

The comparison reads the paper source at `paper/zk-in-starks/main.tex`, the
Lean sources rooted at `ZkStarks.lean`, and the coverage ledger at
`span/main.lea`.

The reader-facing paper and formalization view is generated in
`ZkStarksCompare/Literate.lean`. Its paper fragments, coverage status, source
locations, scope notes, and Lean declaration signatures all come from the
paper source and ledger. Live `#check` commands supply the declaration
signatures.

Span writes its alignment table, reading order, coverage statistics, and
paper-facing dependency graph under `build/span/`. The graph directory also
contains the rendered PDF and edge-provenance data.

Regenerate the chapter before building the manual.

```
python3 scripts/generate_verso_comparison.py
```

Build and render the manual with these commands.

```
lake build generateZkStarksComparison
lake exe generateZkStarksComparison --output build/verso-comparison
```

Generation fails on stale Lean declaration names. CI also checks that the
tracked chapter matches a fresh generation.
