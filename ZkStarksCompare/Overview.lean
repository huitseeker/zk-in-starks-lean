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

Run the strict gate before committing a ledger, Lean, or documentation change.
It validates the inventory, detects stale generated text, compiles all targets
without warnings, renders the complete site, and checks its links and layout.

```
scripts/check.sh
```

To keep a rendered site after the check, provide an empty output directory.

```
scripts/check.sh --site-output build/verso-comparison
```
