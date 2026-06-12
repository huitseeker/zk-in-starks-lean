# Span Correspondence Workflow

This directory contains the curated paper-to-Lean ledger for inspecting the
correspondence between this Lean formalization and
`../zk-in-starks-paper/main.tex`.

The paper source and `1037.pdf` are read-only inputs. Generated artifacts live
under `build/span/`.

## Setup Assumptions

`span` is installed in the shared virtualenv from the local editable checkout:

```bash
uv pip install --python /Users/huitseeker/.venv/bin/python -e /Users/huitseeker/tmp/span
```

The expected command is:

```bash
/Users/huitseeker/.venv/bin/span --version
```

which should report `span 0.2.0` or a compatible local build.

The local `span` checkout must understand this paper's custom theorem
environments (`lem`, `thm`, `rem`, and `protocol`) and the `prot:` label prefix.
The paper source itself should not be edited or copied into this repository.

## Regenerate

Run these commands from the repository root.

```bash
/Users/huitseeker/.venv/bin/span paper \
  --project . \
  --paper ../zk-in-starks-paper/main.tex \
  --lean-source . \
  --out build/span
```

```bash
/Users/huitseeker/.venv/bin/span check \
  --project . \
  --paper ../zk-in-starks-paper/main.tex \
  --lean-source . \
  --ledger span/main.lea \
  --out build/span \
  --decls
```

```bash
/Users/huitseeker/.venv/bin/span compare \
  --project . \
  --paper ../zk-in-starks-paper/main.tex \
  --lean-source . \
  --ledger span/main.lea \
  --out build/span
```

```bash
/Users/huitseeker/.venv/bin/span stats \
  --project . \
  --paper ../zk-in-starks-paper/main.tex \
  --lean-source . \
  --ledger span/main.lea \
  --out build/span
```

```bash
/Users/huitseeker/.venv/bin/span graph \
  --project . \
  --paper ../zk-in-starks-paper/main.tex \
  --lean-source . \
  --ledger span/main.lea \
  --out build/span \
  --paper-facing \
  --edge-provenance build/span/deps_statements_edges.json \
  --dot build/span/deps_statements.dot
```

If Graphviz is installed, render the graph with:

```bash
dot -Tpdf build/span/deps_statements.dot -o build/span/deps_statements.pdf
```

## Interpreting Paper-Half Remarks

The main proof spine is aligned through protocols, lemmas, and theorems. The
paper remarks `rem:evaluation`, `rem:decoupling`, and `rem:air:zk` are kept as
paper-half entries on purpose. They document explanatory prose that is embodied
by nearby Lean definitions or theorem paths, but they are not separate named
formal statements in this repository.

## Refreshing the Ledger

When a paper label changes, rerun `span paper` first and update the matching
`paper_ids` entry in `span/main.lea`.

When a Lean declaration is renamed or moved, update the corresponding
`lean_decls` list and run:

```bash
/Users/huitseeker/.venv/bin/span check \
  --project . \
  --paper ../zk-in-starks-paper/main.tex \
  --lean-source . \
  --ledger span/main.lea \
  --out build/span \
  --decls
```

That check is the drift gate: it fails if a paper id disappears or if a named
Lean declaration no longer resolves in the source.
