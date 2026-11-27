module
public import VersoManual
public import ZkStarksCompare.Overview
public import ZkStarksCompare.Literate
public section
@[expose] section

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true

#doc (Manual) "ZK in STARKs paper and Lean crosswalk" =>

%%%
authors := ["François Garillot"]
%%%

This manual compares the Lean formalization in this repository with the
vendored paper source in `paper/zk-in-starks/main.tex`.

The paper, *A note on adding zero-knowledge to STARK*, is by Ulrich Haböck
and Al Kindi. The formalization is by François Garillot.

The comparison is mediated by the curated `span/main.lea` ledger and regenerated
`span` artifacts under `build/span/`.

{include 1 ZkStarksCompare.Overview}

{include 1 ZkStarksCompare.Literate}
