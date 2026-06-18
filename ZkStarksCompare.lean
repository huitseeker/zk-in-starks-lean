import VersoManual
import ZkStarksCompare.Overview
import ZkStarksCompare.Literate
import ZkStarksCompare.Crosswalk

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true

#doc (Manual) "ZK in STARKs: Paper/Lean Crosswalk" =>

%%%
authors := ["Al Kindi", "span"]
%%%

This manual compares the Lean formalization in this repository with the paper
source in `../zk-in-starks-paper/main.tex`.

The comparison is mediated by the curated `span/main.lea` ledger and regenerated
`span` artifacts under `build/span/`.

{include 1 ZkStarksCompare.Overview}

{include 1 ZkStarksCompare.Literate}

{include 1 ZkStarksCompare.Crosswalk}
