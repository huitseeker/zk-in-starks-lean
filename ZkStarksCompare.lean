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

The manual compares the Lean development with V2 of *Adding Zero-Knowledge to
Small-Field STARKs* (revision `46ed3200`). Regeneration reads the local
LaTeX source selected by `PAPER_TEX`.

The Lemma 1 challenge follows Ulrich Haböck and Al Kindi's earlier
[ePrint 2024/1037](https://eprint.iacr.org/2024/1037), *A note on adding
zero-knowledge to STARK*. François Garillot maintains the formalization.

The comparison is mediated by the curated `span/main.lea` ledger and regenerated
`span` artifacts under `build/span/`.

{include 1 ZkStarksCompare.Overview}

{include 1 ZkStarksCompare.Literate}
