module
public import VersoManual
public section

open Verso.Doc Elab

namespace Verso.Genre.Manual

block_extension Block.claimMeta where
  traverse := fun _ _ _ => pure none
  toTeX := none
  toHtml :=
    some <| fun _ go _ _ content => do
      pure <| html%{<div class="claim-meta">{... ← content.mapM go}</div>}

@[directive]
meta def claimMeta : DirectiveExpanderOf Unit
  | (), stxs => do
    let args ← stxs.mapM elabBlock
    ``(Block.other Block.claimMeta #[$args,*])

block_extension Block.claimComparison where
  traverse := fun _ _ _ => pure none
  toTeX := none
  toHtml :=
    some <| fun _ go _ _ content => do
      pure <| html%{<div class="claim-comparison">{... ← content.mapM go}</div>}

@[directive]
meta def claimComparison : DirectiveExpanderOf Unit
  | (), stxs => do
    let args ← stxs.mapM elabBlock
    ``(Block.other Block.claimComparison #[$args,*])

block_extension Block.paperColumn where
  traverse := fun _ _ _ => pure none
  toTeX := none
  toHtml :=
    some <| fun _ go _ _ content => do
      pure <| html%{<div class="claim-column paper-column">{... ← content.mapM go}</div>}

@[directive]
meta def paperColumn : DirectiveExpanderOf Unit
  | (), stxs => do
    let args ← stxs.mapM elabBlock
    ``(Block.other Block.paperColumn #[$args,*])

block_extension Block.leanColumn where
  traverse := fun _ _ _ => pure none
  toTeX := none
  toHtml :=
    some <| fun _ go _ _ content => do
      pure <| html%{<div class="claim-column lean-column">{... ← content.mapM go}</div>}

@[directive]
meta def leanColumn : DirectiveExpanderOf Unit
  | (), stxs => do
    let args ← stxs.mapM elabBlock
    ``(Block.other Block.leanColumn #[$args,*])

end Verso.Genre.Manual
