module
public import VersoManual
public import ZkStarksCompare
public section
@[expose] section

open Verso.Genre Manual

def comparisonCss := include_str "comparison.css"

def comparisonCssFile : CssFile where
  filename := "zk-starks-comparison.css"
  contents := { css := comparisonCss }

def config : RenderConfig :=
  { extraCssFiles := { comparisonCssFile } }

def main (args : List String) : IO UInt32 :=
  manualMain (%doc ZkStarksCompare) (options := args) (config := config)
