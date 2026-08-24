import VersoManual
import ZkStarksCompare

open Verso.Genre Manual

def comparisonCss := include_str "comparison.css"

def config : Config :=
  Config.addKaTeX <| Config.addSearch {
    extraCssFiles := #[("zk-starks-comparison.css", comparisonCss)]
  }

def main := manualMain (%doc ZkStarksCompare) (config := config)
