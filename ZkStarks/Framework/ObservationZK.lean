module
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public section
@[expose] section

noncomputable section
open MeasureTheory

namespace ZkStarks

/-! # Equality of verifier views

`PerfectHVZKAt` states perfect honest-verifier zero knowledge for one verifier
view. For every witness, the honest view measure equals the measure produced by
a simulator with no witness input. The `map` and `bind` theorems preserve this
equality when both measures use the same next step. This definition does not
require either measure to have total mass one and makes no claim about simulator
running time. -/

variable {Witness View NextView : Type*}
variable [MeasurableSpace View] [MeasurableSpace NextView]

/-- `PerfectHVZKAt honest simulator` means that `honest witness` equals
`simulator` for every witness. Probability normalization and simulator running
time are separate properties. -/
def PerfectHVZKAt
    (honest : Witness → Measure View) (simulator : Measure View) : Prop :=
  ∀ witness, honest witness = simulator

/-- The honest and simulator measures remain equal after the same deterministic
function is applied to both. -/
theorem PerfectHVZKAt.map
    {honest : Witness → Measure View} {simulator : Measure View}
    (h : PerfectHVZKAt honest simulator) (observe : View → NextView) :
    PerfectHVZKAt
      (fun witness => Measure.map observe (honest witness))
      (Measure.map observe simulator) := by
  intro witness
  exact congrArg (Measure.map observe) (h witness)

/-- The honest and simulator measures remain equal after both use the same
continuation. The continuation receives `View` and cannot read the witness or
other honest prover state. -/
theorem PerfectHVZKAt.bind
    {honest : Witness → Measure View} {simulator : Measure View}
    (h : PerfectHVZKAt honest simulator)
    (continuation : View → Measure NextView) :
    PerfectHVZKAt
      (fun witness => (honest witness).bind continuation)
      (simulator.bind continuation) := by
  intro witness
  exact congrArg (fun measure : Measure View => measure.bind continuation) (h witness)

end ZkStarks
