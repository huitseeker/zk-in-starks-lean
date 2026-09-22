import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

noncomputable section
open MeasureTheory

namespace ZkStarks

/-! # Equality at an observation boundary

These definitions state perfect honest-verifier zero knowledge for one chosen
view. The simulator measure has no witness input. Later protocol steps preserve
the equality when both sides use the same map or measure kernel. -/

variable {Witness View NextView : Type*}
variable [MeasurableSpace View] [MeasurableSpace NextView]

/-- The honest view law is the same witness-independent measure for every
valid witness represented by `Witness`. -/
def PerfectHVZKAt
    (honest : Witness → Measure View) (simulator : Measure View) : Prop :=
  ∀ witness, honest witness = simulator

/-- Applying the same deterministic observation to equal view laws preserves
perfect honest-verifier zero knowledge. -/
theorem PerfectHVZKAt.map
    {honest : Witness → Measure View} {simulator : Measure View}
    (h : PerfectHVZKAt honest simulator) (observe : View → NextView) :
    PerfectHVZKAt
      (fun witness => Measure.map observe (honest witness))
      (Measure.map observe simulator) := by
  intro witness
  exact congrArg (Measure.map observe) (h witness)

/-- Applying the same conditional continuation to equal view laws preserves
perfect honest-verifier zero knowledge. The continuation receives only `View`,
so it cannot inspect the witness or hidden honest state. -/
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
