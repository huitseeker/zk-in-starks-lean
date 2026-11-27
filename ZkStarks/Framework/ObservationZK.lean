module
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public section
@[expose] section

noncomputable section

namespace ZkStarks

/-! Equality of normalized verifier-view distributions. PMF maps and binds are
valid for every function on the discrete view, so composition needs no separate
measurability assumptions. Simulator running time is outside this definition. -/

variable {Witness View NextView : Type*}

/-- Every witness has the same verifier-view law as one witness-free simulator. -/
def PerfectHVZKAt
    (honest : Witness → PMF View) (simulator : PMF View) : Prop :=
  ∀ witness, honest witness = simulator

/-- Deterministic observations preserve perfect simulation. -/
theorem PerfectHVZKAt.map
    {honest : Witness → PMF View} {simulator : PMF View}
    (h : PerfectHVZKAt honest simulator) (observe : View → NextView) :
    PerfectHVZKAt (fun witness => (honest witness).map observe) (simulator.map observe) := by
  intro witness
  exact congrArg (PMF.map observe) (h witness)

/-- A normalized randomized continuation receives only the simulated view. -/
theorem PerfectHVZKAt.bind
    {honest : Witness → PMF View} {simulator : PMF View}
    (h : PerfectHVZKAt honest simulator) (continuation : View → PMF NextView) :
    PerfectHVZKAt (fun witness => (honest witness).bind continuation) (simulator.bind continuation) := by
  intro witness
  exact congrArg (fun law => law.bind continuation) (h witness)

end ZkStarks
