module
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ZkStarks.ExtensionField
public section
@[expose] section

namespace ZkStarks

/-- Challenges and ordered query choices shared by the canonical and Lagrange
versions of Protocol 3. Query functions retain order and repetitions. -/
structure Protocol3VerifierCoins
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (Q_F : Finset (GaloisField p e))
    (Q_D : Finset (ZMod p))
    (n_F n_D : ℕ) where
  quotient_challenge : GaloisField p e
  deep_queries : Fin n_F → Q_F
  protocol2_lambda : GaloisField p e
  fri_queries : Fin n_D → Q_D

noncomputable instance protocol3VerifierCoinsMeasurableSpace
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {Q_F : Finset (GaloisField p e)} {Q_D : Finset (ZMod p)} {n_F n_D : ℕ} :
    MeasurableSpace (Protocol3VerifierCoins p e Q_F Q_D n_F n_D) := ⊤

instance protocol3VerifierCoinsDiscreteMeasurableSpace
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {Q_F : Finset (GaloisField p e)} {Q_D : Finset (ZMod p)} {n_F n_D : ℕ} :
    DiscreteMeasurableSpace (Protocol3VerifierCoins p e Q_F Q_D n_F n_D) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- Canonical Protocol 3 uses the shared verifier choices. -/
abbrev CanonicalProtocol3VerifierCoins := Protocol3VerifierCoins

/-- Lagrange Protocol 3 uses the shared verifier choices. -/
abbrev LagrangeProtocol3VerifierCoins := Protocol3VerifierCoins

end ZkStarks
