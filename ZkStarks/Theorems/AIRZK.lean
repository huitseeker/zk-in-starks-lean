module
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Basic
public import ZkStarks.Polynomials
public import ZkStarks.ExtensionField
public import ZkStarks.Prob.Uniform
public import ZkStarks.Prob.AIRPaper
public import ZkStarks.Lemmas.Evaluation
public import ZkStarks.Lemmas.Decoupling
public section
@[expose] section

noncomputable section
open scoped BigOperators ENNReal Classical
open Polynomial MeasureTheory ProbabilityTheory
open ZkStarks.Prob

namespace ZkStarks

/-! # AIR verifier views

This module packages the reconstructed AIR opening law and its Protocol 2
continuation. The field and query assumptions are carried by the paper setup
structures below.
-/

variable {p : ℕ} [Fact p.Prime] {e : ℕ} [he : Fact (e > 0)]

section AIRZKProof

-- Opaque commitment root placeholder for the theorem-level transcript model.
def MerkleRoot : Type := UInt64

/-- One-bundle paper inputs for Theorem 6 (The IOP from Protocol 3 (IOP for AIR
using DEEP-ALI) is perfect honest-verifier zero-knowledge), at the modeled
Layer 2 level.

This is a convenience package over the already paper-faithful
`AIRPaperFieldSetup` and `AIRPaperQuerySetSetup` surfaces. It does not add
mathematical assumptions; it just bundles the paper's quantified field and
query hypotheses into a single object to pass to the theorem layer. -/
-- span: paper=prot:deep_ali
structure AIRPaperProtocol3ProofInputs
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {M C n_F n_D : ℕ}
    (air : AIRConstraintSystem p Ksplit M C)
    (H : Finset (ZMod p))
    (D : Finset (ZMod p))
    (g : ZMod p)
    (Q_F_base : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) where
  /-- The paper's finite field package: `v_D(X^d)` splits and `ζ` is primitive. -/
  fieldSetup : AIRPaperFieldSetup (p := p) (e := e) Ksplit air D
  /-- The paper-safe query-set/cardinality package. -/
  querySetup :
    AIRPaperQuerySetSetup
      (p := p) (e := e) Ksplit air H D g fieldSetup Q_F_base Q_D n_F n_D
  /-- Verifier challenges for Protocol 3 (IOP for AIR using DEEP-ALI). -/
  challenges : AIRChallenges Ksplit

/-- The concrete Layer 2 implementation induced by bundled Protocol 3 proof
inputs. -/
-- span: paper=prot:deep_ali
def AIRPaperProtocol3ProofInputs.implementation
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra.IsIntegral (ZMod p) Ksplit]
    [FiniteDimensional (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {M C n_F n_D : ℕ}
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {D : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F_base : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    (inputs :
      AIRPaperProtocol3ProofInputs
        (p := p) (e := e) (n_F := n_F) (n_D := n_D)
        air H D g Q_F_base Q_D) :
    AIRLayerTwoImplementationOver
      (p := p) Ksplit M air.reducedDegree
      (liftedProtocolQueries (p := p) (e := e) Ksplit Q_F_base) Q_D :=
  airPaperLayerTwoImplementationOverOfPaperSetupsExactBudget
    inputs.fieldSetup inputs.querySetup inputs.challenges

/-- The paper field and query assumptions without a fixed verifier challenge.
The full-view theorem samples that challenge in `AIRProtocol3VerifierCoins`. -/
structure AIRPaperProtocol3Setup
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {M C n_F n_D : ℕ}
    (air : AIRConstraintSystem p Ksplit M C)
    (H : Finset (ZMod p))
    (D : Finset (ZMod p))
    (g : ZMod p)
    (Q_F_base : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) where
  /-- The paper's finite field and root package. -/
  fieldSetup : AIRPaperFieldSetup (p := p) (e := e) Ksplit air D
  /-- The paper-safe query supports and their cardinality bounds. -/
  querySetup :
    AIRPaperQuerySetSetup
      (p := p) (e := e) Ksplit air H D g fieldSetup Q_F_base Q_D n_F n_D

/-- Build the AIR Layer 2 implementation for a sampled verifier challenge. -/
noncomputable def AIRPaperProtocol3Setup.implementation
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra.IsIntegral (ZMod p) Ksplit]
    [FiniteDimensional (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {M C n_F n_D : ℕ}
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {D : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F_base : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    (setup :
      AIRPaperProtocol3Setup
        (p := p) (e := e) (n_F := n_F) (n_D := n_D)
        air H D g Q_F_base Q_D)
    (challenges : AIRChallenges Ksplit) :
    AIRLayerTwoImplementationOver
      (p := p) Ksplit M air.reducedDegree
      (liftedProtocolQueries (p := p) (e := e) Ksplit Q_F_base) Q_D :=
  airPaperLayerTwoImplementationOverOfPaperSetupsExactBudget
    setup.fieldSetup setup.querySetup challenges

/-- Oracle commitment messages in Protocol 3. The commitment encoder supplied
to the view measure is shared by the honest execution and simulator, so these
messages stay linked to the openings in the same AIR transcript. -/
structure AIRProtocol3OracleCommitments (M d : ℕ) where
  witness_commitments : Fin M → MerkleRoot
  quotient_commitments : Fin d → MerkleRoot

noncomputable instance airProtocol3OracleCommitmentsMeasurableSpace
    {M d : ℕ} : MeasurableSpace (AIRProtocol3OracleCommitments M d) :=
  ⊤

instance airProtocol3OracleCommitmentsDiscreteMeasurableSpace
    {M d : ℕ} : DiscreteMeasurableSpace (AIRProtocol3OracleCommitments M d) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- The honest verifier's sampled coins, in protocol order. Query functions
retain order and repetitions, while `Q_F` and `Q_D` provide their safe supports. -/
structure AIRProtocol3VerifierCoins
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (K : Type*)
    (Q_F : Finset K)
    (Q_D : Finset (ZMod p))
    (n_F n_D : ℕ) where
  /-- Protocol 3 batching challenge, sampled after the witness commitment. -/
  air_challenges : AIRChallenges K
  /-- Ordered DEEP queries, sampled after the quotient commitment. -/
  deep_queries : Fin n_F → Q_F
  /-- Protocol 2 batching challenge, sampled after its mask commitment. -/
  protocol2_lambda : GaloisField p e
  /-- Ordered Protocol 2 FRI queries. -/
  fri_queries : Fin n_D → Q_D

noncomputable instance airProtocol3VerifierCoinsMeasurableSpace
    {K : Type*} {Q_F : Finset K} {Q_D : Finset (ZMod p)} {n_F n_D : ℕ} :
    MeasurableSpace (AIRProtocol3VerifierCoins p e K Q_F Q_D n_F n_D) :=
  ⊤

instance airProtocol3VerifierCoinsDiscreteMeasurableSpace
    {K : Type*} {Q_F : Finset K} {Q_D : Finset (ZMod p)} {n_F n_D : ℕ} :
    DiscreteMeasurableSpace (AIRProtocol3VerifierCoins p e K Q_F Q_D n_F n_D) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- Protocol 3 through the AIR query phase. This single value keeps the oracle
commitments, sampled verifier coins, and every witness and quotient opening
linked. -/
structure AIRProtocol3AIRView
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (K : Type*) [Field K]
    (M d n_F n_D : ℕ)
    (Q_F : Finset K)
    (Q_D : Finset (ZMod p)) where
  commitments : AIRProtocol3OracleCommitments M d
  verifier_coins : AIRProtocol3VerifierCoins p e K Q_F Q_D n_F n_D
  query_and_quotient_values : AIRLayerTwoQueryTranscript K M d Q_F Q_D

noncomputable instance airProtocol3AIRViewMeasurableSpace
    {K : Type*} [Field K]
    {M d n_F n_D : ℕ} {Q_F : Finset K} {Q_D : Finset (ZMod p)} :
    MeasurableSpace (AIRProtocol3AIRView p e K M d n_F n_D Q_F Q_D) :=
  ⊤

instance airProtocol3AIRViewDiscreteMeasurableSpace
    {K : Type*} [Field K]
    {M d n_F n_D : ℕ} {Q_F : Finset K} {Q_D : Finset (ZMod p)} :
    DiscreteMeasurableSpace (AIRProtocol3AIRView p e K M d n_F n_D Q_F Q_D) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- The complete Protocol 3 verifier view, including the concrete Protocol 2
FRI transcript produced after the AIR query phase. -/
-- span: paper=thm:zk:air
structure AIRProtocol3FullVerifierView
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (K : Type*) [Field K]
    (M d n_F n_D : ℕ)
    (Q_F : Finset K)
    (Q_D : Finset (ZMod p)) where
  air_view : AIRProtocol3AIRView p e K M d n_F n_D Q_F Q_D
  protocol2_transcript : Protocol2FRIView p e Q_D

noncomputable instance airProtocol3FullVerifierViewMeasurableSpace
    {K : Type*} [Field K]
    {M d n_F n_D : ℕ} {Q_F : Finset K} {Q_D : Finset (ZMod p)} :
    MeasurableSpace (AIRProtocol3FullVerifierView p e K M d n_F n_D Q_F Q_D) :=
  ⊤

instance airProtocol3FullVerifierViewDiscreteMeasurableSpace
    {K : Type*} [Field K]
    {M d n_F n_D : ℕ} {Q_F : Finset K} {Q_D : Finset (ZMod p)} :
    DiscreteMeasurableSpace (AIRProtocol3FullVerifierView p e K M d n_F n_D Q_F Q_D) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- The AIR-phase view law with verifier challenges and query points sampled
inside the measure. -/
noncomputable def airProtocol3AIRViewMeasure
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra.IsIntegral (ZMod p) Ksplit]
    [FiniteDimensional (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {M C n_F n_D : ℕ}
    {air : AIRConstraintSystem p Ksplit M C}
    {H D : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F_base : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    (setup : AIRPaperProtocol3Setup
      (p := p) (e := e) (n_F := n_F) (n_D := n_D)
      air H D g Q_F_base Q_D)
    (verifierCoins : Measure
      (AIRProtocol3VerifierCoins p e Ksplit
        (liftedProtocolQueries (p := p) (e := e) Ksplit Q_F_base) Q_D n_F n_D))
    (commitments :
      AIRLayerTwoQueryTranscript Ksplit M air.reducedDegree
          (liftedProtocolQueries (p := p) (e := e) Ksplit Q_F_base) Q_D →
        AIRProtocol3OracleCommitments M air.reducedDegree)
    (w : Fin M → Polynomial (ZMod p)) :
    Measure (AIRProtocol3AIRView p e Ksplit M air.reducedDegree n_F n_D
      (liftedProtocolQueries (p := p) (e := e) Ksplit Q_F_base) Q_D) :=
  verifierCoins.bind fun coins =>
    Measure.map
      (fun transcript =>
        { commitments := commitments transcript
          verifier_coins := coins
          query_and_quotient_values := transcript })
      ((setup.implementation coins.air_challenges).h_interface.μ_transcript w)

/-- AIR masking makes the linked commitment, challenge, query, and opening law
independent of the witness. -/
theorem airProtocol3AIRViewMeasure_witness_independent
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra.IsIntegral (ZMod p) Ksplit]
    [FiniteDimensional (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {M C n_F n_D : ℕ}
    {air : AIRConstraintSystem p Ksplit M C}
    {H D : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F_base : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    (setup : AIRPaperProtocol3Setup
      (p := p) (e := e) (n_F := n_F) (n_D := n_D)
      air H D g Q_F_base Q_D)
    (verifierCoins : Measure
      (AIRProtocol3VerifierCoins p e Ksplit
        (liftedProtocolQueries (p := p) (e := e) Ksplit Q_F_base) Q_D n_F n_D))
    (commitments :
      AIRLayerTwoQueryTranscript Ksplit M air.reducedDegree
          (liftedProtocolQueries (p := p) (e := e) Ksplit Q_F_base) Q_D →
        AIRProtocol3OracleCommitments M air.reducedDegree)
    (w w' : Fin M → Polynomial (ZMod p)) :
    airProtocol3AIRViewMeasure setup verifierCoins commitments w =
      airProtocol3AIRViewMeasure setup verifierCoins commitments w' := by
  apply Measure.bind_congr_right
  filter_upwards [] with coins
  let assemble :
      AIRLayerTwoQueryTranscript Ksplit M air.reducedDegree
          (liftedProtocolQueries (p := p) (e := e) Ksplit Q_F_base) Q_D →
        AIRProtocol3AIRView p e Ksplit M air.reducedDegree n_F n_D
          (liftedProtocolQueries (p := p) (e := e) Ksplit Q_F_base) Q_D :=
    fun transcript =>
        { commitments := commitments transcript
          verifier_coins := coins
          query_and_quotient_values := transcript }
  exact congrArg (Measure.map assemble)
    ((setup.implementation coins.air_challenges).h_interface
      |>.h_transcript_witness_independent w w')

/-- Honest full-view law. Protocol 2 is sampled conditionally on the exact AIR
view, which retains the protocol's shared commitments and transcript order. -/
noncomputable def airProtocol3FullHonestViewMeasure
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra.IsIntegral (ZMod p) Ksplit]
    [FiniteDimensional (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {M C n_F n_D h : ℕ}
    {air : AIRConstraintSystem p Ksplit M C}
    {H D : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F_base : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    (setup : AIRPaperProtocol3Setup
      (p := p) (e := e) (n_F := n_F) (n_D := n_D)
      air H D g Q_F_base Q_D)
    (verifierCoins : Measure
      (AIRProtocol3VerifierCoins p e Ksplit
        (liftedProtocolQueries (p := p) (e := e) Ksplit Q_F_base) Q_D n_F n_D))
    (commitments :
      AIRLayerTwoQueryTranscript Ksplit M air.reducedDegree
          (liftedProtocolQueries (p := p) (e := e) Ksplit Q_F_base) Q_D →
        AIRProtocol3OracleCommitments M air.reducedDegree)
    (w : Fin M → Polynomial (ZMod p))
    (batchPart :
      AIRProtocol3AIRView p e Ksplit M air.reducedDegree n_F n_D
          (liftedProtocolQueries (p := p) (e := e) Ksplit Q_F_base) Q_D →
        Polynomial (GaloisField p e))
    (decomp : Protocol2FRIDecomposition p e h) :
    Measure (AIRProtocol3FullVerifierView p e Ksplit M air.reducedDegree n_F n_D
      (liftedProtocolQueries (p := p) (e := e) Ksplit Q_F_base) Q_D) :=
  (airProtocol3AIRViewMeasure setup verifierCoins commitments w).bind fun airView =>
    Measure.map
      (fun protocol2 => { air_view := airView, protocol2_transcript := protocol2 })
      (protocol2FRIViewProbabilityMeasure (H := H) Q_D (batchPart airView) decomp)

/-- One witness-free simulator for the complete Protocol 3 view. It samples the
same verifier coins, uses the zero-witness AIR law, and runs Protocol 2 as a
continuation of the simulated AIR view. -/
noncomputable def airProtocol3FullSimulatorViewMeasure
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra.IsIntegral (ZMod p) Ksplit]
    [FiniteDimensional (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {M C n_F n_D h : ℕ}
    {air : AIRConstraintSystem p Ksplit M C}
    {H D : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F_base : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    (setup : AIRPaperProtocol3Setup
      (p := p) (e := e) (n_F := n_F) (n_D := n_D)
      air H D g Q_F_base Q_D)
    (verifierCoins : Measure
      (AIRProtocol3VerifierCoins p e Ksplit
        (liftedProtocolQueries (p := p) (e := e) Ksplit Q_F_base) Q_D n_F n_D))
    (commitments :
      AIRLayerTwoQueryTranscript Ksplit M air.reducedDegree
          (liftedProtocolQueries (p := p) (e := e) Ksplit Q_F_base) Q_D →
        AIRProtocol3OracleCommitments M air.reducedDegree)
    (batchPart :
      AIRProtocol3AIRView p e Ksplit M air.reducedDegree n_F n_D
          (liftedProtocolQueries (p := p) (e := e) Ksplit Q_F_base) Q_D →
        Polynomial (GaloisField p e))
    (decomp : Protocol2FRIDecomposition p e h) :
    Measure (AIRProtocol3FullVerifierView p e Ksplit M air.reducedDegree n_F n_D
      (liftedProtocolQueries (p := p) (e := e) Ksplit Q_F_base) Q_D) :=
  (airProtocol3AIRViewMeasure setup verifierCoins commitments (fun _ => 0)).bind
    fun airView =>
      Measure.map
        (fun protocol2 => { air_view := airView, protocol2_transcript := protocol2 })
        (protocol2FRIViewProbabilityMeasure (H := H) Q_D (batchPart airView) decomp)

/-- Theorem 6 at the scope stated in the paper: Protocol 3 followed by Protocol
2 is perfect honest-verifier zero-knowledge. The public theorem equates the
complete honest view with one simulator whose inputs contain no witness. -/
-- span: paper=thm:zk:air
theorem theorem6_protocol3_hvzk
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra.IsIntegral (ZMod p) Ksplit]
    [FiniteDimensional (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {M C n_F n_D h : ℕ}
    {air : AIRConstraintSystem p Ksplit M C}
    {H D : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F_base : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    (setup : AIRPaperProtocol3Setup
      (p := p) (e := e) (n_F := n_F) (n_D := n_D)
      air H D g Q_F_base Q_D)
    (verifierCoins : Measure
      (AIRProtocol3VerifierCoins p e Ksplit
        (liftedProtocolQueries (p := p) (e := e) Ksplit Q_F_base) Q_D n_F n_D))
    (commitments :
      AIRLayerTwoQueryTranscript Ksplit M air.reducedDegree
          (liftedProtocolQueries (p := p) (e := e) Ksplit Q_F_base) Q_D →
        AIRProtocol3OracleCommitments M air.reducedDegree)
    (w : Fin M → Polynomial (ZMod p))
    (batchPart :
      AIRProtocol3AIRView p e Ksplit M air.reducedDegree n_F n_D
          (liftedProtocolQueries (p := p) (e := e) Ksplit Q_F_base) Q_D →
        Polynomial (GaloisField p e))
    (decomp : Protocol2FRIDecomposition p e h)
    (_h_upper : 2 * air.reducedDegree * (e * n_F + n_D) + n_D ≤ H.card) :
    airProtocol3FullSimulatorViewMeasure
        setup verifierCoins commitments batchPart decomp =
      airProtocol3FullHonestViewMeasure
        setup verifierCoins commitments w batchPart decomp := by
  unfold airProtocol3FullSimulatorViewMeasure airProtocol3FullHonestViewMeasure
  rw [airProtocol3AIRViewMeasure_witness_independent
    setup verifierCoins commitments (fun _ => 0) w]

end AIRZKProof

end ZkStarks
