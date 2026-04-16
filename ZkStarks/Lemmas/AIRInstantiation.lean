import ZkStarks.Lemmas.AIRExtraction
import ZkStarks.Prob.Uniform

/-! # Concrete AIR Instantiation Surfaces

This module is the concrete handoff layer for the remaining cryptographic engineering:

- FRI proximity profiles are converted into `AIRFRISoundnessParameters`.
- A concrete FRI transcript extractor implementation is converted into the generic
  `AIRFRILayerTwoExtractor` used by knowledge extraction.
- Random-oracle / Fiat-Shamir profiles are converted into `AIRFiatShamirSoundnessParameters`.
- Named 80/128/256-bit parameter-selection constructors record the exact numeric
  inequalities required to finish concrete deployments.

The repository still does not include a full FRI low-degree-test implementation or a
formal model of Blake3/SHA3. Accordingly, this file provides executable data plumbing and
precise proof obligations, not fake cryptographic proofs.
-/

noncomputable section
open scoped ENNReal
open MeasureTheory

namespace ZkStarks

/-- Reed-Solomon distance data for one concrete FRI oracle domain. -/
structure AIRReedSolomonDistanceProfile (F : Type*) [Field F] [DecidableEq F] where
  domainSize : ℕ
  degreeBound : ℕ
  evaluationPoints : Fin domainSize → F
  h_domain_nonzero : domainSize ≠ 0
  h_degree_lt_domain : degreeBound < domainSize
  h_degree_le_domain : degreeBound ≤ domainSize
  h_eval_injective : Function.Injective evaluationPoints

namespace AIRReedSolomonDistanceProfile

/-- Minimum distance lower bound from the repository's Reed-Solomon distance lemma. -/
def minimumDistanceLowerBound
    {F : Type*}
    [Field F]
    [DecidableEq F]
    (profile : AIRReedSolomonDistanceProfile F) : ℕ :=
  profile.domainSize - profile.degreeBound + 1

/-- The existing Reed-Solomon matrix distance theorem instantiated for a profile. -/
theorem reedSolomonDistance
    {F : Type*}
    [Field F]
    [DecidableEq F]
    (profile : AIRReedSolomonDistanceProfile F) :
    ZkStarks.Prob.codeHasDistanceAtLeast
      (ZkStarks.Prob.reedSolomonMatrix (m := profile.domainSize)
        (n := profile.degreeBound) profile.evaluationPoints)
      profile.minimumDistanceLowerBound :=
  ZkStarks.Prob.reed_solomon_distance
    profile.h_degree_le_domain profile.evaluationPoints profile.h_eval_injective

end AIRReedSolomonDistanceProfile

/-- A FRI proximity profile in the usual parameter language.

The field `proximityNumerator / proximityDenominator` is the per-query probability that a
bad word survives one query, after the low-level FRI proximity theorem has supplied the
relevant Reed-Solomon distance estimate. -/
structure AIRFRIProximityProfile where
  domainSize : ℕ
  degreeBound : ℕ
  foldingArity : ℕ
  rounds : ℕ
  queryRepetitions : ℕ
  challengeFieldCard : ℕ
  batchedQuotientComponents : ℕ
  proximityNumerator : ℕ
  proximityDenominator : ℕ
  h_domain_nonzero : domainSize ≠ 0
  h_degree_lt_domain : degreeBound < domainSize
  h_challengeField_nonzero : challengeFieldCard ≠ 0
  h_proximityDenominator_nonzero : proximityDenominator ≠ 0

/-- Concrete FRI proximity data sourced from a Reed-Solomon distance profile.

The distance theorem is formalized; the remaining FRI-specific theorem is the conversion
from this distance profile to a per-query proximity fraction. -/
structure AIRFRIReedSolomonProximityProfile (F : Type*) [Field F] [DecidableEq F] where
  rsProfile : AIRReedSolomonDistanceProfile F
  foldingArity : ℕ
  rounds : ℕ
  queryRepetitions : ℕ
  challengeFieldCard : ℕ
  batchedQuotientComponents : ℕ
  proximityNumerator : ℕ
  proximityDenominator : ℕ
  h_challengeField_nonzero : challengeFieldCard ≠ 0
  h_proximityDenominator_nonzero : proximityDenominator ≠ 0
  /-- Basic sanity obligation for the declared per-query proximity fraction.

  This is not the full FRI proximity theorem.  The cryptographic theorem must still justify
  that this fraction is the correct one for the Reed-Solomon distance profile. -/
  h_proximityFraction_le_one : proximityNumerator ≤ proximityDenominator

namespace AIRFRIReedSolomonProximityProfile

/-- Forget the Reed-Solomon witness data and expose the generic AIR FRI profile. -/
def toFRIProximityProfile
    {F : Type*}
    [Field F]
    [DecidableEq F]
    (profile : AIRFRIReedSolomonProximityProfile F) :
    AIRFRIProximityProfile where
  domainSize := profile.rsProfile.domainSize
  degreeBound := profile.rsProfile.degreeBound
  foldingArity := profile.foldingArity
  rounds := profile.rounds
  queryRepetitions := profile.queryRepetitions
  challengeFieldCard := profile.challengeFieldCard
  batchedQuotientComponents := profile.batchedQuotientComponents
  proximityNumerator := profile.proximityNumerator
  proximityDenominator := profile.proximityDenominator
  h_domain_nonzero := profile.rsProfile.h_domain_nonzero
  h_degree_lt_domain := profile.rsProfile.h_degree_lt_domain
  h_challengeField_nonzero := profile.h_challengeField_nonzero
  h_proximityDenominator_nonzero := profile.h_proximityDenominator_nonzero

end AIRFRIReedSolomonProximityProfile

namespace AIRFRIProximityProfile

/-- Per-query FRI proximity error from the profile's distance estimate. -/
def proximityError (profile : AIRFRIProximityProfile) : ℝ≥0∞ :=
  (profile.proximityNumerator : ℝ≥0∞) / (profile.proximityDenominator : ℝ≥0∞)

/-- Convert the proximity profile to the AIR soundness-budget parameters. -/
def toSoundnessParameters (profile : AIRFRIProximityProfile) :
    AIRFRISoundnessParameters where
  foldingArity := profile.foldingArity
  rounds := profile.rounds
  queryRepetitions := profile.queryRepetitions
  challengeFieldCard := profile.challengeFieldCard
  batchedQuotientComponents := profile.batchedQuotientComponents
  proximityError := profile.proximityError

lemma toSoundnessParameters_error (profile : AIRFRIProximityProfile) :
    profile.toSoundnessParameters.error =
      profile.proximityError ^ profile.queryRepetitions +
        (((profile.rounds * profile.foldingArity + profile.batchedQuotientComponents : ℕ) :
            ℝ≥0∞) / (profile.challengeFieldCard : ℝ≥0∞)) := by
  rfl

end AIRFRIProximityProfile

/-- FRI proximity theorem obligation instantiated with a concrete profile. -/
structure AIRFRIProximitySoundness
    {Ω : Type*}
    [MeasurableSpace Ω]
    (μ : Measure Ω) where
  events : AIRFRISoundnessEvents Ω
  profile : AIRFRIProximityProfile
  h_sound :
    ZkStarks.Prob.ProbImpEv μ events.queriesGood events.friLowDegreeSound
      profile.toSoundnessParameters.error

namespace AIRFRIProximitySoundness

/-- Convert a concrete proximity theorem into the generic FRI soundness assumptions. -/
def toFRISoundnessAssumptions
    {Ω : Type*}
    [MeasurableSpace Ω]
    {μ : Measure Ω}
    (fri : AIRFRIProximitySoundness μ) :
    AIRFRISoundnessAssumptions μ where
  events := fri.events
  params := fri.profile.toSoundnessParameters
  h_fri_sound := fri.h_sound

end AIRFRIProximitySoundness

/-- Concrete implementation-facing FRI extractor API.

The implementation provides the actual transcript parser/reconstructor. This wrapper turns
that implementation into the generic `AIRFRILayerTwoExtractor` required by
`AIRExtraction`. -/
structure AIRFRIExtractorImplementation
    {p : ℕ}
    [Fact p.Prime]
    {K : Type*}
    [Field K]
    [DecidableEq K]
    [Algebra (ZMod p) K]
    {M C : ℕ}
    {air : AIRConstraintSystem p K M C}
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {w : Fin M → Polynomial (ZMod p)}
    {challenges : AIRChallenges K}
    {qw : AIRQuotientWitness (K := K) air H g w challenges}
    {Q_F : Finset K}
    {Q_D : Finset (ZMod p)}
    (det : AIRTranscriptDeterminedByBarWitnessValues
      (K := K) air H g w challenges qw Q_F Q_D)
    (Transcript : Type*) where
  successful : Transcript → Prop
  quotientDegreeBound : ℕ
  extractQbarWitnessValues : Transcript → det.Qbar → WitnessValueVector K M
  extractQuotientComponents : Transcript → Fin air.reducedDegree → Polynomial K
  h_extracts_qbar_on_success :
    ∀ τ, successful τ →
      extractQbarWitnessValues τ = fun z => witnessEvalAt (K := K) w z.1
  h_quotient_low_degree_on_success :
    ∀ τ, successful τ →
      ∀ j : Fin air.reducedDegree,
        (extractQuotientComponents τ j).natDegree < quotientDegreeBound

namespace AIRFRIExtractorImplementation

/-- Output value assembled by a concrete FRI extractor implementation. -/
def output
    {p : ℕ}
    [Fact p.Prime]
    {K : Type*}
    [Field K]
    [DecidableEq K]
    [Algebra (ZMod p) K]
    {M C : ℕ}
    {air : AIRConstraintSystem p K M C}
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {w : Fin M → Polynomial (ZMod p)}
    {challenges : AIRChallenges K}
    {qw : AIRQuotientWitness (K := K) air H g w challenges}
    {Q_F : Finset K}
    {Q_D : Finset (ZMod p)}
    {det : AIRTranscriptDeterminedByBarWitnessValues
      (K := K) air H g w challenges qw Q_F Q_D}
    {Transcript : Type*}
    (impl : AIRFRIExtractorImplementation det Transcript)
    (τ : Transcript) :
    AIRFRIExtractorOutput det where
  qbarWitnessValues := impl.extractQbarWitnessValues τ
  quotientComponents := impl.extractQuotientComponents τ

/-- Convert a concrete FRI extractor implementation to the generic Layer 2 extractor. -/
def toLayerTwoExtractor
    {p : ℕ}
    [Fact p.Prime]
    {K : Type*}
    [Field K]
    [DecidableEq K]
    [Algebra (ZMod p) K]
    {M C : ℕ}
    {air : AIRConstraintSystem p K M C}
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {w : Fin M → Polynomial (ZMod p)}
    {challenges : AIRChallenges K}
    {qw : AIRQuotientWitness (K := K) air H g w challenges}
    {Q_F : Finset K}
    {Q_D : Finset (ZMod p)}
    {det : AIRTranscriptDeterminedByBarWitnessValues
      (K := K) air H g w challenges qw Q_F Q_D}
    {Transcript : Type*}
    (impl : AIRFRIExtractorImplementation det Transcript) :
    AIRFRILayerTwoExtractor det Transcript where
  successful := impl.successful
  quotientDegreeBound := impl.quotientDegreeBound
  extract := impl.output
  h_extracts_qbar_on_success := by
    intro τ hτ
    exact impl.h_extracts_qbar_on_success τ hτ
  h_quotient_low_degree_on_success := by
    intro τ hτ j
    exact impl.h_quotient_low_degree_on_success τ hτ j

end AIRFRIExtractorImplementation

/-- Hash families currently tracked by the Fiat-Shamir accounting surface. -/
inductive AIRHashFamily where
  | blake3
  | sha3
  | abstract
  deriving DecidableEq, Repr

/-- Random-oracle profile for non-interactive Fiat-Shamir deployments. -/
structure AIRRandomOracleProfile where
  hashFamily : AIRHashFamily
  outputBits : ℕ
  hashQueries : ℕ
  badChallengeBound : ℕ

namespace AIRRandomOracleProfile

/-- Challenge-space size induced by the hash output length. -/
def challengeSpaceCard (profile : AIRRandomOracleProfile) : ℕ :=
  2 ^ profile.outputBits

/-- Convert a random-oracle profile to Fiat-Shamir soundness parameters. -/
def toFiatShamirParameters (profile : AIRRandomOracleProfile) :
    AIRFiatShamirSoundnessParameters where
  hashQueries := profile.hashQueries
  challengeSpaceCard := profile.challengeSpaceCard
  badChallengeBound := profile.badChallengeBound

/-- Blake3 with 256-bit output, represented as a random-oracle profile.

This is a parameter-accounting profile only; no Blake3 cryptanalysis is formalized here. -/
def blake3_256 (hashQueries badChallengeBound : ℕ) : AIRRandomOracleProfile where
  hashFamily := AIRHashFamily.blake3
  outputBits := 256
  hashQueries := hashQueries
  badChallengeBound := badChallengeBound

/-- SHA3 with 256-bit output, represented as a random-oracle profile. -/
def sha3_256 (hashQueries badChallengeBound : ℕ) : AIRRandomOracleProfile where
  hashFamily := AIRHashFamily.sha3
  outputBits := 256
  hashQueries := hashQueries
  badChallengeBound := badChallengeBound

/-- SHA3 with 512-bit output, represented as a random-oracle profile. -/
def sha3_512 (hashQueries badChallengeBound : ℕ) : AIRRandomOracleProfile where
  hashFamily := AIRHashFamily.sha3
  outputBits := 512
  hashQueries := hashQueries
  badChallengeBound := badChallengeBound

end AIRRandomOracleProfile

/-- Standard concrete security levels tracked by the parameter-selection layer. -/
inductive AIRStandardSecurityLevel where
  | bits80
  | bits128
  | bits256
  deriving DecidableEq, Repr

namespace AIRStandardSecurityLevel

/-- Numeric security parameter for a standard level. -/
def bits : AIRStandardSecurityLevel → ℕ
  | bits80 => 80
  | bits128 => 128
  | bits256 => 256

end AIRStandardSecurityLevel

/-
Parameter constants for Goldilocks-style deployments.

This records the arithmetic shape used by production STARK systems.  The repository does
not currently prove that `2^64 - 2^32 + 1` is prime, so this layer is a parameter
accounting surface rather than a `ZMod` field instantiation.
-/
namespace AIRGoldilocks

/-- The usual Goldilocks modulus `2^64 - 2^32 + 1`. -/
def modulus : ℕ :=
  2 ^ 64 - 2 ^ 32 + 1

/-- Cardinality of a degree-`extensionDegree` extension over the Goldilocks base field. -/
def fieldCard (extensionDegree : ℕ) : ℕ :=
  modulus ^ extensionDegree

/-- Trace length encoded by a power-of-two trace logarithm. -/
def traceLength (traceLog : ℕ) : ℕ :=
  2 ^ traceLog

end AIRGoldilocks

/-- Concrete Goldilocks parameter profile for the standard deployment envelope.

The nonzeroness fields are kept explicit because the current repository does not yet
instantiate the Goldilocks prime field itself. -/
structure AIRGoldilocksParameterProfile where
  extensionDegree : ℕ
  traceLog : ℕ
  reducedDegree : ℕ
  deepQueries : ℕ
  friQueries : ℕ
  h_extensionDegree_supported : extensionDegree = 2 ∨ extensionDegree = 3
  h_traceLog_supported : 20 ≤ traceLog ∧ traceLog ≤ 24
  h_field_nonzero : AIRGoldilocks.fieldCard extensionDegree ≠ 0
  h_trace_nonzero : AIRGoldilocks.traceLength traceLog ≠ 0
  h_reducedDegree_nonzero : reducedDegree ≠ 0

namespace AIRGoldilocksParameterProfile

/-- Field cardinality induced by the Goldilocks extension-degree choice. -/
def fieldCard (profile : AIRGoldilocksParameterProfile) : ℕ :=
  AIRGoldilocks.fieldCard profile.extensionDegree

/-- Trace length induced by the supported power-of-two trace logarithm. -/
def traceLength (profile : AIRGoldilocksParameterProfile) : ℕ :=
  AIRGoldilocks.traceLength profile.traceLog

end AIRGoldilocksParameterProfile

namespace AIRConcreteParameterSelection

/-- Build a concrete parameter selection from a FRI proximity profile and random-oracle
profile. -/
def ofProfiles
    (securityParameter fieldCard traceLength reducedDegree deepQueries friQueries : ℕ)
    (queryBudget : AIRQuerySamplingSoundnessBudget)
    (friProfile : AIRFRIProximityProfile)
    (randomOracle : AIRRandomOracleProfile)
    (h_field_nonzero : fieldCard ≠ 0)
    (h_trace_nonzero : traceLength ≠ 0)
    (h_reducedDegree_nonzero : reducedDegree ≠ 0)
    (h_secure :
      ({ query := queryBudget
         ε_fri := friProfile.toSoundnessParameters.error
         ε_fiatShamir := randomOracle.toFiatShamirParameters.error } :
        AIRProtocolSoundnessBudget).total ≤ twoPowerSecurityTarget securityParameter) :
    AIRConcreteParameterSelection where
  securityParameter := securityParameter
  fieldCard := fieldCard
  traceLength := traceLength
  reducedDegree := reducedDegree
  deepQueries := deepQueries
  friQueries := friQueries
  queryBudget := queryBudget
  friParams := friProfile.toSoundnessParameters
  fiatShamirParams := randomOracle.toFiatShamirParameters
  h_field_nonzero := h_field_nonzero
  h_trace_nonzero := h_trace_nonzero
  h_reducedDegree_nonzero := h_reducedDegree_nonzero
  h_secure := h_secure

/-- Build a parameter selection for one of the standard 80/128/256-bit targets. -/
def standard
    (level : AIRStandardSecurityLevel)
    (fieldCard traceLength reducedDegree deepQueries friQueries : ℕ)
    (queryBudget : AIRQuerySamplingSoundnessBudget)
    (friProfile : AIRFRIProximityProfile)
    (randomOracle : AIRRandomOracleProfile)
    (h_field_nonzero : fieldCard ≠ 0)
    (h_trace_nonzero : traceLength ≠ 0)
    (h_reducedDegree_nonzero : reducedDegree ≠ 0)
    (h_secure :
      ({ query := queryBudget
         ε_fri := friProfile.toSoundnessParameters.error
         ε_fiatShamir := randomOracle.toFiatShamirParameters.error } :
        AIRProtocolSoundnessBudget).total ≤
          twoPowerSecurityTarget (AIRStandardSecurityLevel.bits level)) :
    AIRConcreteParameterSelection :=
  ofProfiles
    (AIRStandardSecurityLevel.bits level)
    fieldCard traceLength reducedDegree deepQueries friQueries
    queryBudget friProfile randomOracle
    h_field_nonzero h_trace_nonzero h_reducedDegree_nonzero h_secure

/-- Goldilocks concrete-parameter target for a standard security level.

The remaining argument `h_secure` is the actual numeric security proof for the selected
FRI/query/random-oracle profiles. -/
def goldilocksStandard
    (level : AIRStandardSecurityLevel)
    (profile : AIRGoldilocksParameterProfile)
    (queryBudget : AIRQuerySamplingSoundnessBudget)
    (friProfile : AIRFRIProximityProfile)
    (randomOracle : AIRRandomOracleProfile)
    (h_secure :
      ({ query := queryBudget
         ε_fri := friProfile.toSoundnessParameters.error
         ε_fiatShamir := randomOracle.toFiatShamirParameters.error } :
        AIRProtocolSoundnessBudget).total ≤
          twoPowerSecurityTarget (AIRStandardSecurityLevel.bits level)) :
    AIRConcreteParameterSelection :=
  standard level
    profile.fieldCard profile.traceLength profile.reducedDegree
    profile.deepQueries profile.friQueries
    queryBudget friProfile randomOracle
    profile.h_field_nonzero profile.h_trace_nonzero profile.h_reducedDegree_nonzero
    h_secure

/-- Goldilocks 80-bit concrete-parameter target. -/
def goldilocks80
    (profile : AIRGoldilocksParameterProfile)
    (queryBudget : AIRQuerySamplingSoundnessBudget)
    (friProfile : AIRFRIProximityProfile)
    (randomOracle : AIRRandomOracleProfile)
    (h_secure :
      ({ query := queryBudget
         ε_fri := friProfile.toSoundnessParameters.error
         ε_fiatShamir := randomOracle.toFiatShamirParameters.error } :
        AIRProtocolSoundnessBudget).total ≤ twoPowerSecurityTarget 80) :
    AIRConcreteParameterSelection :=
  goldilocksStandard AIRStandardSecurityLevel.bits80
    profile queryBudget friProfile randomOracle h_secure

/-- Goldilocks 128-bit concrete-parameter target. -/
def goldilocks128
    (profile : AIRGoldilocksParameterProfile)
    (queryBudget : AIRQuerySamplingSoundnessBudget)
    (friProfile : AIRFRIProximityProfile)
    (randomOracle : AIRRandomOracleProfile)
    (h_secure :
      ({ query := queryBudget
         ε_fri := friProfile.toSoundnessParameters.error
         ε_fiatShamir := randomOracle.toFiatShamirParameters.error } :
        AIRProtocolSoundnessBudget).total ≤ twoPowerSecurityTarget 128) :
    AIRConcreteParameterSelection :=
  goldilocksStandard AIRStandardSecurityLevel.bits128
    profile queryBudget friProfile randomOracle h_secure

/-- Goldilocks 256-bit concrete-parameter target. -/
def goldilocks256
    (profile : AIRGoldilocksParameterProfile)
    (queryBudget : AIRQuerySamplingSoundnessBudget)
    (friProfile : AIRFRIProximityProfile)
    (randomOracle : AIRRandomOracleProfile)
    (h_secure :
      ({ query := queryBudget
         ε_fri := friProfile.toSoundnessParameters.error
         ε_fiatShamir := randomOracle.toFiatShamirParameters.error } :
        AIRProtocolSoundnessBudget).total ≤ twoPowerSecurityTarget 256) :
    AIRConcreteParameterSelection :=
  goldilocksStandard AIRStandardSecurityLevel.bits256
    profile queryBudget friProfile randomOracle h_secure

/-- 80-bit concrete-parameter target. -/
def target80
    (fieldCard traceLength reducedDegree deepQueries friQueries : ℕ)
    (queryBudget : AIRQuerySamplingSoundnessBudget)
    (friProfile : AIRFRIProximityProfile)
    (randomOracle : AIRRandomOracleProfile)
    (h_field_nonzero : fieldCard ≠ 0)
    (h_trace_nonzero : traceLength ≠ 0)
    (h_reducedDegree_nonzero : reducedDegree ≠ 0)
    (h_secure :
      ({ query := queryBudget
         ε_fri := friProfile.toSoundnessParameters.error
         ε_fiatShamir := randomOracle.toFiatShamirParameters.error } :
        AIRProtocolSoundnessBudget).total ≤ twoPowerSecurityTarget 80) :
    AIRConcreteParameterSelection :=
  standard AIRStandardSecurityLevel.bits80
    fieldCard traceLength reducedDegree deepQueries friQueries
    queryBudget friProfile randomOracle
    h_field_nonzero h_trace_nonzero h_reducedDegree_nonzero h_secure

/-- 128-bit concrete-parameter target. -/
def target128
    (fieldCard traceLength reducedDegree deepQueries friQueries : ℕ)
    (queryBudget : AIRQuerySamplingSoundnessBudget)
    (friProfile : AIRFRIProximityProfile)
    (randomOracle : AIRRandomOracleProfile)
    (h_field_nonzero : fieldCard ≠ 0)
    (h_trace_nonzero : traceLength ≠ 0)
    (h_reducedDegree_nonzero : reducedDegree ≠ 0)
    (h_secure :
      ({ query := queryBudget
         ε_fri := friProfile.toSoundnessParameters.error
         ε_fiatShamir := randomOracle.toFiatShamirParameters.error } :
        AIRProtocolSoundnessBudget).total ≤ twoPowerSecurityTarget 128) :
    AIRConcreteParameterSelection :=
  standard AIRStandardSecurityLevel.bits128
    fieldCard traceLength reducedDegree deepQueries friQueries
    queryBudget friProfile randomOracle
    h_field_nonzero h_trace_nonzero h_reducedDegree_nonzero h_secure

/-- 256-bit concrete-parameter target. -/
def target256
    (fieldCard traceLength reducedDegree deepQueries friQueries : ℕ)
    (queryBudget : AIRQuerySamplingSoundnessBudget)
    (friProfile : AIRFRIProximityProfile)
    (randomOracle : AIRRandomOracleProfile)
    (h_field_nonzero : fieldCard ≠ 0)
    (h_trace_nonzero : traceLength ≠ 0)
    (h_reducedDegree_nonzero : reducedDegree ≠ 0)
    (h_secure :
      ({ query := queryBudget
         ε_fri := friProfile.toSoundnessParameters.error
         ε_fiatShamir := randomOracle.toFiatShamirParameters.error } :
        AIRProtocolSoundnessBudget).total ≤ twoPowerSecurityTarget 256) :
    AIRConcreteParameterSelection :=
  standard AIRStandardSecurityLevel.bits256
    fieldCard traceLength reducedDegree deepQueries friQueries
    queryBudget friProfile randomOracle
    h_field_nonzero h_trace_nonzero h_reducedDegree_nonzero h_secure

end AIRConcreteParameterSelection

end ZkStarks
