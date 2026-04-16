import ZkStarks.Lemmas.AIRExtraction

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
