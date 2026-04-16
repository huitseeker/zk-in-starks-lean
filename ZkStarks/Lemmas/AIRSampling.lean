import ZkStarks.Lemmas.AIRSemantics
import ZkStarks.Prob.Implication

/-! # AIR Query Sampling and Soundness Bookkeeping

This module completes the executable sampling lane for the paper's AIR Layer 2 semantics.

The paper samples DEEP queries from `F \ (\bar D ∪ H)` and FRI query targets from `D`.
`AIRSemantics` refines those domains with the finite bad-base exclusions needed by the
quotient-recovery proof, and provides deterministic rejection samplers over candidate
streams. This file supplies:

- executable candidate-stream interfaces for verifier coins / Fiat-Shamir oracles;
- a bridge from those generators to `AIRQuerySamplingConditions`;
- explicit ENNReal error budgets for query sampling, FRI, and Fiat-Shamir soundness;
- union-bound theorems composing those budgets.

No cryptographic hash security is assumed here. A concrete random-oracle or Fiat-Shamir
instantiation must still prove the probabilistic implication fields below.
-/

noncomputable section
open scoped ENNReal
open MeasureTheory

namespace ZkStarks

/-- Executable source of candidate query points.

The seed can be verifier randomness in the interactive IOP, a Fiat-Shamir transcript, or a
hybrid object containing both public transcript data and external entropy. -/
structure AIRCandidateGenerator (p e : ℕ) [Fact p.Prime] [Fact (e > 0)] where
  Seed : Type*
  deepCandidate : Seed → ℕ → AIRProtocolField p e
  friCandidate : Seed → ℕ → ZMod p

namespace AIRCandidateGenerator

variable {p e : ℕ} [Fact p.Prime] [Fact (e > 0)]

/-- Finite DEEP candidate stream obtained from a generator seed. -/
def deepCandidateStream
    (gen : AIRCandidateGenerator p e)
    (seed : gen.Seed)
    (attempts : ℕ) :
    List (AIRProtocolField p e) :=
  List.ofFn (fun i : Fin attempts => gen.deepCandidate seed i)

/-- Finite FRI candidate stream obtained from a generator seed. -/
def friCandidateStream
    (gen : AIRCandidateGenerator p e)
    (seed : gen.Seed)
    (attempts : ℕ) :
    List (ZMod p) :=
  List.ofFn (fun i : Fin attempts => gen.friCandidate seed i)

end AIRCandidateGenerator

/-- Fiat-Shamir-shaped candidate oracle.

This records the executable hash-to-field interface only. Random-oracle programmability or
Fiat-Shamir security is represented later as an explicit soundness implication. -/
structure AIRFiatShamirCandidateGenerator (p e : ℕ) [Fact p.Prime] [Fact (e > 0)] where
  Transcript : Type*
  hashToDeep : Transcript → ℕ → AIRProtocolField p e
  hashToFRI : Transcript → ℕ → ZMod p

namespace AIRFiatShamirCandidateGenerator

variable {p e : ℕ} [Fact p.Prime] [Fact (e > 0)]

/-- View a Fiat-Shamir oracle as a generic candidate generator. -/
def toCandidateGenerator
    (oracle : AIRFiatShamirCandidateGenerator p e) :
    AIRCandidateGenerator p e where
  Seed := oracle.Transcript
  deepCandidate := oracle.hashToDeep
  friCandidate := oracle.hashToFRI

end AIRFiatShamirCandidateGenerator

/-- Interactive verifier-randomness candidate oracle. -/
structure AIRInteractiveCandidateGenerator (p e : ℕ) [Fact p.Prime] [Fact (e > 0)] where
  VerifierCoins : Type*
  coinToDeep : VerifierCoins → ℕ → AIRProtocolField p e
  coinToFRI : VerifierCoins → ℕ → ZMod p

namespace AIRInteractiveCandidateGenerator

variable {p e : ℕ} [Fact p.Prime] [Fact (e > 0)]

/-- View an interactive verifier coin source as a generic candidate generator. -/
def toCandidateGenerator
    (oracle : AIRInteractiveCandidateGenerator p e) :
    AIRCandidateGenerator p e where
  Seed := oracle.VerifierCoins
  deepCandidate := oracle.coinToDeep
  friCandidate := oracle.coinToFRI

end AIRInteractiveCandidateGenerator

/-- Hybrid candidate oracle: public transcript plus external entropy. -/
structure AIRHybridCandidateGenerator (p e : ℕ) [Fact p.Prime] [Fact (e > 0)] where
  PublicTranscript : Type*
  Entropy : Type*
  hybridToDeep : PublicTranscript × Entropy → ℕ → AIRProtocolField p e
  hybridToFRI : PublicTranscript × Entropy → ℕ → ZMod p

namespace AIRHybridCandidateGenerator

variable {p e : ℕ} [Fact p.Prime] [Fact (e > 0)]

/-- View a hybrid source as a generic candidate generator. -/
def toCandidateGenerator
    (oracle : AIRHybridCandidateGenerator p e) :
    AIRCandidateGenerator p e where
  Seed := oracle.PublicTranscript × oracle.Entropy
  deepCandidate := oracle.hybridToDeep
  friCandidate := oracle.hybridToFRI

end AIRHybridCandidateGenerator

/-- Instantiate query-sampling conditions from an executable candidate generator.

The generator supplies candidate streams; `AIRSemantics.air*RejectionSampler` filters them
through the paper domains and bad-base exclusions. The remaining assumptions are precisely
the algebraic root choices and reduced-degree nonzeroness already needed by the Layer 2
environment. -/
def AIRQuerySamplingConditions.ofCandidateGenerator
    {p e : ℕ}
    [Fact p.Prime]
    [Fact (e > 0)]
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (air : AIRConstraintSystem p Ksplit M C)
    (H : Finset (ZMod p))
    (D : Finset (ZMod p))
    (n_F n_D : ℕ)
    (ζ : Ksplit)
    (rootBase : ZMod p → Ksplit)
    (gen : AIRCandidateGenerator p e)
    (seed : gen.Seed)
    (deepAttempts friAttempts : ℕ)
    (roots : AIRSplittingRootChoices (p := p) Ksplit air
      (airFRIQueryRejectionSampler
        (p := p) Ksplit air.reducedDegree H D ζ rootBase n_D
        (AIRCandidateGenerator.friCandidateStream gen seed friAttempts)))
    (h_ζ : roots.ζ = ζ)
    (h_degree_base_nonzero : (air.reducedDegree : ZMod p) ≠ 0)
    (h_rootBase_eq :
      ∀ x : airFRIQueryRejectionSampler
        (p := p) Ksplit air.reducedDegree H D ζ rootBase n_D
        (AIRCandidateGenerator.friCandidateStream gen seed friAttempts),
        roots.friRootBase x = rootBase x.1) :
    AIRQuerySamplingConditions
      (p := p) (e := e) Ksplit air H
      (airDeepQueryRejectionSampler
        (p := p) (e := e) Ksplit air.reducedDegree H D ζ n_F
        (AIRCandidateGenerator.deepCandidateStream gen seed deepAttempts))
      (airFRIQueryRejectionSampler
        (p := p) Ksplit air.reducedDegree H D ζ rootBase n_D
        (AIRCandidateGenerator.friCandidateStream gen seed friAttempts))
      n_F n_D roots :=
  AIRQuerySamplingConditions.ofPaperRejectionSampler
    (p := p) (e := e) (Ksplit := Ksplit) air H D n_F n_D ζ rootBase
    (AIRCandidateGenerator.deepCandidateStream gen seed deepAttempts)
    (AIRCandidateGenerator.friCandidateStream gen seed friAttempts)
    roots h_ζ h_degree_base_nonzero h_rootBase_eq

/-- Generic finite bad-set ratio used by paper-style rejection-sampling estimates. -/
def finiteBadSetRatio (badBound universeCard : ℕ) : ℝ≥0∞ :=
  (badBound : ℝ≥0∞) / (universeCard : ℝ≥0∞)

/-- Single-query recovery-coset bad-base bound from `|bad| ≤ d * |H|`. -/
def recoveryCosetBadBaseRatio
    (d : ℕ)
    (H : Finset (ZMod p))
    (universeCard : ℕ) :
    ℝ≥0∞ :=
  finiteBadSetRatio (d * H.card) universeCard

/-- DEEP-query bad-base ratio over the protocol extension field. -/
def airDeepBadBaseRatio
    (p e : ℕ)
    [Fact p.Prime]
    [Fact (e > 0)]
    (d : ℕ)
    (H : Finset (ZMod p)) :
    ℝ≥0∞ :=
  recoveryCosetBadBaseRatio (p := p) d H (Fintype.card (AIRProtocolField p e))

/-- FRI-query bad-base ratio over the chosen FRI target domain. -/
def airFRIBadBaseRatio
    (d : ℕ)
    (H D : Finset (ZMod p)) :
    ℝ≥0∞ :=
  recoveryCosetBadBaseRatio (p := p) d H D.card

/-- Query-sampling error budget.

`ε_rejectionShortfall` accounts for the executable stream failing to contain enough accepted
candidates before the chosen attempt limits. The two bad-base terms account for the finite
excluded zones from the quotient-recovery proof. -/
structure AIRQuerySamplingSoundnessBudget where
  ε_deepBad : ℝ≥0∞
  ε_friBad : ℝ≥0∞
  ε_rejectionShortfall : ℝ≥0∞

namespace AIRQuerySamplingSoundnessBudget

/-- Total query-sampling error by a union bound. -/
def total (budget : AIRQuerySamplingSoundnessBudget) : ℝ≥0∞ :=
  budget.ε_deepBad + budget.ε_friBad + budget.ε_rejectionShortfall

/-- Paper-style query-sampling budget from the bad-base cardinality bound. -/
def fromPaperBadBaseBound
    (p e : ℕ)
    [Fact p.Prime]
    [Fact (e > 0)]
    (d : ℕ)
    (H D : Finset (ZMod p))
    (n_F n_D : ℕ)
    (ε_rejectionShortfall : ℝ≥0∞) :
    AIRQuerySamplingSoundnessBudget where
  ε_deepBad := (n_F : ℝ≥0∞) * airDeepBadBaseRatio p e d H
  ε_friBad := (n_D : ℝ≥0∞) * airFRIBadBaseRatio (p := p) d H D
  ε_rejectionShortfall := ε_rejectionShortfall

end AIRQuerySamplingSoundnessBudget

/-- Events used in the query-sampling soundness union bound. -/
structure AIRQuerySamplingSoundnessEvents (Ω : Type*) where
  accepts : Set Ω
  deepQueriesGood : Set Ω
  friQueriesGood : Set Ω
  candidateStreamsLongEnough : Set Ω

namespace AIRQuerySamplingSoundnessEvents

/-- All query-sampling side conditions needed by the Layer 2 semantics. -/
def queriesGood (events : AIRQuerySamplingSoundnessEvents Ω) : Set Ω :=
  (events.deepQueriesGood ∩ events.friQueriesGood) ∩ events.candidateStreamsLongEnough

end AIRQuerySamplingSoundnessEvents

/-- Probabilistic assumptions proving that query sampling succeeds except for the budget. -/
structure AIRQuerySamplingSoundnessAssumptions
    {Ω : Type*}
    [MeasurableSpace Ω]
    (μ : Measure Ω) where
  events : AIRQuerySamplingSoundnessEvents Ω
  budget : AIRQuerySamplingSoundnessBudget
  h_deep :
    ZkStarks.Prob.ProbImpEv μ events.accepts events.deepQueriesGood budget.ε_deepBad
  h_fri :
    ZkStarks.Prob.ProbImpEv μ events.accepts events.friQueriesGood budget.ε_friBad
  h_rejection :
    ZkStarks.Prob.ProbImpEv μ events.accepts events.candidateStreamsLongEnough
      budget.ε_rejectionShortfall

namespace AIRQuerySamplingSoundnessAssumptions

/-- Query sampling succeeds with the sum of the three explicit error terms. -/
theorem combined
    {Ω : Type*}
    [MeasurableSpace Ω]
    {μ : Measure Ω}
    (assumptions : AIRQuerySamplingSoundnessAssumptions μ) :
    ZkStarks.Prob.ProbImpEv μ assumptions.events.accepts
      (AIRQuerySamplingSoundnessEvents.queriesGood assumptions.events)
      assumptions.budget.total := by
  have h_deep_fri :
      ZkStarks.Prob.ProbImpEv μ assumptions.events.accepts
        (assumptions.events.deepQueriesGood ∩ assumptions.events.friQueriesGood)
        (assumptions.budget.ε_deepBad + assumptions.budget.ε_friBad) :=
    ZkStarks.Prob.inter_right assumptions.h_deep assumptions.h_fri
  have h_all :
      ZkStarks.Prob.ProbImpEv μ assumptions.events.accepts
        ((assumptions.events.deepQueriesGood ∩ assumptions.events.friQueriesGood) ∩
          assumptions.events.candidateStreamsLongEnough)
        ((assumptions.budget.ε_deepBad + assumptions.budget.ε_friBad) +
          assumptions.budget.ε_rejectionShortfall) :=
    ZkStarks.Prob.inter_right h_deep_fri assumptions.h_rejection
  simpa [AIRQuerySamplingSoundnessEvents.queriesGood,
    AIRQuerySamplingSoundnessBudget.total] using h_all

end AIRQuerySamplingSoundnessAssumptions

/-- End-to-end AIR soundness budget after query sampling has been isolated. -/
structure AIRProtocolSoundnessBudget where
  query : AIRQuerySamplingSoundnessBudget
  ε_fri : ℝ≥0∞
  ε_fiatShamir : ℝ≥0∞

namespace AIRProtocolSoundnessBudget

/-- Total protocol error by union-bound composition. -/
def total (budget : AIRProtocolSoundnessBudget) : ℝ≥0∞ :=
  budget.query.total + budget.ε_fri + budget.ε_fiatShamir

end AIRProtocolSoundnessBudget

/-- Events used for composing query sampling, FRI soundness, and Fiat-Shamir soundness. -/
structure AIRProtocolSoundnessEvents (Ω : Type*) where
  query : AIRQuerySamplingSoundnessEvents Ω
  friLowDegreeSound : Set Ω
  extractable : Set Ω

/-- Full soundness assumptions for the AIR protocol integration layer.

The fields deliberately separate what must come from query sampling, from FRI, and from the
Fiat-Shamir / random-oracle analysis. -/
structure AIRProtocolSoundnessAssumptions
    {Ω : Type*}
    [MeasurableSpace Ω]
    (μ : Measure Ω) where
  events : AIRProtocolSoundnessEvents Ω
  budget : AIRProtocolSoundnessBudget
  h_query : AIRQuerySamplingSoundnessAssumptions μ
  h_query_events : h_query.events = events.query
  h_query_budget : h_query.budget = budget.query
  h_fri :
    ZkStarks.Prob.ProbImpEv μ
      (AIRQuerySamplingSoundnessEvents.queriesGood events.query)
      events.friLowDegreeSound budget.ε_fri
  h_fiatShamir :
    ZkStarks.Prob.ProbImpEv μ events.friLowDegreeSound events.extractable
      budget.ε_fiatShamir

namespace AIRProtocolSoundnessAssumptions

/-- Combined AIR soundness from query sampling, FRI, and Fiat-Shamir assumptions. -/
theorem combined
    {Ω : Type*}
    [MeasurableSpace Ω]
    {μ : Measure Ω}
    (assumptions : AIRProtocolSoundnessAssumptions μ) :
    ZkStarks.Prob.ProbImpEv μ assumptions.events.query.accepts assumptions.events.extractable
      assumptions.budget.total := by
  have h_query_raw := AIRQuerySamplingSoundnessAssumptions.combined assumptions.h_query
  have h_query :
      ZkStarks.Prob.ProbImpEv μ assumptions.events.query.accepts
        (AIRQuerySamplingSoundnessEvents.queriesGood assumptions.events.query)
        assumptions.budget.query.total := by
    simpa [assumptions.h_query_events, assumptions.h_query_budget] using h_query_raw
  have h_to_fri :
      ZkStarks.Prob.ProbImpEv μ assumptions.events.query.accepts
        assumptions.events.friLowDegreeSound
        (assumptions.budget.query.total + assumptions.budget.ε_fri) :=
    ZkStarks.Prob.chain h_query assumptions.h_fri
  have h_all :
      ZkStarks.Prob.ProbImpEv μ assumptions.events.query.accepts assumptions.events.extractable
        ((assumptions.budget.query.total + assumptions.budget.ε_fri) +
          assumptions.budget.ε_fiatShamir) :=
    ZkStarks.Prob.chain h_to_fri assumptions.h_fiatShamir
  simpa [AIRProtocolSoundnessBudget.total] using h_all

end AIRProtocolSoundnessAssumptions

end ZkStarks
