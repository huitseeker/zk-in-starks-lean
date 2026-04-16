import ZkStarks.Lemmas.AIRSampling

/-! # AIR FRI and Fiat-Shamir Soundness Interfaces

This module instantiates the two remaining error slots from `AIRSampling`:

- `ε_fri`, via an explicit FRI low-degree-test parameter surface;
- `ε_fiatShamir`, via a random-oracle / Fiat-Shamir parameter surface, with a
  zero-error specialization for the interactive IOP model.

The low-level FRI proximity theorem and random-oracle programmability theorem are not
present elsewhere in this repository. They are therefore represented here as precise
probabilistic-implication obligations with concrete error formulas, not as fake proofs.
-/

noncomputable section
open scoped ENNReal
open MeasureTheory

namespace ZkStarks

/-- Parameters for the FRI low-degree-test soundness bound used by AIR Layer 2.

`proximityError` is the per-query probability of missing the claimed distance from the
Reed-Solomon code. The algebraic term accounts for bad folding/challenge events over the
FRI challenge field. -/
structure AIRFRISoundnessParameters where
  foldingArity : ℕ
  rounds : ℕ
  queryRepetitions : ℕ
  challengeFieldCard : ℕ
  batchedQuotientComponents : ℕ
  proximityError : ℝ≥0∞

namespace AIRFRISoundnessParameters

/-- Algebraic bad-challenge term for FRI folding and batched quotient components. -/
def algebraicChallengeError (params : AIRFRISoundnessParameters) : ℝ≥0∞ :=
  ((params.rounds * params.foldingArity + params.batchedQuotientComponents : ℕ) : ℝ≥0∞) /
    (params.challengeFieldCard : ℝ≥0∞)

/-- Query-repetition term for FRI low-degree testing. -/
def queryError (params : AIRFRISoundnessParameters) : ℝ≥0∞ :=
  params.proximityError ^ params.queryRepetitions

/-- FRI soundness error used to instantiate `AIRProtocolSoundnessBudget.ε_fri`. -/
def error (params : AIRFRISoundnessParameters) : ℝ≥0∞ :=
  params.queryError + params.algebraicChallengeError

end AIRFRISoundnessParameters

/-- Events for applying a FRI low-degree-test soundness theorem to AIR transcripts. -/
structure AIRFRISoundnessEvents (Ω : Type*) where
  queriesGood : Set Ω
  friLowDegreeSound : Set Ω

/-- FRI soundness theorem surface.

An implementation of the FRI verifier/prover layer should prove `h_fri_sound`; this module
then plugs its concrete error formula into the AIR protocol soundness budget. -/
structure AIRFRISoundnessAssumptions
    {Ω : Type*}
    [MeasurableSpace Ω]
    (μ : Measure Ω) where
  events : AIRFRISoundnessEvents Ω
  params : AIRFRISoundnessParameters
  h_fri_sound :
    ZkStarks.Prob.ProbImpEv μ events.queriesGood events.friLowDegreeSound params.error

/-- Parameters for Fiat-Shamir / random-oracle soundness.

This captures the standard split: transcript collision/programming failures plus bad
structured challenges. In the interactive IOP model both terms can be set to zero. -/
structure AIRFiatShamirSoundnessParameters where
  hashQueries : ℕ
  challengeSpaceCard : ℕ
  badChallengeBound : ℕ

namespace AIRFiatShamirSoundnessParameters

/-- Birthday-style collision/programming term for the transcript oracle. -/
def collisionError (params : AIRFiatShamirSoundnessParameters) : ℝ≥0∞ :=
  ((params.hashQueries * params.hashQueries : ℕ) : ℝ≥0∞) /
    (params.challengeSpaceCard : ℝ≥0∞)

/-- Probability of landing in a structured bad challenge set. -/
def structuredChallengeError (params : AIRFiatShamirSoundnessParameters) : ℝ≥0∞ :=
  (params.badChallengeBound : ℝ≥0∞) / (params.challengeSpaceCard : ℝ≥0∞)

/-- Fiat-Shamir error used to instantiate `AIRProtocolSoundnessBudget.ε_fiatShamir`. -/
def error (params : AIRFiatShamirSoundnessParameters) : ℝ≥0∞ :=
  params.collisionError + params.structuredChallengeError

/-- Interactive IOP specialization: no Fiat-Shamir transform is applied. -/
def interactive : AIRFiatShamirSoundnessParameters where
  hashQueries := 0
  challengeSpaceCard := 1
  badChallengeBound := 0

lemma interactive_error_zero :
    interactive.error = 0 := by
  simp [error, collisionError, structuredChallengeError, interactive]

end AIRFiatShamirSoundnessParameters

/-- Events for the Fiat-Shamir / random-oracle reduction. -/
structure AIRFiatShamirSoundnessEvents (Ω : Type*) where
  friLowDegreeSound : Set Ω
  transcriptCollisionFree : Set Ω
  challengesUnstructured : Set Ω
  extractable : Set Ω

/-- Fiat-Shamir soundness theorem surface.

The deterministic reduction says that if the FRI-sound transcript has no transcript
collision and no structured bad challenge, extraction succeeds. The two probabilistic
fields quantify the random-oracle bad events. -/
structure AIRFiatShamirSoundnessAssumptions
    {Ω : Type*}
    [MeasurableSpace Ω]
    (μ : Measure Ω) where
  events : AIRFiatShamirSoundnessEvents Ω
  params : AIRFiatShamirSoundnessParameters
  h_collision :
    ZkStarks.Prob.ProbImpEv μ events.friLowDegreeSound events.transcriptCollisionFree
      params.collisionError
  h_structured :
    ZkStarks.Prob.ProbImpEv μ events.friLowDegreeSound events.challengesUnstructured
      params.structuredChallengeError
  h_reduction :
    events.friLowDegreeSound ∩
      (events.transcriptCollisionFree ∩ events.challengesUnstructured) ⊆ events.extractable

namespace AIRFiatShamirSoundnessAssumptions

/-- Fiat-Shamir soundness with the explicit random-oracle error formula. -/
theorem combined
    {Ω : Type*}
    [MeasurableSpace Ω]
    {μ : Measure Ω}
    (assumptions : AIRFiatShamirSoundnessAssumptions μ) :
    ZkStarks.Prob.ProbImpEv μ assumptions.events.friLowDegreeSound
      assumptions.events.extractable assumptions.params.error := by
  have h_good :
      ZkStarks.Prob.ProbImpEv μ assumptions.events.friLowDegreeSound
        (assumptions.events.transcriptCollisionFree ∩ assumptions.events.challengesUnstructured)
        (assumptions.params.collisionError + assumptions.params.structuredChallengeError) :=
    ZkStarks.Prob.inter_right assumptions.h_collision assumptions.h_structured
  exact ZkStarks.Prob.weaken_right_on
    (by simpa [AIRFiatShamirSoundnessParameters.error] using h_good)
    assumptions.h_reduction

/-- Interactive IOP specialization: the Fiat-Shamir error is exactly zero. -/
def interactive
    {Ω : Type*}
    [MeasurableSpace Ω]
    (μ : Measure Ω)
    (friLowDegreeSound extractable : Set Ω)
    (h_extract : friLowDegreeSound ⊆ extractable) :
    AIRFiatShamirSoundnessAssumptions μ where
  events :=
    { friLowDegreeSound := friLowDegreeSound
      transcriptCollisionFree := Set.univ
      challengesUnstructured := Set.univ
      extractable := extractable }
  params := AIRFiatShamirSoundnessParameters.interactive
  h_collision := by
    simpa [AIRFiatShamirSoundnessParameters.interactive_error_zero,
      AIRFiatShamirSoundnessParameters.interactive,
      AIRFiatShamirSoundnessParameters.collisionError] using
      (ZkStarks.Prob.of_subset (μ := μ) (A := friLowDegreeSound) (B := Set.univ)
        (Set.subset_univ _))
  h_structured := by
    simpa [AIRFiatShamirSoundnessParameters.interactive_error_zero,
      AIRFiatShamirSoundnessParameters.interactive,
      AIRFiatShamirSoundnessParameters.structuredChallengeError] using
      (ZkStarks.Prob.of_subset (μ := μ) (A := friLowDegreeSound) (B := Set.univ)
        (Set.subset_univ _))
  h_reduction := by
    intro ω hω
    exact h_extract hω.1

theorem interactive_combined_zero
    {Ω : Type*}
    [MeasurableSpace Ω]
    {μ : Measure Ω}
    {friLowDegreeSound extractable : Set Ω}
    (h_extract : friLowDegreeSound ⊆ extractable) :
    ZkStarks.Prob.ProbImpEv μ friLowDegreeSound extractable 0 := by
  exact ZkStarks.Prob.of_subset h_extract

end AIRFiatShamirSoundnessAssumptions

/-- Assemble AIR protocol soundness from query sampling, FRI, and Fiat-Shamir surfaces. -/
def AIRProtocolSoundnessAssumptions.ofFRIAndFiatShamir
    {Ω : Type*}
    [MeasurableSpace Ω]
    {μ : Measure Ω}
    (query : AIRQuerySamplingSoundnessAssumptions μ)
    (fri : AIRFRISoundnessAssumptions μ)
    (fiatShamir : AIRFiatShamirSoundnessAssumptions μ)
    (h_fri_query :
      fri.events.queriesGood = AIRQuerySamplingSoundnessEvents.queriesGood query.events)
    (h_fs_fri :
      fiatShamir.events.friLowDegreeSound = fri.events.friLowDegreeSound) :
    AIRProtocolSoundnessAssumptions μ where
  events :=
    { query := query.events
      friLowDegreeSound := fri.events.friLowDegreeSound
      extractable := fiatShamir.events.extractable }
  budget :=
    { query := query.budget
      ε_fri := fri.params.error
      ε_fiatShamir := fiatShamir.params.error }
  h_query := query
  h_query_events := rfl
  h_query_budget := rfl
  h_fri := by
    simpa [h_fri_query] using fri.h_fri_sound
  h_fiatShamir := by
    simpa [h_fs_fri] using AIRFiatShamirSoundnessAssumptions.combined fiatShamir

/-- Combined AIR soundness after instantiating `ε_fri` and `ε_fiatShamir`. -/
theorem air_protocol_soundness_from_fri_and_fiat_shamir
    {Ω : Type*}
    [MeasurableSpace Ω]
    {μ : Measure Ω}
    (query : AIRQuerySamplingSoundnessAssumptions μ)
    (fri : AIRFRISoundnessAssumptions μ)
    (fiatShamir : AIRFiatShamirSoundnessAssumptions μ)
    (h_fri_query :
      fri.events.queriesGood = AIRQuerySamplingSoundnessEvents.queriesGood query.events)
    (h_fs_fri :
      fiatShamir.events.friLowDegreeSound = fri.events.friLowDegreeSound) :
    ZkStarks.Prob.ProbImpEv μ query.events.accepts fiatShamir.events.extractable
      ({ query := query.budget
         ε_fri := fri.params.error
         ε_fiatShamir := fiatShamir.params.error } :
        AIRProtocolSoundnessBudget).total := by
  exact AIRProtocolSoundnessAssumptions.combined
    (AIRProtocolSoundnessAssumptions.ofFRIAndFiatShamir
      query fri fiatShamir h_fri_query h_fs_fri)

/-- Interactive IOP version of the assembled soundness theorem, with `ε_fiatShamir = 0`. -/
theorem air_protocol_soundness_interactive
    {Ω : Type*}
    [MeasurableSpace Ω]
    {μ : Measure Ω}
    (query : AIRQuerySamplingSoundnessAssumptions μ)
    (fri : AIRFRISoundnessAssumptions μ)
    (extractable : Set Ω)
    (h_fri_query :
      fri.events.queriesGood = AIRQuerySamplingSoundnessEvents.queriesGood query.events)
    (h_extract : fri.events.friLowDegreeSound ⊆ extractable) :
    ZkStarks.Prob.ProbImpEv μ query.events.accepts extractable
      ({ query := query.budget
         ε_fri := fri.params.error
         ε_fiatShamir := 0 } :
        AIRProtocolSoundnessBudget).total := by
  have h_query :=
    AIRQuerySamplingSoundnessAssumptions.combined query
  have h_fri :
      ZkStarks.Prob.ProbImpEv μ
        (AIRQuerySamplingSoundnessEvents.queriesGood query.events)
        fri.events.friLowDegreeSound fri.params.error := by
    simpa [h_fri_query] using fri.h_fri_sound
  have h_to_fri :
      ZkStarks.Prob.ProbImpEv μ query.events.accepts fri.events.friLowDegreeSound
        (query.budget.total + fri.params.error) :=
    ZkStarks.Prob.chain h_query h_fri
  have h_extract0 :
      ZkStarks.Prob.ProbImpEv μ fri.events.friLowDegreeSound extractable 0 :=
    ZkStarks.Prob.of_subset h_extract
  have h_all :
      ZkStarks.Prob.ProbImpEv μ query.events.accepts extractable
        ((query.budget.total + fri.params.error) + 0) :=
    ZkStarks.Prob.chain h_to_fri h_extract0
  simpa [AIRProtocolSoundnessBudget.total] using h_all

end ZkStarks
