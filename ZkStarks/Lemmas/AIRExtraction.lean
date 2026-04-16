import ZkStarks.Lemmas.AIRSoundness

/-! # AIR Knowledge Extraction and Concrete Parameter Selection

This module adds the final protocol-engineering surfaces above the AIR Layer 2 semantics:

- a deterministic extractor pipeline from FRI-recovered `Qbar` witness values to witness
  polynomials;
- uniqueness lemmas showing exactly where transcript determination is used;
- concrete parameter-selection records for proving
  `query.total + ε_fri + ε_fiatShamir ≤ 2^{-λ}`.

The repository still does not contain a low-level FRI extractor. That component is exposed
as `AIRFRILayerTwoExtractor`; once supplied, the knowledge extractor below is executable as
composition of the FRI extractor and the witness interpolation/recovery map.
-/

noncomputable section
open scoped ENNReal
open MeasureTheory

namespace ZkStarks

/-- The usual `2^{-λ}` security target, represented in `ℝ≥0∞`. -/
def twoPowerSecurityTarget (secParam : ℕ) : ℝ≥0∞ :=
  ((2 ^ secParam : ℕ) : ℝ≥0∞)⁻¹

/-- Injectivity condition for the Layer 2 reconstruction map.

Transcript determination gives a deterministic map from `Qbar` witness values to the
queried Layer 2 transcript. Knowledge extraction additionally needs this map, together with
the FRI-recovered low-degree data, to be injective on the relevant witness-value oracle. -/
def AIRTranscriptDeterminationInjective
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
      (K := K) air H g w challenges qw Q_F Q_D) : Prop :=
  Function.Injective det.transcriptFromBarWitnessValues

namespace AIRTranscriptDeterminationInjective

/-- Injective transcript determination makes recovered `Qbar` witness values unique. -/
theorem unique_bar_witness_values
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
    (hdet : AIRTranscriptDeterminationInjective det)
    {oracle₁ oracle₂ : det.Qbar → WitnessValueVector K M}
    (h_same :
      det.transcriptFromBarWitnessValues oracle₁ =
        det.transcriptFromBarWitnessValues oracle₂) :
    oracle₁ = oracle₂ :=
  hdet h_same

/-- If a recovered `Qbar` oracle yields the actual Layer 2 transcript, injective
determination identifies it with the actual witness-value oracle. -/
theorem recovered_oracle_eq_actual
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
    (hdet : AIRTranscriptDeterminationInjective det)
    {oracle : det.Qbar → WitnessValueVector K M}
    (h_transcript :
      det.transcriptFromBarWitnessValues oracle =
        layerTwoQueryTranscriptMap air H g w challenges qw Q_F Q_D) :
    oracle = fun z => witnessEvalAt (K := K) w z.1 :=
  hdet (by
    rw [h_transcript, det.h_recovers_layer_two_transcript])

end AIRTranscriptDeterminationInjective

/-- Interface for recovering witness polynomials from their values on `Qbar`.

For concrete protocols this is the interpolation / low-degree uniqueness step. -/
structure AIRWitnessFromQbarExtractor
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
    (w : Fin M → Polynomial (ZMod p))
    {challenges : AIRChallenges K}
    {qw : AIRQuotientWitness (K := K) air H g w challenges}
    {Q_F : Finset K}
    {Q_D : Finset (ZMod p)}
    (det : AIRTranscriptDeterminedByBarWitnessValues
      (K := K) air H g w challenges qw Q_F Q_D) where
  extractWitness :
    (det.Qbar → WitnessValueVector K M) → Fin M → Polynomial (ZMod p)
  h_recovers_actual :
    extractWitness (fun z => witnessEvalAt (K := K) w z.1) = w

/-- Output of a FRI extractor at the Layer 2 boundary. -/
structure AIRFRIExtractorOutput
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
      (K := K) air H g w challenges qw Q_F Q_D) where
  qbarWitnessValues : det.Qbar → WitnessValueVector K M
  quotientComponents : Fin air.reducedDegree → Polynomial K

/-- Low-level FRI extractor obligation for the AIR Layer 2 boundary.

It must recover the `Qbar` witness-value oracle and low-degree quotient components from a
successful transcript. -/
structure AIRFRILayerTwoExtractor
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
  extract : Transcript → AIRFRIExtractorOutput det
  h_extracts_qbar_on_success :
    ∀ τ, successful τ →
      (extract τ).qbarWitnessValues = fun z => witnessEvalAt (K := K) w z.1
  h_quotient_low_degree_on_success :
    ∀ τ, successful τ →
      ∀ j : Fin air.reducedDegree,
        ((extract τ).quotientComponents j).natDegree < quotientDegreeBound

/-- Complete extracted AIR witness data. -/
structure AIRKnowledgeExtractionOutput
    {p : ℕ}
    [Fact p.Prime]
    {K : Type*}
    [Field K]
    {M d : ℕ} where
  witness : Fin M → Polynomial (ZMod p)
  quotientComponents : Fin d → Polynomial K

/-- Knowledge extractor obtained by composing the FRI extractor with `Qbar`
witness interpolation. -/
def airKnowledgeExtractor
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
    (friExtractor : AIRFRILayerTwoExtractor det Transcript)
    (witnessExtractor : AIRWitnessFromQbarExtractor w det)
    (τ : Transcript) :
    AIRKnowledgeExtractionOutput (p := p) (K := K) (M := M) (d := air.reducedDegree) where
  witness := witnessExtractor.extractWitness (friExtractor.extract τ).qbarWitnessValues
  quotientComponents := (friExtractor.extract τ).quotientComponents

namespace AIRKnowledgeExtractor

/-- The composed extractor recovers the original witness whenever the FRI extractor
recovers the correct `Qbar` witness oracle. -/
theorem recovers_witness_on_success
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
    (friExtractor : AIRFRILayerTwoExtractor det Transcript)
    (witnessExtractor : AIRWitnessFromQbarExtractor w det)
    {τ : Transcript}
    (hτ : friExtractor.successful τ) :
    (airKnowledgeExtractor friExtractor witnessExtractor τ).witness = w := by
  unfold airKnowledgeExtractor
  rw [friExtractor.h_extracts_qbar_on_success τ hτ]
  exact witnessExtractor.h_recovers_actual

/-- The composed extractor inherits low-degree quotient recovery from the FRI extractor. -/
theorem quotient_components_low_degree_on_success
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
    (friExtractor : AIRFRILayerTwoExtractor det Transcript)
    (witnessExtractor : AIRWitnessFromQbarExtractor w det)
    {τ : Transcript}
    (hτ : friExtractor.successful τ)
    (j : Fin air.reducedDegree) :
    ((airKnowledgeExtractor friExtractor witnessExtractor τ).quotientComponents j).natDegree <
      friExtractor.quotientDegreeBound := by
  exact friExtractor.h_quotient_low_degree_on_success τ hτ j

end AIRKnowledgeExtractor

/-- Concrete parameter selection target for a security parameter `λ`.

The numeric protocol profile is recorded separately from the proof that its accumulated
error is at most `2^{-λ}`. This lets concrete instantiations plug in FRI and random-oracle
estimates without changing the soundness theorem. -/
structure AIRConcreteParameterSelection where
  securityParameter : ℕ
  fieldCard : ℕ
  traceLength : ℕ
  reducedDegree : ℕ
  deepQueries : ℕ
  friQueries : ℕ
  queryBudget : AIRQuerySamplingSoundnessBudget
  friParams : AIRFRISoundnessParameters
  fiatShamirParams : AIRFiatShamirSoundnessParameters
  h_field_nonzero : fieldCard ≠ 0
  h_trace_nonzero : traceLength ≠ 0
  h_reducedDegree_nonzero : reducedDegree ≠ 0
  h_secure :
    ({ query := queryBudget
       ε_fri := friParams.error
       ε_fiatShamir := fiatShamirParams.error } :
      AIRProtocolSoundnessBudget).total ≤ twoPowerSecurityTarget securityParameter

namespace AIRConcreteParameterSelection

/-- The protocol budget represented by a concrete parameter selection. -/
def budget (selection : AIRConcreteParameterSelection) : AIRProtocolSoundnessBudget where
  query := selection.queryBudget
  ε_fri := selection.friParams.error
  ε_fiatShamir := selection.fiatShamirParams.error

lemma budget_secure (selection : AIRConcreteParameterSelection) :
    selection.budget.total ≤ twoPowerSecurityTarget selection.securityParameter := by
  simpa [budget] using selection.h_secure

/-- Build an interactive-IOP parameter selection, setting `ε_fiatShamir = 0`. -/
def interactive
    (securityParameter fieldCard traceLength reducedDegree deepQueries friQueries : ℕ)
    (queryBudget : AIRQuerySamplingSoundnessBudget)
    (friParams : AIRFRISoundnessParameters)
    (h_field_nonzero : fieldCard ≠ 0)
    (h_trace_nonzero : traceLength ≠ 0)
    (h_reducedDegree_nonzero : reducedDegree ≠ 0)
    (h_secure :
      ({ query := queryBudget
         ε_fri := friParams.error
         ε_fiatShamir := 0 } :
        AIRProtocolSoundnessBudget).total ≤ twoPowerSecurityTarget securityParameter) :
    AIRConcreteParameterSelection where
  securityParameter := securityParameter
  fieldCard := fieldCard
  traceLength := traceLength
  reducedDegree := reducedDegree
  deepQueries := deepQueries
  friQueries := friQueries
  queryBudget := queryBudget
  friParams := friParams
  fiatShamirParams := AIRFiatShamirSoundnessParameters.interactive
  h_field_nonzero := h_field_nonzero
  h_trace_nonzero := h_trace_nonzero
  h_reducedDegree_nonzero := h_reducedDegree_nonzero
  h_secure := by
    simpa [AIRFiatShamirSoundnessParameters.interactive_error_zero] using h_secure

end AIRConcreteParameterSelection

/-- Apply a concrete parameter selection to an already-composed soundness theorem. -/
theorem air_soundness_at_concrete_security_level
    {Ω : Type*}
    [MeasurableSpace Ω]
    {μ : Measure Ω}
    {accepts extractable : Set Ω}
    (selection : AIRConcreteParameterSelection)
    (h_sound :
      ZkStarks.Prob.ProbImpEv μ accepts extractable selection.budget.total) :
    ZkStarks.Prob.ProbImpEv μ accepts extractable
      (twoPowerSecurityTarget selection.securityParameter) :=
  ZkStarks.Prob.mono_error h_sound selection.budget_secure

/-- End-to-end security-level theorem from query sampling, FRI, Fiat-Shamir, and a
concrete parameter selection whose stored budget matches those assumptions. -/
theorem air_protocol_soundness_with_parameter_selection
    {Ω : Type*}
    [MeasurableSpace Ω]
    {μ : Measure Ω}
    (query : AIRQuerySamplingSoundnessAssumptions μ)
    (fri : AIRFRISoundnessAssumptions μ)
    (fiatShamir : AIRFiatShamirSoundnessAssumptions μ)
    (selection : AIRConcreteParameterSelection)
    (h_query_budget : query.budget = selection.queryBudget)
    (h_fri_params : fri.params = selection.friParams)
    (h_fs_params : fiatShamir.params = selection.fiatShamirParams)
    (h_fri_query :
      fri.events.queriesGood = AIRQuerySamplingSoundnessEvents.queriesGood query.events)
    (h_fs_fri :
      fiatShamir.events.friLowDegreeSound = fri.events.friLowDegreeSound) :
    ZkStarks.Prob.ProbImpEv μ query.events.accepts fiatShamir.events.extractable
      (twoPowerSecurityTarget selection.securityParameter) := by
  have h_sound :=
    air_protocol_soundness_from_fri_and_fiat_shamir
      query fri fiatShamir h_fri_query h_fs_fri
  have h_budget :
      ({ query := query.budget
         ε_fri := fri.params.error
         ε_fiatShamir := fiatShamir.params.error } :
        AIRProtocolSoundnessBudget).total = selection.budget.total := by
    rw [h_query_budget, h_fri_params, h_fs_params]
    rfl
  exact air_soundness_at_concrete_security_level selection (by
    simpa [h_budget] using h_sound)

end ZkStarks
