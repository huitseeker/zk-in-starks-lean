module
public import ZkStarks.Lemmas.AIRFieldMap
public import ZkStarks.Theorems.CanonicalAIRIntegration
public section
@[expose] section

noncomputable section
open scoped Classical ENNReal
open Polynomial MeasureTheory ZkStarks.Prob

namespace ZkStarks.FFTIdeal

variable {p e : ℕ} [Fact p.Prime] [Fact (e > 0)]
variable {H : Finset (ZMod p)} {h M C : ℕ}

abbrev Source (p h M : ℕ) [Fact p.Prime] := Fin M → PolynomialsDegreeLt p h

/-- Compute the quotient and its residue components from the same randomized
witness polynomials used for every opening. -/
def quotientWitness
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (g : ZMod p) (hH : H.image (g * ·) = H)
    (challenges : AIRChallenges (GaloisField p e))
    (P : Fin C → AIRConstraintPoly (GaloisField p e) M)
    (htied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (P i))
    (w : Fin M → Polynomial (ZMod p)) (hw : airTraceSatisfiesOnH air g w H)
    (hd : 0 < air.reducedDegree) (s : Source p h M) :
    AIRQuotientWitness air H g (canonicalAIRRandomizedWitness H w s) challenges :=
  AIRQuotientWitness.ofSatisfaction air H g challenges P htied
    (canonicalAIRRandomizedWitness H w s)
    (canonicalAIRRandomizedWitness_satisfies air g hH w hw s) hd

def observe
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (g : ZMod p) (hH : H.image (g * ·) = H)
    (challenges : AIRChallenges (GaloisField p e))
    (P : Fin C → AIRConstraintPoly (GaloisField p e) M)
    (htied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (P i))
    (w : Fin M → Polynomial (ZMod p)) (hw : airTraceSatisfiesOnH air g w H)
    (hd : 0 < air.reducedDegree) (QF : Finset (GaloisField p e)) (QD : Finset (ZMod p))
    (s : Source p h M) : AIRLayerTwoQueryTranscript (GaloisField p e) M air.reducedDegree QF QD :=
  layerTwoQueryTranscriptMap air H g (canonicalAIRRandomizedWitness H w s) challenges
    (quotientWitness air g hH challenges P htied w hw hd s) QF QD

section AnalysisField

variable {K : Type*} [Field K] [DecidableEq K]
variable [Algebra (ZMod p) K] [Algebra (GaloisField p e) K]
variable [IsScalarTower (ZMod p) (GaloisField p e) K]
variable {QF : Finset (GaloisField p e)} {QD : Finset (ZMod p)} {d : ℕ}

def liftPoint (z : QF) : liftedProtocolQueries (p := p) (e := e) K QF :=
  ⟨algebraMap (GaloisField p e) K z.val, Finset.mem_image.mpr ⟨z.val, z.property, rfl⟩⟩

/-- Decode the reconstructed analysis-field transcript to the protocol field.
Only the decoder's left inverse on embedded values is needed. -/
def decode
    (v : AIRLayerTwoQueryTranscript K M d (liftedProtocolQueries (p := p) (e := e) K QF) QD) :
    AIRLayerTwoQueryTranscript (GaloisField p e) M d QF QD where
  deep_values z :=
    { witness_values := fun i => protocolFieldDecoder (GaloisField p e) K
        ((v.deep_values (liftPoint z)).witness_values i)
      shifted_witness_values := fun i => protocolFieldDecoder (GaloisField p e) K
        ((v.deep_values (liftPoint z)).shifted_witness_values i)
      quotient_values := fun i => protocolFieldDecoder (GaloisField p e) K
        ((v.deep_values (liftPoint z)).quotient_values i) }
  fri_values x :=
    { witness_values := fun i => protocolFieldDecoder (GaloisField p e) K
        ((v.fri_values x).witness_values i)
      quotient_values := fun i => protocolFieldDecoder (GaloisField p e) K
        ((v.fri_values x).quotient_values i) }

omit [Fact (e > 0)] [DecidableEq K] in
lemma eval₂_tower (q : Polynomial (ZMod p)) (z : GaloisField p e) :
    q.eval₂ (algebraMap (ZMod p) K) (algebraMap (GaloisField p e) K z) =
      algebraMap (GaloisField p e) K (q.eval₂ (algebraMap (ZMod p) (GaloisField p e)) z) := by
  rw [IsScalarTower.algebraMap_eq (ZMod p) (GaloisField p e) K,
    ← Polynomial.eval₂_map, Polynomial.eval₂_at_apply, Polynomial.eval_map]

lemma decode_mapped_transcript
    (air : AIRConstraintSystem p (GaloisField p e) M C) (g : ZMod p)
    (challenges : AIRChallenges (GaloisField p e))
    (P : Fin C → AIRConstraintPoly (GaloisField p e) M)
    (htied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (P i))
    (w : Fin M → Polynomial (ZMod p))
    (dq : AIRDerivedQuotient air H g challenges P w) (hd : 0 < air.reducedDegree) :
    decode (layerTwoQueryTranscriptMap (mappedAIR (K := K) air P) H g w
        ⟨algebraMap (GaloisField p e) K challenges.lambda⟩
        (AIRQuotientWitness.mapDerived air H g challenges P w dq hd) (liftedProtocolQueries K QF) QD) =
      layerTwoQueryTranscriptMap air H g w challenges
        (AIRQuotientWitness.ofDerivedQuotient air H g challenges P htied w dq hd) QF QD := by
  apply AIRLayerTwoQueryTranscript.ext
  · funext z
    apply AIRDeepQueryValues.ext <;> funext i
    · simp only [decode, layerTwoQueryTranscriptMap, witnessEvalAt, liftPoint, eval₂_tower,
        protocolFieldDecoder_algebraMap]
    · simp only [decode, layerTwoQueryTranscriptMap, shiftedWitnessEvalAt, witnessEvalAt,
        embedBasePoint, liftPoint, IsScalarTower.algebraMap_apply (ZMod p) (GaloisField p e) K,
        ← map_mul, eval₂_tower, protocolFieldDecoder_algebraMap]
    · simp only [decode, layerTwoQueryTranscriptMap, liftPoint, AIRQuotientWitness.mapDerived,
        mappedAIR, AIRQuotientWitness.ofDerivedQuotient, ← map_pow,
        Polynomial.eval_map, Polynomial.eval₂_at_apply, protocolFieldDecoder_algebraMap]
  · funext x
    apply AIRFRIQueryValues.ext <;> funext i
    · simp only [decode, layerTwoQueryTranscriptMap, witnessEvalAt, embedBasePoint,
        IsScalarTower.algebraMap_apply (ZMod p) (GaloisField p e) K,
        eval₂_tower, protocolFieldDecoder_algebraMap]
    · simp only [decode, layerTwoQueryTranscriptMap, embedBasePoint,
        AIRQuotientWitness.mapDerived, AIRQuotientWitness.ofDerivedQuotient,
        IsScalarTower.algebraMap_apply (ZMod p) (GaloisField p e) K,
        Polynomial.eval_map, Polynomial.eval₂_at_apply, protocolFieldDecoder_algebraMap]

variable (air : AIRConstraintSystem p (GaloisField p e) M C) (g : ZMod p)
variable (P : Fin C → AIRConstraintPoly (GaloisField p e) M)
variable (data : AIRLayerTwoCosetReconstructionData (mappedAIR (K := K) air P) H g
  (liftedProtocolQueries K QF) QD)

local instance qbarObservationMeasurableSpace :
    MeasurableSpace (data.Qbar → WitnessValueVector K M) := ⊤

/-- The simulator reconstructs the opening law from zero-witness Qbar values. -/
def simulatorOpenings (challenges : AIRChallenges (GaloisField p e))
    (hcorr : QbarWitnessCorrectionInterpolable (p := p) H data.Qbar h) :
    Measure (AIRLayerTwoQueryTranscript (GaloisField p e) M air.reducedDegree QF QD) :=
  Measure.map (decode (K := K)) (airPaperLayerTwoJointMeasure (K := K)
    (air := mappedAIR (K := K) air P)
    ⟨algebraMap (GaloisField p e) K challenges.lambda⟩ data
    (airQbarWitnessMeasureInterfaceOfCorrectionInterpolable data hcorr) (fun _ => 0))

omit [IsScalarTower (ZMod p) (GaloisField p e) K] in
lemma simulatorOpenings_isProbabilityMeasure (challenges : AIRChallenges (GaloisField p e))
    (hcorr : QbarWitnessCorrectionInterpolable (p := p) H data.Qbar h) :
    IsProbabilityMeasure (simulatorOpenings air g P data challenges hcorr) := by
  let := airPaperLayerTwoJointMeasure_isProbabilityMeasure
    ⟨algebraMap (GaloisField p e) K challenges.lambda⟩ data
    (airQbarWitnessMeasureInterfaceOfCorrectionInterpolable data hcorr) (fun _ => 0)
  unfold simulatorOpenings
  infer_instance

/-- Connect actual honest quotient computation to the normalized reconstructed
law, then use the Qbar witness-independence theorem. -/
theorem observe_law (hH : H.image (g * ·) = H)
    (challenges : AIRChallenges (GaloisField p e))
    (htied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (P i))
    (w : Fin M → Polynomial (ZMod p)) (hw : airTraceSatisfiesOnH air g w H)
    (hd : 0 < air.reducedDegree)
    (hcorr : QbarWitnessCorrectionInterpolable (p := p) H data.Qbar h) :
    Measure.map (observe air g hH challenges P htied w hw hd QF QD)
        (canonicalAIRWitnessMaskMeasure p h M) =
      simulatorOpenings air g P data challenges hcorr := by
  have hpoint (s : Source p h M) :
      decode (reconstructLayerTwoTranscriptFromQbar (mappedAIR (K := K) air P) H g
        ⟨algebraMap (GaloisField p e) K challenges.lambda⟩ (liftedProtocolQueries K QF) QD data
        (qbarRandomizedWitnessOracle H data.Qbar w s)) =
      observe air g hH challenges P htied w hw hd QF QD s := by
    let wr := canonicalAIRRandomizedWitness H w s
    let dq := AIRDerivedQuotient.ofSatisfaction air H g challenges P htied wr
      (canonicalAIRRandomizedWitness_satisfies air g hH w hw s)
    have hqbar : qbarRandomizedWitnessOracle H data.Qbar w s =
        (fun y => witnessEvalAt (K := K) wr y.val) := by
      funext y i
      simp [qbarRandomizedWitnessOracle, wr, canonicalAIRRandomizedWitness, witnessEvalAt,
        Polynomial.eval₂_add, Polynomial.eval₂_mul]
    rw [hqbar, airPaperLayerTwoReconstruction_recovers_honest_transcript
      _ data wr (AIRQuotientWitness.mapDerived air H g challenges P wr dq hd)]
    exact decode_mapped_transcript air g challenges P htied wr dq hd
  unfold simulatorOpenings
  rw [← airPaperLayerTwoJointMeasure_witness_independent
    ⟨algebraMap (GaloisField p e) K challenges.lambda⟩ data
    (airQbarWitnessMeasureInterfaceOfCorrectionInterpolable data hcorr) w (fun _ => 0),
    airPaperLayerTwoJointMeasure_eq_randomizer_map,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  congr 1
  funext s
  exact (hpoint s).symm

end AnalysisField

section PaperSetup

variable {K : Type*} [Field K] [DecidableEq K]
variable [Algebra (ZMod p) K] [Algebra (GaloisField p e) K]
variable [IsScalarTower (ZMod p) (GaloisField p e) K]
variable {D : Finset (ZMod p)} {QF : Finset (GaloisField p e)} {QD : Finset (ZMod p)}
variable {n_F n_D : ℕ}
variable (air : AIRConstraintSystem p (GaloisField p e) M C) (g : ZMod p)
variable (P : Fin C → AIRConstraintPoly (GaloisField p e) M)
variable (fs : AIRPaperFieldSetup (p := p) (e := e) K (mappedAIR (K := K) air P) D)
variable (qs : AIRPaperQuerySetSetup (p := p) (e := e) K (mappedAIR (K := K) air P)
  H D g fs QF QD n_F n_D)

/-- Build the reconstruction environment from the public paper field and
query assumptions. No quotient or masking law is supplied by the caller. -/
def paperEnvironment :
    AIRLayerTwoSplittingFieldEnvironment M C K (mappedAIR (K := K) air P) H g QF QD
      n_F n_D fs.h_degree_pos :=
  AIRLayerTwoSplittingFieldEnvironment.ofComponents
    (protocolEnvelopeRootSetSetup (p := p) (e := e) (Ksplit := K)
      g air.reducedDegree QF QD n_F n_D fs.h_degree_pos qs.h_nF qs.h_nD)
    qs.toSamplingConditions.toProtocolSideConditions
    (fs.toGlobalRootProvider.toSplittingRootChoices qs.h_QD_subset_D)
    qs.toSamplingConditions.toRecoveryCosetAvoidance

def paperData := (paperEnvironment air g P fs qs).toCosetReconstructionData

/-- The descended envelope and the paper's numeric budget supply the actual
base-field witness correction used by Qbar witness independence. -/
theorem paperCorrection
    (hbudget : 2 * air.reducedDegree * (e * n_F + n_D) + n_D ≤ h) :
    QbarWitnessCorrectionInterpolable (p := p) H (paperData air g P fs qs).Qbar h := by
  let env := paperEnvironment air g P fs qs
  have htrace := env.splitting.qbar_trace_avoidance_of_envelopeTraceAvoidance
    (H := H) (AIREnvelopeTraceAvoidance.ofTraceExclusion
      (AIREnvelopeTraceExclusion.ofFullQueryDomains qs.h_QF_subset_safe qs.h_QD_subset_safe))
  let cert := qbarBaseFieldEnvelopeVanishingInverseCertificate env qs.h_nF qs.h_nD hbudget htrace
  exact qbarWitnessCorrectionInterpolable_of_vanishing_inverse
    cert.hP_monic cert.hP_degree cert.hP_vanish cert.h_inv

end PaperSetup
end ZkStarks.FFTIdeal
