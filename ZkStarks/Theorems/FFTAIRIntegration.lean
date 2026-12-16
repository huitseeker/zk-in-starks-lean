module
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
    (air : AIRConstraintSystem p (GaloisField p e) M C) (g : ZMod p) (hH : H.image (g * ·) = H)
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
    (air : AIRConstraintSystem p (GaloisField p e) M C) (g : ZMod p) (hH : H.image (g * ·) = H)
    (challenges : AIRChallenges (GaloisField p e))
    (P : Fin C → AIRConstraintPoly (GaloisField p e) M)
    (htied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (P i))
    (w : Fin M → Polynomial (ZMod p)) (hw : airTraceSatisfiesOnH air g w H)
    (hd : 0 < air.reducedDegree) (QF : Finset (GaloisField p e)) (QD : Finset (ZMod p))
    (s : Source p h M) : AIRLayerTwoQueryTranscript (GaloisField p e) M air.reducedDegree QF QD :=
  layerTwoQueryTranscriptMap air H g (canonicalAIRRandomizedWitness H w s) challenges
    (quotientWitness air g hH challenges P htied w hw hd s) QF QD

end ZkStarks.FFTIdeal
