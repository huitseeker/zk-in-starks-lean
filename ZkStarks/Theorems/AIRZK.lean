module
public import ZkStarks.Theorems.FFTIdealOracle
public section
@[expose] section

noncomputable section
open MeasureTheory

namespace ZkStarks

variable {p e : ℕ} [Fact p.Prime] [Fact (e > 0)]
variable {H D : Finset (ZMod p)} {h M C n_F n_D : ℕ}

local instance fftIdealProtocolFieldMeasurableSpace : MeasurableSpace (GaloisField p e) := ⊤

/-- Protocol 3 ideal-oracle HVZK with a probability-valued FRI continuation.
The honest source computes the FFT quotient from a valid randomized witness.
Qbar reconstruction supplies its opening law. Lemma 2 then compares its full
batch, including shifted witness and powered component claims, with the
simulator's constructed surrogates. Concrete commitment security and FRI
soundness are outside this statement. -/
-- span: paper=thm:zk:air
theorem theorem6_protocol3_hvzk
    {K Coins Next : Type*} [Field K] [DecidableEq K]
    [Algebra (ZMod p) K] [Algebra (GaloisField p e) K]
    [IsScalarTower (ZMod p) (GaloisField p e) K]
    [MeasurableSpace Coins] [DiscreteMeasurableSpace Coins] [Countable Coins]
    [MeasurableSpace Next]
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (g : ZMod p) (hH : H.image (g * ·) = H)
    (QF : GaloisField p e → Coins → Finset (GaloisField p e))
    (QD : GaloisField p e → Coins → Finset (ZMod p))
    (P : Fin C → AIRConstraintPoly (GaloisField p e) M)
    (htied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (P i))
    (hrules : ∀ i, (P i).totalDegree ≤ air.reducedDegree + 1)
    (hsel : ∀ i, (air.selector i).natDegree ≤ H.card - 1) (hpos : 1 ≤ h)
    (fs : AIRPaperFieldSetup (p := p) (e := e) K (mappedAIR (K := K) air P) D)
    (qs : ∀ a c, AIRPaperQuerySetSetup (p := p) (e := e) K (mappedAIR (K := K) air P)
      H D g fs (QF a c) (QD a c) n_F n_D)
    (hbudget : 2 * air.reducedDegree * (e * n_F + n_D) + n_D ≤ h)
    (points : ∀ a c, Fin n_F ≃ QF a c)
    (lambda : GaloisField p e → Coins → GaloisField p e)
    (early : Measure (GaloisField p e)) [IsProbabilityMeasure early]
    (coins : GaloisField p e → Measure Coins) (hcoins : ∀ a, IsProbabilityMeasure (coins a))
    (hdeep : ∀ a c (x : QD a c) (j : AIRBatch.Claim M air.reducedDegree n_F),
      algebraMap (ZMod p) (GaloisField p e) x.val ≠
        AIRBatch.point (algebraMap (ZMod p) (GaloisField p e) g) air.reducedDegree
          (fun j => (points a c j).val) j)
    (w : Fin M → Polynomial (ZMod p)) (hw : airTraceSatisfiesOnH air g w H)
    (hwdegree : ∀ i, (w i).degree < H.card)
    (continuation : FFTIdeal.View air QF QD → ProbabilityMeasure Next) :
    (FFTIdeal.honestLaw (h := h) air g QF QD P fs hH htied points lambda early coins w hw).bind
        (fun v => (continuation v).toMeasure) =
      (FFTIdeal.simulatorLaw air g QF QD P fs qs hbudget points lambda early coins).bind
        (fun v => (continuation v).toMeasure) := by
  rw [FFTIdeal.honestLaw_eq_simulatorLaw air g QF QD P fs qs hH htied hrules hsel hpos
    hbudget points lambda early coins hcoins hdeep w hw hwdegree]

end ZkStarks
