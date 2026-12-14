module
public import ZkStarks.Theorems.FFTIdealOracle
public section
@[expose] section

noncomputable section
open MeasureTheory

namespace ZkStarks

variable {p e : ℕ} [Fact p.Prime] [Fact (e > 0)]
variable {H D : Finset (ZMod p)} {h M C n_F n_D : ℕ}

/-- Protocol 3 ideal-oracle HVZK with a probability-valued FRI continuation.
The honest source computes the FFT quotient from a valid randomized witness.
Uniform trace residues supply the joint opening law. Lemma 2 compares the full
batch, including shifted witness and powered component claims, with the
simulator's constructed surrogates. Concrete commitment security and FRI
soundness are outside this statement.

For concrete FRI and DEEP-ALI completeness and soundness results, see
[CSLib-frontier](https://github.com/cslib-community/cslib-frontier/blob/ba4d50f6c314b5b164cb63b47586627954b3dfa1/CslibFrontier/Crypto/Protocols/FRI/DeepALI.lean).
Its protocol interfaces are separate; no composition with this theorem is proved. -/
-- span: paper=thm:zk:air
theorem theorem6_protocol3_hvzk
    {Coins Next : Type*}
    (air : AIRConstraintSystem p (GaloisField p e) M C) (g : ZMod p)
    (QF : GaloisField p e → Coins → Finset (GaloisField p e))
    (QD : GaloisField p e → Coins → Finset (ZMod p))
    (P : Fin C → AIRConstraintPoly (GaloisField p e) M)
    (htied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (P i))
    (hrules : ∀ i, (P i).totalDegree ≤ air.reducedDegree + 1)
    (hsel : ∀ i, (air.selector i).natDegree ≤ H.card - 1) (hpos : 1 ≤ h)
    (dom : Residue.Domain H D g air.reducedDegree)
    (qs : ∀ a c, Residue.Queries H D air.reducedDegree (QF a c) (QD a c) n_F n_D)
    (hbudget : 2 * air.reducedDegree * (e * n_F + n_D) + n_D ≤ h)
    (points : ∀ a c, Fin n_F → QF a c)
    (lambda : GaloisField p e → Coins → GaloisField p e)
    (early : PMF (GaloisField p e)) (coins : GaloisField p e → PMF Coins)
    (w : Fin M → Polynomial (ZMod p)) (hw : airTraceSatisfiesOnH air g w H)
    (hwdegree : ∀ i, (w i).degree < H.card)
    (continuation : FFTIdeal.View air QF QD → PMF Next) :
    (FFTIdeal.honestLaw (h := h) air g QF QD P dom htied points lambda early coins w hw).bind
        continuation =
      (FFTIdeal.simulatorLaw (h := h) air g QF QD P dom qs points lambda early coins).bind
        continuation :=
  congrArg (fun L => L.bind continuation)
    (FFTIdeal.honestLaw_eq_simulatorLaw air g QF QD P dom qs htied hrules hsel hpos
      hbudget points lambda early coins w hw hwdegree)

end ZkStarks
