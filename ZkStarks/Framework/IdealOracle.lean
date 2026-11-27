module
public import ZkStarks.Lemmas.Protocol2Claims
public section
@[expose] section

noncomputable section
open MeasureTheory

namespace ZkStarks.IdealOracle

variable {p e : ℕ} [Fact p.Prime] [Fact (e > 0)]
variable {H : Finset (ZMod p)} {hdeg m : ℕ} {I : Type*} [Fintype I]
variable {S Early Coins : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S]
variable [MeasurableSpace Early] [DiscreteMeasurableSpace Early]
variable [MeasurableSpace Coins] [DiscreteMeasurableSpace Coins]
variable {V : Early → Coins → Type*}

abbrev View (Q_D : Early → Coins → Finset (ZMod p)) (V : Early → Coins → Type*) :=
  Σ a : Early, Σ c : Coins, V a c × MaskBatchTranscript p e (Q_D a c)

noncomputable instance viewMeasurableSpace
    (Q_D : Early → Coins → Finset (ZMod p)) (V : Early → Coins → Type*) :
    MeasurableSpace (View (p := p) (e := e) Q_D V) := ⊤

/-- Honest state is sampled before the early challenge. The actual polynomial
family and R are fixed before later verifier coins. No oracle is constructed
from its future opening values. -/
def honestLaw
    (Q_D : Early → Coins → Finset (ZMod p)) (lambda : Early → Coins → GaloisField p e)
    (family : Early → Coins → I → Fin m) (points : Early → Coins → I → GaloisField p e)
    (mu : Measure S) (early : Measure Early) (coins : Early → Measure Coins)
    (observe : ∀ a c, S → V a c) (polynomials : Early → S → Fin m → Polynomial (GaloisField p e)) :
    Measure (View (p := p) (e := e) Q_D V) :=
  mu.bind fun s => early.bind fun a =>
    (extensionMaskPolynomialSourceProbabilityMeasure (p := p) (e := e)
      (H.card + hdeg - 1)).bind fun R =>
        (coins a).bind fun c => Measure.dirac ⟨a, ⟨c, (observe a c s,
          paperMaskBatchTranscriptMap (H := H) (hdeg := hdeg) (Q_D a c)
            (protocol2ClaimBatch (lambda a c) (family a c) (points a c) (polynomials a s)) R)⟩⟩

variable [∀ a c, MeasurableSpace (V a c)]

/-- The simulator samples the proved opening law, constructs bounded-degree
surrogates from its values, and samples the full masked batch. -/
def simulatorLaw
    (Q : Early → Coins → Fin m → Finset (GaloisField p e))
    (Q_D : Early → Coins → Finset (ZMod p)) (lambda : Early → Coins → GaloisField p e)
    (family : Early → Coins → I → Fin m) (points : Early → Coins → I → GaloisField p e)
    (early : Measure Early) (coins : Early → Measure Coins)
    (openings : ∀ a c, Measure (V a c))
    (values : ∀ a c, V a c → (i : Fin m) → Q a c i → GaloisField p e) :
    Measure (View (p := p) (e := e) Q_D V) :=
  early.bind fun a => (coins a).bind fun c => (openings a c).bind fun v =>
    Measure.map (fun batch => ⟨a, ⟨c, (v, batch)⟩⟩)
      (paperMaskBatchTranscriptProbabilityMeasure (H := H) (hdeg := hdeg) (Q_D a c)
        (protocol2ClaimBatch (lambda a c) (family a c) (points a c)
          (protocol2ClaimSurrogates (Q a c) (values a c v))))

variable [∀ a c, DiscreteMeasurableSpace (V a c)]

omit [∀ a c, MeasurableSpace (V a c)] [∀ a c, DiscreteMeasurableSpace (V a c)] in
lemma honestLaw_isProbabilityMeasure
    (Q_D : Early → Coins → Finset (ZMod p)) (lambda : Early → Coins → GaloisField p e)
    (family : Early → Coins → I → Fin m) (points : Early → Coins → I → GaloisField p e)
    (mu : Measure S) [IsProbabilityMeasure mu] (early : Measure Early) [IsProbabilityMeasure early]
    (coins : Early → Measure Coins) (hcoins : ∀ a, IsProbabilityMeasure (coins a))
    (observe : ∀ a c, S → V a c) (polynomials : Early → S → Fin m → Polynomial (GaloisField p e)) :
    IsProbabilityMeasure (honestLaw (H := H) (hdeg := hdeg) Q_D lambda family points mu early coins observe polynomials) := by
  let := extensionMaskPolynomialSourceProbabilityMeasure_isProbabilityMeasure
    (p := p) (e := e) (H.card + hdeg - 1)
  unfold honestLaw
  apply isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
  filter_upwards [] with s
  apply isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
  filter_upwards [] with a
  apply isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
  filter_upwards [] with R
  let := hcoins a
  apply isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
  filter_upwards [] with c
  infer_instance

lemma simulatorLaw_isProbabilityMeasure
    (Q : Early → Coins → Fin m → Finset (GaloisField p e))
    (Q_D : Early → Coins → Finset (ZMod p)) (lambda : Early → Coins → GaloisField p e)
    (family : Early → Coins → I → Fin m) (points : Early → Coins → I → GaloisField p e)
    (early : Measure Early) [IsProbabilityMeasure early]
    (coins : Early → Measure Coins) (hcoins : ∀ a, IsProbabilityMeasure (coins a))
    (openings : ∀ a c, Measure (V a c)) (hopenings : ∀ a c, IsProbabilityMeasure (openings a c))
    (values : ∀ a c, V a c → (i : Fin m) → Q a c i → GaloisField p e) :
    IsProbabilityMeasure (simulatorLaw (H := H) (hdeg := hdeg) Q Q_D lambda family points early coins openings values) := by
  unfold simulatorLaw
  apply isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
  filter_upwards [] with a
  let := hcoins a
  apply isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
  filter_upwards [] with c
  let := hopenings a c
  apply isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
  filter_upwards [] with v
  let := paperMaskBatchTranscriptProbabilityMeasure_isProbabilityMeasure (H := H) (hdeg := hdeg)
    (Q_D a c) (protocol2ClaimBatch (lambda a c) (family a c) (points a c)
      (protocol2ClaimSurrogates (Q a c) (values a c v)))
  infer_instance

/-- Lift an independently proved opening law to the full ideal-oracle batch
law. The degree and value hypotheses concern the actual polynomial source.
The proof constructs surrogates and invokes Lemma 2 for that source. -/
theorem honestLaw_eq_simulatorLaw
    [Countable S] [Countable Early] [Countable Coins] [∀ a c, Countable (V a c)]
    (Q : Early → Coins → Fin m → Finset (GaloisField p e))
    (Q_D : Early → Coins → Finset (ZMod p)) (lambda : Early → Coins → GaloisField p e)
    (family : Early → Coins → I → Fin m) (points : Early → Coins → I → GaloisField p e)
    (hQ : ∀ a c i, (Q a c i).card ≤ H.card + hdeg)
    (hpoints : ∀ a c j, points a c j ∈ Q a c (family a c j))
    (hQD : ∀ a c i x, x ∈ Q_D a c → algebraMap (ZMod p) (GaloisField p e) x ∈ Q a c i)
    (hsafe : ∀ a c (x : Q_D a c) j, algebraMap (ZMod p) (GaloisField p e) x.val ≠ points a c j)
    (mu : Measure S) [IsProbabilityMeasure mu] (early : Measure Early) [IsProbabilityMeasure early]
    (coins : Early → Measure Coins) (hcoins : ∀ a, IsProbabilityMeasure (coins a))
    (observe : ∀ a c, S → V a c) (polynomials : Early → S → Fin m → Polynomial (GaloisField p e))
    (openings : ∀ a c, Measure (V a c))
    (values : ∀ a c, V a c → (i : Fin m) → Q a c i → GaloisField p e)
    (hdegree : ∀ a s i, (polynomials a s i).degree < H.card + hdeg)
    (hvalues : ∀ a c s i z, (polynomials a s i).eval z.val = values a c (observe a c s) i z)
    (hopenings : ∀ a c, Measure.map (observe a c) mu = openings a c) :
    honestLaw (H := H) (hdeg := hdeg) Q_D lambda family points mu early coins observe polynomials =
      simulatorLaw (H := H) (hdeg := hdeg) Q Q_D lambda family points early coins openings values := by
  let := extensionMaskPolynomialSourceProbabilityMeasure_isProbabilityMeasure
    (p := p) (e := e) (H.card + hdeg - 1)
  unfold honestLaw simulatorLaw
  rw [Measure.bind_comm Measurable.of_discrete]
  apply Measure.bind_congr_right
  filter_upwards [] with a
  let := hcoins a
  conv_lhs =>
    enter [2, s]
    rw [Measure.bind_comm Measurable.of_discrete]
  rw [Measure.bind_comm Measurable.of_discrete]
  apply Measure.bind_congr_right
  filter_upwards [] with c
  have hconditional :
      mu.bind (fun s =>
        (extensionMaskPolynomialSourceProbabilityMeasure (p := p) (e := e)
          (H.card + hdeg - 1)).bind fun R => Measure.dirac
            ⟨a, ⟨c, (observe a c s, paperMaskBatchTranscriptMap (H := H) (hdeg := hdeg) (Q_D a c)
              (protocol2ClaimBatch (lambda a c) (family a c) (points a c) (polynomials a s)) R)⟩⟩) =
        Measure.map (fun v => (⟨a, ⟨c, v⟩⟩ : View (p := p) (e := e) Q_D V))
          (protocol2ClaimCoupledLaw (H := H) (hdeg := hdeg) (Q_D a c) (lambda a c)
            (family a c) (points a c) mu (observe a c) (polynomials a)) := by
    rw [protocol2ClaimCoupledLaw,
      Measure.map_bind Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
    apply Measure.bind_congr_right
    filter_upwards [] with s
    rw [paperMaskBatchTranscriptProbabilityMeasure,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      Measure.bind_dirac_eq_map _ Measurable.of_discrete]
    rfl
  rw [hconditional, protocol2ClaimCoupledLaw_factor (Q a c) (hQ a c) _ _ _ _ (hpoints a c) (hQD a c) (hsafe a c)
    _ _ _ (values a c) (hdegree a) (hvalues a c), hopenings a c,
    Measure.map_bind Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
  apply Measure.bind_congr_right
  filter_upwards [] with v
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  rfl

end ZkStarks.IdealOracle
