import Chapter07.Common

noncomputable section

open Classical Filter MeasureTheory
open scoped BigOperators

namespace Chapter07

universe u v w

namespace Section01

def entropyFunction (t : ℝ) : ℝ :=
  if t = 0 then 0 else -(t * Real.log t)

/-- Source: Definition 7.1.1, Chapter 7, Section 1. -/
def finitePartitionEntropy (M : MeasurableSystem.{u})
    (α : FiniteMeasurablePartition M) : ℝ :=
  partitionEntropy M α

/-- Source: Definition 7.1.1, p. 247. The entropy function is strictly concave. -/
theorem entropyFunction_strictConcaveOn_unitInterval :
    StrictConcaveOn ℝ (Set.Icc (0 : ℝ) 1) entropyFunction ∧
    ∀ (k : ℕ) (p t : Fin k → ℝ),
      (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → (∀ i, t i ∈ Set.Icc 0 1) →
      (∑ i, p i * entropyFunction (t i)) ≤ entropyFunction (∑ i, p i * t i) ∧
      ((∑ i, p i * entropyFunction (t i)) = entropyFunction (∑ i, p i * t i) ↔
        ∀ i j, p i ≠ 0 → p j ≠ 0 → t i = t j) := by
  sorry

/-- Source: Remark 7.1.2, Chapter 7, Section 1. -/
theorem partitionEntropy_basicProperties
    (M : MeasurableSystem.{u}) (α β : FiniteMeasurablePartition M)
    (hprob : IsProbabilityMeasurableSystem M) :
    (partitionSigmaAlgebra M α = {∅, Set.univ} → partitionEntropy M α = 0) ∧
      partitionEntropy M α ≤ Real.log (α.atoms.card : ℝ) ∧
      ((∀ A ∈ α.atoms, (M.μ A).toReal = (α.atoms.card : ℝ)⁻¹) →
        partitionEntropy M α = Real.log (α.atoms.card : ℝ)) ∧
      (((∀ A ∈ partitionSigmaAlgebra M α,
          ∃ B ∈ partitionSigmaAlgebra M β, A =ᵐ[M.μ] B) ∧
        (∀ B ∈ partitionSigmaAlgebra M β,
          ∃ A ∈ partitionSigmaAlgebra M α, A =ᵐ[M.μ] B)) →
        partitionEntropy M α = partitionEntropy M β) ∧
      (Chapter01.IsMeasurePreservingSystem M →
        partitionEntropy M (pullbackPartition M α) = partitionEntropy M α) := by
  sorry

/-- Source: Definition 7.1.2, Chapter 7, Section 1. -/
def informationOfPartition (M : MeasurableSystem.{u})
    (α : FiniteMeasurablePartition M) : M.X -> ℝ :=
  informationFunction M α

/-- Source: Definition 7.1.3, Chapter 7, Section 1. -/
def conditionalInformationOfPartition (M : MeasurableSystem.{u})
    (α : FiniteMeasurablePartition M) (𝓕 : Set (Set M.X)) : M.X -> ℝ :=
  conditionalInformation M α 𝓕

/-- Source: Remark 7.1.4, Chapter 7, Section 1. -/
theorem conditionalInformation_trivial_full_and_finiteFormulas
    (M : MeasurableSystem.{u}) (α β γ : FiniteMeasurablePartition M)
    (hprob : IsProbabilityMeasurableSystem M) :
    (∀ᵐ x ∂M.μ, conditionalInformation M α {∅, Set.univ} x = informationFunction M α x) ∧
      (∀ᵐ x ∂M.μ,
        conditionalInformation M α (measurableSets M) x = 0) ∧
      (∀ᵐ x ∂M.μ, conditionalInformation M α (partitionSigmaAlgebra M β) x =
        ∑ A ∈ α.atoms, ∑ B ∈ β.atoms,
          if x ∈ A ∩ B then
            - Real.log ((M.μ (A ∩ B)).toReal / (M.μ B).toReal) else 0) ∧
      (∀ᵐ x ∂M.μ,
        conditionalInformation M (joinPartition M α β) (partitionSigmaAlgebra M γ) x =
          conditionalInformation M α (partitionSigmaAlgebra M γ) x +
            conditionalInformation M β
              (sigmaJoin (partitionSigmaAlgebra M α) (partitionSigmaAlgebra M γ)) x) := by
  sorry

/-- Source: Proposition 7.1.5, Chapter 7, Section 1. -/
theorem conditionalInformation_join_chainRule
    (M : MeasurableSystem.{u}) (α β : FiniteMeasurablePartition M)
    (F : Set (Set M.X))
    (hprob : IsProbabilityMeasurableSystem M) (hF : isSubSigmaAlgebra M F) :
    ∀ᵐ x ∂M.μ, conditionalInformation M (joinPartition M α β) F x =
      conditionalInformation M α F x +
        conditionalInformation M β (sigmaJoin (partitionSigmaAlgebra M α) F) x := by
  sorry

/-- Source: Corollary 7.1.6, Chapter 7, Section 1. -/
theorem conditionalInformation_iteratedDecomposition
    (M : MeasurableSystem.{u}) (α : ℕ → FiniteMeasurablePartition M) (n : ℕ)
    (hprob : IsProbabilityMeasurableSystem M) :
    ∀ᵐ x ∂M.μ, informationFunction M (finitePartitionSequenceJoin M α (n + 1)) x =
      informationFunction M (α 0) x +
      ∑ i : Fin n, conditionalInformation M (α (i.val + 1))
        (partitionSigmaAlgebra M (finitePartitionSequenceJoin M α (i.val + 1))) x := by
  sorry

/-- Source: Definition 7.1.7, Chapter 7, Section 1. -/
def conditionalPartitionEntropy (M : MeasurableSystem.{u})
    (α : FiniteMeasurablePartition M) (𝓕 : Set (Set M.X)) : ℝ :=
  conditionalEntropy M α 𝓕

theorem conditionalEntropy_eq_integral_information
    (M : MeasurableSystem.{u}) (α : FiniteMeasurablePartition M)
    (𝓕 : Set (Set M.X))
    (_hprob : IsProbabilityMeasurableSystem M) (_h𝓕 : isSubSigmaAlgebra M 𝓕) :
    conditionalEntropy M α 𝓕 =
      (M.integral fun x => (conditionalInformation M α 𝓕 x : ℂ)).re := by
  rfl

/-- Source: Definition 7.1.7 and equation (7.1.4), pp. 249–250. -/
def conditionalEntropy_conditionalExpectationFormula
    (M : MeasurableSystem.{u}) (α : FiniteMeasurablePartition M)
    (𝓕 : Set (Set M.X)) : Prop :=
  IsProbabilityMeasurableSystem M → isSubSigmaAlgebra M 𝓕 →
    (∀ᵐ x ∂M.μ,
      condExp (MeasurableSpace.generateFrom 𝓕) M.μ (conditionalInformation M α 𝓕) x =
        ∑ A ∈ α.atoms, entropyFunction (conditionalProbability M A 𝓕 x)) ∧
    conditionalEntropy M α 𝓕 =
      (∫ x, condExp (MeasurableSpace.generateFrom 𝓕) M.μ
        (conditionalInformation M α 𝓕) x ∂M.μ) ∧
    conditionalEntropy M α 𝓕 =
      ∑ A ∈ α.atoms, ∫ x, entropyFunction (conditionalProbability M A 𝓕 x) ∂M.μ

/-- Source: Remark 7.1.8, Chapter 7, Section 1. -/
theorem conditionalEntropy_trivial_and_fullSigma
    (M : MeasurableSystem.{u}) (α : FiniteMeasurablePartition M)
    (hprob : IsProbabilityMeasurableSystem M) :
    conditionalEntropy M α {∅, Set.univ} = partitionEntropy M α ∧
      conditionalEntropy M α M.𝓧 = 0 := by
  sorry

/-- Source: Proposition 7.1.9, Chapter 7, Section 1. -/
theorem conditionalEntropy_basicProperties
    (M : MeasurableSystem.{u}) (α β : FiniteMeasurablePartition M)
    (𝓕 𝓖 : Set (Set M.X))
    (hprob : IsProbabilityMeasurableSystem M)
    (h𝓕 : isSubSigmaAlgebra M 𝓕) (h𝓖 : isSubSigmaAlgebra M 𝓖) :
    0 ≤ conditionalEntropy M α 𝓕 ∧
      conditionalEntropy M α 𝓕 ≤ Real.log (α.atoms.card : ℝ) ∧
      (conditionalEntropy M α 𝓕 = Real.log (α.atoms.card : ℝ) ↔
        ∀ A ∈ α.atoms,
          ∀ᵐ x ∂M.μ, conditionalProbability M A 𝓕 x = (α.atoms.card : ℝ)⁻¹) ∧
      partitionEntropy M α ≤ Real.log (α.atoms.card : ℝ) ∧
      (partitionEntropy M α = Real.log (α.atoms.card : ℝ) ↔
        ∀ A ∈ α.atoms, (M.μ A).toReal = (α.atoms.card : ℝ)⁻¹) ∧
      conditionalEntropy M (joinPartition M α β) 𝓕 =
        conditionalEntropy M α 𝓕 +
          conditionalEntropy M β (sigmaJoin (partitionSigmaAlgebra M α) 𝓕) ∧
      partitionEntropy M (joinPartition M α β) =
        partitionEntropy M α + conditionalEntropy M β (partitionSigmaAlgebra M α) ∧
      (conditionalEntropy M α 𝓕 = 0 ↔
        ∀ A ∈ α.atoms, ∃ B ∈ 𝓕, A =ᵐ[M.μ] B) ∧
      (conditionalEntropy M α (partitionSigmaAlgebra M β) = 0 ↔
        ∀ A ∈ α.atoms, ∃ B ∈ partitionSigmaAlgebra M β, A =ᵐ[M.μ] B) ∧
      (partitionRefines M α β →
        conditionalEntropy M β 𝓕 ≤ conditionalEntropy M α 𝓕 ∧
          partitionEntropy M β ≤ partitionEntropy M α) ∧
      (𝓕 ⊆ 𝓖 → conditionalEntropy M α 𝓖 ≤ conditionalEntropy M α 𝓕) ∧
      conditionalEntropy M (joinPartition M α β) 𝓕 ≤
        conditionalEntropy M α 𝓕 + conditionalEntropy M β 𝓕 ∧
      partitionEntropy M (joinPartition M α β) ≤ partitionEntropy M α + partitionEntropy M β ∧
      (Measurable M.T →
        let pushed : MeasurableSystem.{u} := { M with μ := Measure.map M.T M.μ }
        let αp : FiniteMeasurablePartition pushed :=
          ⟨α.atoms, α.measurable_atoms, α.covers_univ, α.pairwise_disjoint⟩
        let preimageSigma : Set (Set M.X) := (fun A : Set M.X ↦ M.T ⁻¹' A) '' 𝓕
        conditionalEntropy M (pullbackPartition M α) preimageSigma =
          conditionalEntropy pushed αp 𝓕) := by
  sorry

/-- Source: Remark 7.1.10, Chapter 7, Section 1. -/
theorem jensenInequalityForConditionalExpectation
    (M : MeasurableSystem.{u}) (f : M.X → ℝ) (φ : ℝ → ℝ)
    (𝓕 : Set (Set M.X))
    (hprob : IsProbabilityMeasurableSystem M) (h𝓕 : isSubSigmaAlgebra M 𝓕)
    (hf : Integrable f M.μ) (hbound : ∀ᵐ x ∂M.μ, f x ∈ Set.Icc 0 1)
    (hφ : ConvexOn ℝ (Set.Icc 0 1) φ) :
    ∀ᵐ x ∂M.μ,
      φ (condExp (MeasurableSpace.generateFrom 𝓕) M.μ f x) ≤
        condExp (MeasurableSpace.generateFrom 𝓕) M.μ (φ ∘ f) x := by
  sorry

/-- Source: Definition 7.1.11, Chapter 7, Section 1. -/
def independentMeasurablePartitions (M : MeasurableSystem.{u})
    (α β : FiniteMeasurablePartition M) : Prop :=
  independentPartitions M α β

/-- Source: Proposition 7.1.12, Chapter 7, Section 1. -/
theorem independentPartitions_entropyCharacterizations
    (M : MeasurableSystem.{u}) (α β : FiniteMeasurablePartition M)
    (hM : Chapter01.IsMeasurePreservingSystem M) :
    (independentPartitions M α β ↔
      partitionEntropy M (joinPartition M α β) =
        partitionEntropy M α + partitionEntropy M β) ∧
    (independentPartitions M α β ↔
      conditionalEntropy M α (partitionSigmaAlgebra M β) = partitionEntropy M α) := by
  sorry

/-- Source: Lemma 7.1.13, Chapter 7, Section 1. -/
theorem subadditiveSequence_limitEqualsInf
    (a : ℕ -> ℝ) :
    (∀ n, 0 ≤ a n) -> (∀ m n : ℕ, a (m + n) ≤ a m + a n) ->
      Tendsto (fun n : ℕ => a (n + 1) / (n + 1 : ℝ)) atTop
        (nhds (sInf {r : ℝ | ∃ n : ℕ, 0 < n ∧ r = a n / (n : ℝ)})) := by
  sorry

/-- Source: Proposition 7.1.14, Chapter 7, Section 1. -/
theorem iteratedPartitionEntropy_subadditiveAndLimit
    (M : MeasurableSystem.{u}) (α : FiniteMeasurablePartition M)
    (hM : Chapter01.IsMeasurePreservingSystem M) :
    (∀ m n : ℕ,
      partitionEntropy M (iteratedJoinPartition M α (m + n)) ≤
        partitionEntropy M (iteratedJoinPartition M α m) +
          partitionEntropy M (iteratedJoinPartition M α n)) ∧
    Tendsto (fun n : ℕ =>
      partitionEntropy M (iteratedJoinPartition M α (n + 1)) / (n + 1 : ℝ))
      atTop (nhds (partitionEntropyRate M α)) := by
  sorry

/-- Source: Definition 7.1.15, Chapter 7, Section 1. -/
def entropyOfTransformationWithRespectToPartition
    (M : MeasurableSystem.{u}) (α : FiniteMeasurablePartition M) : ℝ :=
  partitionEntropyRate M α

/-- Source: Definition 7.1.16, Chapter 7, Section 1. -/
def entropyOfMeasurePreservingTransformation (M : MeasurableSystem.{u}) : EReal :=
  measureEntropy M

/-- Source: Proposition 7.1.17, Chapter 7, Section 1. -/
theorem measureEntropy_factorMonotonicity_and_isomorphismInvariance
    (M : MeasurableSystem.{u}) (N : MeasurableSystem.{v}) (π : M.X -> N.X) :
    (Chapter01.IsFactorMap M N π -> measureEntropy N ≤ measureEntropy M) ∧
      (Chapter01.IsIsomorphicSystems M N -> measureEntropy M = measureEntropy N) := by
  sorry

/-- Source: Proposition 7.1.18, Chapter 7, Section 1. -/
theorem partitionEntropyRate_controlledByApproximation
    (M : MeasurableSystem.{u}) (α β : FiniteMeasurablePartition M)
    (hM : Chapter01.IsMeasurePreservingSystem M) :
    partitionEntropyRate M α ≤ partitionEntropyRate M β +
      conditionalEntropy M α (partitionSigmaAlgebra M β) := by
  sorry

/-- Source: Corollary 7.1.19, Chapter 7, Section 1. -/
theorem entropyDistance_boundForPartitionEntropyRates
    (M : MeasurableSystem.{u}) (α β : FiniteMeasurablePartition M)
    (hM : Chapter01.IsMeasurePreservingSystem M) :
    |partitionEntropyRate M α - partitionEntropyRate M β| ≤ partitionDistance M α β := by
  sorry

/-- Source: Proposition 7.1.20, Chapter 7, Section 1. -/
theorem entropyOfPositivePowers
    (M : MeasurableSystem.{u}) (m : ℕ)
    (hM : Chapter01.IsMeasurePreservingSystem M) :
    measureEntropy (measurableIterateSystem M m) = (m : EReal) * measureEntropy M := by
  sorry

/-- Source: Remark 7.1.21, Chapter 7, Section 1. -/
theorem entropyForInvertibleSystemsAndIntegerPowers
    (M : MeasurableSystem.{u})
    (hM : Chapter01.IsMeasurePreservingSystem M) :
    Chapter01.IsInvertibleMeasurePreservingMap
      {A : Set M.X | @MeasurableSet M.X M.measurableSpace A} M.μ
      {A : Set M.X | @MeasurableSet M.X M.measurableSpace A} M.μ M.T ->
      ∃ inv : M.X -> M.X,
        (∀ α : FiniteMeasurablePartition M,
          partitionEntropyRate { M with T := inv } (finitePartitionForMap M inv α) =
            partitionEntropyRate M α) ∧
        ∀ m : ℤ, measureEntropy (measurableIntegerPowerSystem M inv m) =
          (m.natAbs : EReal) * measureEntropy M := by
  sorry

end Section01
end Chapter07
