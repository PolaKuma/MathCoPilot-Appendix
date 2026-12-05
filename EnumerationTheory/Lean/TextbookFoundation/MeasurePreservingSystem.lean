import Mathlib

noncomputable section

open Classical
open scoped BigOperators

namespace Chapter01

universe u v w

/-! Probability spaces and measurable dynamics shared by the textbook chapters. -/

abbrev SetFamily (X : Type u) := Set (Set X)

structure ProbabilitySpaceData where
  X : Type u
  measurableSpace : MeasurableSpace X
  μ : @MeasureTheory.Measure X measurableSpace

structure MeasurePreservingSystemData where
  X : Type u
  measurableSpace : MeasurableSpace X
  μ : @MeasureTheory.Measure X measurableSpace
  T : X -> X

attribute [instance] ProbabilitySpaceData.measurableSpace
  MeasurePreservingSystemData.measurableSpace

namespace ProbabilitySpaceData

def 𝓧 (P : ProbabilitySpaceData) : SetFamily P.X :=
  {A | MeasurableSet A}

def integral (P : ProbabilitySpaceData) (f : P.X -> ℂ) : ℂ :=
  ∫ x, f x ∂P.μ

def lpMember (P : ProbabilitySpaceData) (p : ENNReal) (f : P.X -> ℂ) : Prop :=
  MeasureTheory.MemLp f p P.μ

def lpNorm (P : ProbabilitySpaceData) (p : ENNReal) (f : P.X -> ℂ) : ℝ :=
  (MeasureTheory.eLpNorm f p P.μ).toReal

end ProbabilitySpaceData

namespace MeasurePreservingSystemData

def 𝓧 (S : MeasurePreservingSystemData) : SetFamily S.X :=
  {A | MeasurableSet A}

def integral (S : MeasurePreservingSystemData) (f : S.X -> ℂ) : ℂ :=
  ∫ x, f x ∂S.μ

def lpMember (S : MeasurePreservingSystemData) (p : ENNReal) (f : S.X -> ℂ) : Prop :=
  MeasureTheory.MemLp f p S.μ

def lpNorm (S : MeasurePreservingSystemData) (p : ENNReal) (f : S.X -> ℂ) : ℝ :=
  (MeasureTheory.eLpNorm f p S.μ).toReal

end MeasurePreservingSystemData

def MeasurePreservingSystemData.toProbabilitySpace (S : MeasurePreservingSystemData.{u}) :
    ProbabilitySpaceData.{u} where
  X := S.X
  measurableSpace := S.measurableSpace
  μ := S.μ

def IsProbabilitySpace (P : ProbabilitySpaceData.{u}) : Prop :=
  MeasureTheory.IsProbabilityMeasure P.μ

/-- Source: Definition 1.1.1(a), measurable transformation. -/
def IsMeasurableMap {X : Type u} {Y : Type v}
    (𝓧 : SetFamily X) (𝓨 : SetFamily Y) (T : X -> Y) : Prop :=
  ∀ B : Set Y, B ∈ 𝓨 -> T ⁻¹' B ∈ 𝓧

/-- Source: Definition 1.1.1(b), measure-preserving transformation. -/
def IsMeasurePreservingMap {X : Type u} {Y : Type v}
    (𝓧 : SetFamily X) (μ : Set X -> ENNReal)
    (𝓨 : SetFamily Y) (ν : Set Y -> ENNReal) (T : X -> Y) : Prop :=
  IsMeasurableMap 𝓧 𝓨 T ∧ ∀ B : Set Y, B ∈ 𝓨 -> μ (T ⁻¹' B) = ν B

/-- Source: Definition 1.1.1(c), invertible measure-preserving transformation. -/
def IsInvertibleMeasurePreservingMap {X : Type u} {Y : Type v}
    (𝓧 : SetFamily X) (μ : Set X -> ENNReal)
    (𝓨 : SetFamily Y) (ν : Set Y -> ENNReal) (T : X -> Y) : Prop :=
  ∃ S : Y -> X,
    IsMeasurePreservingMap 𝓧 μ 𝓨 ν T ∧
      IsMeasurePreservingMap 𝓨 ν 𝓧 μ S ∧
      Function.LeftInverse S T ∧ Function.RightInverse S T

/-- Source: Definition 1.1.2, measure-preserving system. -/
def IsMeasurePreservingSystem (S : MeasurePreservingSystemData.{u}) : Prop :=
  IsProbabilitySpace S.toProbabilitySpace ∧
    MeasureTheory.MeasurePreserving S.T S.μ S.μ

def IsMeasurePreservingOnFullSets (S₁ : MeasurePreservingSystemData.{u})
    (S₂ : MeasurePreservingSystemData.{v}) (M₁ : Set S₁.X) (M₂ : Set S₂.X)
    (φ : S₁.X -> S₂.X) : Prop :=
  M₁ ∈ S₁.𝓧 ∧ M₂ ∈ S₂.𝓧 ∧ S₁.μ M₁ = 1 ∧ S₂.μ M₂ = 1 ∧
    (∀ x ∈ M₁, φ x ∈ M₂) ∧
    ∀ B : Set S₂.X, B ∈ S₂.𝓧 ->
      M₁ ∩ φ ⁻¹' (B ∩ M₂) ∈ S₁.𝓧 ∧
        S₁.μ (M₁ ∩ φ ⁻¹' (B ∩ M₂)) = S₂.μ (B ∩ M₂)

/-- Source: Definition 1.1.3, factor map up to invariant full-measure subsets. -/
def IsFactorMap (S₁ : MeasurePreservingSystemData.{u})
    (S₂ : MeasurePreservingSystemData.{v}) (φ : S₁.X -> S₂.X) : Prop :=
  IsMeasurePreservingSystem S₁ ∧ IsMeasurePreservingSystem S₂ ∧
    ∃ M₁ : Set S₁.X, ∃ M₂ : Set S₂.X,
      S₁.μ M₁ = 1 ∧ S₂.μ M₂ = 1 ∧
        (∀ x ∈ M₁, S₁.T x ∈ M₁) ∧
        (∀ y ∈ M₂, S₂.T y ∈ M₂) ∧
        IsMeasurePreservingOnFullSets S₁ S₂ M₁ M₂ φ ∧
        ∀ x ∈ M₁, φ (S₁.T x) = S₂.T (φ x)

/-- Source: Definition 1.1.3, isomorphism of measure-preserving systems. -/
def IsIsomorphicSystems (S₁ : MeasurePreservingSystemData.{u})
    (S₂ : MeasurePreservingSystemData.{v}) : Prop :=
  IsMeasurePreservingSystem S₁ ∧ IsMeasurePreservingSystem S₂ ∧
  ∃ M₁ : Set S₁.X, ∃ M₂ : Set S₂.X,
  ∃ φ : S₁.X -> S₂.X, ∃ ψ : S₂.X -> S₁.X,
    S₁.μ M₁ = 1 ∧ S₂.μ M₂ = 1 ∧
    (∀ x ∈ M₁, S₁.T x ∈ M₁) ∧ (∀ y ∈ M₂, S₂.T y ∈ M₂) ∧
    IsMeasurePreservingOnFullSets S₁ S₂ M₁ M₂ φ ∧
    IsMeasurePreservingOnFullSets S₂ S₁ M₂ M₁ ψ ∧
    (∀ x ∈ M₁, φ x ∈ M₂ ∧ ψ (φ x) = x ∧
      φ (S₁.T x) = S₂.T (φ x)) ∧
    ∀ y ∈ M₂, ψ y ∈ M₁ ∧ φ (ψ y) = y ∧
      ψ (S₂.T y) = S₁.T (ψ y)

end Chapter01
