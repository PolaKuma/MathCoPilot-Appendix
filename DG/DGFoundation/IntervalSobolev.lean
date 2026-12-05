import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Interval geometry and the real Sobolev spaces used in both DG examples. -/

open scoped ENNReal MeasureTheory Topology
open MeasureTheory Set Filter

noncomputable section

namespace Exp2

/-- The open physical cell `(a, a + h)`.  The reference cell is `cell 0 1`. -/
def cell (a h : ℝ) : TopologicalSpace.Opens ℝ :=
  ⟨Set.Ioo a (a + h), isOpen_Ioo⟩

/-- The reference interval `I-hat = (0,1)`. -/
abbrev referenceCell : TopologicalSpace.Opens ℝ := cell 0 1

/-- `g` is the distributional derivative of `f` on `Ω`, tested against smooth compactly
supported real-valued functions on `Ω`. -/
def WeakDerivativeOn (Ω : TopologicalSpace.Opens ℝ) (f g : ℝ → ℝ) : Prop :=
  ∀ φ : TestFunction Ω ℝ ⊤,
    (∫ x, f x * deriv φ x ∂(volume.restrict (Ω : Set ℝ))) =
      -(∫ x, g x * φ x ∂(volume.restrict (Ω : Set ℝ)))

/-- A concrete representative of an integer-order real Sobolev function on `Ω`.
The zeroth derivative is required to be continuous on `closure Ω`, fixing the endpoint trace
representative used by the Gauss--Radau condition. -/
structure SobolevMapOn (n : ℕ) (Ω : TopologicalSpace.Opens ℝ) where
  toFun : ℝ → ℝ
  derivative : ℕ → ℝ → ℝ
  derivative_zero : derivative 0 = toFun
  continuousOn : ContinuousOn toFun (closure (Ω : Set ℝ))
  memLp_derivative : ∀ j ≤ n, MemLp (derivative j) 2 (volume.restrict (Ω : Set ℝ))
  weakDerivative_succ : ∀ j < n, WeakDerivativeOn Ω (derivative j) (derivative (j + 1))

/- These two closure lemmas isolate the only analytic input needed to make the concrete
Sobolev representative type linear: sums and constant scalar multiples of weak derivatives are
weak derivatives.  Their proofs use `MemLp`/Hölder and linearity of the Bochner integral. -/
theorem WeakDerivativeOn.add_of_memLp
    {Ω : TopologicalSpace.Opens ℝ} {f₁ g₁ f₂ g₂ : ℝ → ℝ}
    (h₁ : WeakDerivativeOn Ω f₁ g₁) (h₂ : WeakDerivativeOn Ω f₂ g₂)
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ω : Set ℝ)))
    (hg₁ : MemLp g₁ 2 (volume.restrict (Ω : Set ℝ)))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ω : Set ℝ)))
    (hg₂ : MemLp g₂ 2 (volume.restrict (Ω : Set ℝ))) :
    WeakDerivativeOn Ω (f₁ + f₂) (g₁ + g₂) := by
  intro φ
  let μ := volume.restrict (Ω : Set ℝ)
  have hφ : MemLp (φ : ℝ → ℝ) 2 μ :=
    φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  have hderivφ : MemLp (deriv φ) 2 μ :=
    (φ.contDiff.continuous_deriv (by simp)).memLp_of_hasCompactSupport
      φ.hasCompactSupport.deriv
  have hf₁φ : Integrable (f₁ * deriv φ) μ := hf₁.integrable_mul hderivφ
  have hf₂φ : Integrable (f₂ * deriv φ) μ := hf₂.integrable_mul hderivφ
  have hg₁φ : Integrable (g₁ * (φ : ℝ → ℝ)) μ := hg₁.integrable_mul hφ
  have hg₂φ : Integrable (g₂ * (φ : ℝ → ℝ)) μ := hg₂.integrable_mul hφ
  have hleft :
      (∫ x, f₁ x * deriv φ x + f₂ x * deriv φ x ∂μ) =
        (∫ x, f₁ x * deriv φ x ∂μ) + (∫ x, f₂ x * deriv φ x ∂μ) := by
    simpa only [Pi.add_apply, Pi.mul_apply] using integral_add hf₁φ hf₂φ
  have hright :
      (∫ x, g₁ x * φ x + g₂ x * φ x ∂μ) =
        (∫ x, g₁ x * φ x ∂μ) + (∫ x, g₂ x * φ x ∂μ) := by
    simpa only [Pi.add_apply, Pi.mul_apply] using integral_add hg₁φ hg₂φ
  change (∫ x, (f₁ x + f₂ x) * deriv φ x ∂μ) =
    -(∫ x, (g₁ x + g₂ x) * φ x ∂μ)
  simp_rw [add_mul]
  rw [hleft, hright, h₁ φ, h₂ φ]
  ring

theorem WeakDerivativeOn.const_smul
    {Ω : TopologicalSpace.Opens ℝ} (c : ℝ) {f g : ℝ → ℝ}
    (h : WeakDerivativeOn Ω f g) :
    WeakDerivativeOn Ω (c • f) (c • g) := by
  intro φ
  let μ := volume.restrict (Ω : Set ℝ)
  change (∫ x, (c * f x) * deriv φ x ∂μ) =
    -(∫ x, (c * g x) * φ x ∂μ)
  simp_rw [mul_assoc]
  rw [integral_const_mul, integral_const_mul, h φ]
  ring

instance {n : ℕ} {Ω : TopologicalSpace.Opens ℝ} :
    CoeFun (SobolevMapOn n Ω) (fun _ ↦ ℝ → ℝ) :=
  ⟨SobolevMapOn.toFun⟩

instance {n : ℕ} {Ω : TopologicalSpace.Opens ℝ} : Zero (SobolevMapOn n Ω) where
  zero :=
    { toFun := 0
      derivative := 0
      derivative_zero := by funext x; simp
      continuousOn := continuousOn_const
      memLp_derivative := by
        intro j hj
        exact MemLp.zero
      weakDerivative_succ := by
        intro j hj φ
        simp }

instance {n : ℕ} {Ω : TopologicalSpace.Opens ℝ} : Add (SobolevMapOn n Ω) where
  add u v :=
    { toFun := u.toFun + v.toFun
      derivative := u.derivative + v.derivative
      derivative_zero := by
        funext x
        simp [u.derivative_zero, v.derivative_zero]
      continuousOn := u.continuousOn.add v.continuousOn
      memLp_derivative := by
        intro j hj
        exact MemLp.add (u.memLp_derivative j hj) (v.memLp_derivative j hj)
      weakDerivative_succ := by
        intro j hj
        exact WeakDerivativeOn.add_of_memLp
          (u.weakDerivative_succ j hj) (v.weakDerivative_succ j hj)
          (u.memLp_derivative j (Nat.le_of_lt hj))
          (u.memLp_derivative (j + 1) (Nat.succ_le_of_lt hj))
          (v.memLp_derivative j (Nat.le_of_lt hj))
          (v.memLp_derivative (j + 1) (Nat.succ_le_of_lt hj)) }

instance {n : ℕ} {Ω : TopologicalSpace.Opens ℝ} : Neg (SobolevMapOn n Ω) where
  neg u :=
    { toFun := -u.toFun
      derivative := -u.derivative
      derivative_zero := by
        funext x
        simp [u.derivative_zero]
      continuousOn := u.continuousOn.neg
      memLp_derivative := by
        intro j hj
        have h := (u.memLp_derivative j hj).const_smul (-1)
        change MemLp (fun x ↦ -u.derivative j x) 2 (volume.restrict (Ω : Set ℝ))
        simpa using h
      weakDerivative_succ := by
        intro j hj
        have h := WeakDerivativeOn.const_smul (-1) (u.weakDerivative_succ j hj)
        change WeakDerivativeOn Ω (fun x ↦ -u.derivative j x)
          (fun x ↦ -u.derivative (j + 1) x)
        simpa using h }

instance {n : ℕ} {Ω : TopologicalSpace.Opens ℝ} : SMul ℝ (SobolevMapOn n Ω) where
  smul c u :=
    { toFun := c • u.toFun
      derivative := c • u.derivative
      derivative_zero := by
        funext x
        simp [u.derivative_zero]
      continuousOn := u.continuousOn.const_smul c
      memLp_derivative := by
        intro j hj
        exact (u.memLp_derivative j hj).const_smul c
      weakDerivative_succ := by
        intro j hj
        exact WeakDerivativeOn.const_smul c (u.weakDerivative_succ j hj) }

@[ext] theorem SobolevMapOn.ext {n : ℕ} {Ω : TopologicalSpace.Opens ℝ}
    {u v : SobolevMapOn n Ω}
    (hFun : u.toFun = v.toFun) (hDeriv : u.derivative = v.derivative) : u = v := by
  cases u
  cases v
  simp_all

instance {n : ℕ} {Ω : TopologicalSpace.Opens ℝ} : AddCommGroup (SobolevMapOn n Ω) where
  add := (· + ·)
  add_assoc := by
    intro u v w
    apply SobolevMapOn.ext
    · funext x
      change (u.toFun x + v.toFun x) + w.toFun x = u.toFun x + (v.toFun x + w.toFun x)
      ring
    · funext j x
      change (u.derivative j x + v.derivative j x) + w.derivative j x =
        u.derivative j x + (v.derivative j x + w.derivative j x)
      ring
  zero := 0
  zero_add := by
    intro u
    apply SobolevMapOn.ext
    · funext x
      change (0 : ℝ) + u.toFun x = u.toFun x
      ring
    · funext j x
      change (0 : ℝ) + u.derivative j x = u.derivative j x
      ring
  add_zero := by
    intro u
    apply SobolevMapOn.ext
    · funext x
      change u.toFun x + (0 : ℝ) = u.toFun x
      ring
    · funext j x
      change u.derivative j x + (0 : ℝ) = u.derivative j x
      ring
  neg := Neg.neg
  neg_add_cancel := by
    intro u
    apply SobolevMapOn.ext
    · funext x
      change -u.toFun x + u.toFun x = 0
      ring
    · funext j x
      change -u.derivative j x + u.derivative j x = 0
      ring
  add_comm := by
    intro u v
    apply SobolevMapOn.ext
    · funext x
      change u.toFun x + v.toFun x = v.toFun x + u.toFun x
      ring
    · funext j x
      change u.derivative j x + v.derivative j x = v.derivative j x + u.derivative j x
      ring
  nsmul := nsmulRec
  nsmul_zero := by intro u; rfl
  nsmul_succ := by intro n u; rfl
  zsmul := zsmulRec
  zsmul_zero' := by intro u; rfl
  zsmul_succ' := by intro n u; rfl
  zsmul_neg' := by intro n u; rfl

instance {n : ℕ} {Ω : TopologicalSpace.Opens ℝ} : Module ℝ (SobolevMapOn n Ω) where
  one_smul := by
    intro u
    apply SobolevMapOn.ext
    · funext x
      change (1 : ℝ) • u.toFun x = u.toFun x
      simp
    · funext j x
      change (1 : ℝ) • u.derivative j x = u.derivative j x
      simp
  mul_smul := by
    intro a b u
    apply SobolevMapOn.ext
    · funext x
      change (a * b) • u.toFun x = a • b • u.toFun x
      simp only [smul_eq_mul]
      ring
    · funext j x
      change (a * b) • u.derivative j x = a • b • u.derivative j x
      simp only [smul_eq_mul]
      ring
  smul_zero := by
    intro c
    apply SobolevMapOn.ext
    · funext x
      change c • (0 : ℝ) = 0
      simp
    · funext j x
      change c • (0 : ℝ) = 0
      simp
  smul_add := by
    intro c u v
    apply SobolevMapOn.ext
    · funext x
      change c • (u.toFun x + v.toFun x) = c • u.toFun x + c • v.toFun x
      simp only [smul_eq_mul]
      ring
    · funext j x
      change c • (u.derivative j x + v.derivative j x) =
        c • u.derivative j x + c • v.derivative j x
      simp only [smul_eq_mul]
      ring
  add_smul := by
    intro a b u
    apply SobolevMapOn.ext
    · funext x
      change (a + b) • u.toFun x = a • u.toFun x + b • u.toFun x
      simp only [smul_eq_mul]
      ring
    · funext j x
      change (a + b) • u.derivative j x =
        a • u.derivative j x + b • u.derivative j x
      simp only [smul_eq_mul]
      ring
  zero_smul := by
    intro u
    apply SobolevMapOn.ext
    · funext x
      change (0 : ℝ) • u.toFun x = 0
      simp
    · funext j x
      change (0 : ℝ) • u.derivative j x = 0
      simp

/-- The real `L²(Ω)` norm, expressed through Mathlib's `eLpNorm`. -/
def l2NormOn (Ω : TopologicalSpace.Opens ℝ) (f : ℝ → ℝ) : ℝ :=
  (eLpNorm f 2 (volume.restrict (Ω : Set ℝ))).toReal

/-- The order-`n` Sobolev seminorm: the `L²` norm of the top weak derivative. -/
def sobolevSeminorm {n : ℕ} {Ω : TopologicalSpace.Opens ℝ}
    (w : SobolevMapOn n Ω) : ℝ :=
  l2NormOn Ω (w.derivative n)

/-- The standard integer-order `Hⁿ` norm, used only in the bounded-functional step. -/
def sobolevNorm {n : ℕ} {Ω : TopologicalSpace.Opens ℝ}
    (w : SobolevMapOn n Ω) : ℝ :=
  Real.sqrt (∑ j ∈ Finset.range (n + 1), (l2NormOn Ω (w.derivative j)) ^ 2)

/-- Regard a test function supported in a smaller open set as a test function
in a larger open set.  The underlying smooth compactly supported function is
unchanged. -/
def testFunctionMonoOpen {Ω₁ Ω₂ : TopologicalSpace.Opens ℝ}
    (hΩ : (Ω₁ : Set ℝ) ⊆ (Ω₂ : Set ℝ))
    (φ : TestFunction Ω₁ ℝ ⊤) : TestFunction Ω₂ ℝ ⊤ where
  toFun := φ
  contDiff' := φ.contDiff
  hasCompactSupport' := φ.hasCompactSupport
  tsupport_subset' := φ.tsupport_subset.trans hΩ

@[simp] theorem testFunctionMonoOpen_apply
    {Ω₁ Ω₂ : TopologicalSpace.Opens ℝ}
    (hΩ : (Ω₁ : Set ℝ) ⊆ (Ω₂ : Set ℝ))
    (φ : TestFunction Ω₁ ℝ ⊤) (x : ℝ) :
    testFunctionMonoOpen hΩ φ x = φ x := rfl

/-- An integral whose integrand is supported in a smaller open set is
unchanged when the ambient restricted measure is enlarged. -/
theorem integral_restrict_eq_of_tsupport_subset
    {Ω₁ Ω₂ : TopologicalSpace.Opens ℝ}
    (hΩ : (Ω₁ : Set ℝ) ⊆ (Ω₂ : Set ℝ))
    {F : ℝ → ℝ} (hF : Function.support F ⊆ (Ω₁ : Set ℝ)) :
    (∫ x, F x ∂(volume.restrict (Ω₁ : Set ℝ))) =
      ∫ x, F x ∂(volume.restrict (Ω₂ : Set ℝ)) := by
  calc
    _ = ∫ x, (Ω₁ : Set ℝ).indicator F x ∂volume :=
      (integral_indicator (μ := volume) Ω₁.2.measurableSet).symm
    _ = ∫ x, (Ω₂ : Set ℝ).indicator F x ∂volume := by
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx₁ : x ∈ (Ω₁ : Set ℝ)
      · have hx₂ := hΩ hx₁
        simp [hx₁, hx₂]
      · have hFx : F x = 0 := by
          by_contra hne
          exact hx₁ (hF hne)
        by_cases hx₂ : x ∈ (Ω₂ : Set ℝ)
        · simp [Set.indicator, hx₁, hx₂, hFx]
        · simp [Set.indicator, hx₁, hx₂]
    _ = _ := integral_indicator (μ := volume) Ω₂.2.measurableSet

/-- Distributional weak derivatives are local: restriction from a larger
open interval to a smaller one preserves the weak-derivative relation. -/
theorem WeakDerivativeOn.mono_open
    {Ω₁ Ω₂ : TopologicalSpace.Opens ℝ}
    (hΩ : (Ω₁ : Set ℝ) ⊆ (Ω₂ : Set ℝ))
    {f g : ℝ → ℝ} (hfg : WeakDerivativeOn Ω₂ f g) :
    WeakDerivativeOn Ω₁ f g := by
  intro φ
  let ψ : TestFunction Ω₂ ℝ ⊤ := testFunctionMonoOpen hΩ φ
  have hweak := hfg ψ
  have hleftSupport :
      Function.support (fun x ↦ f x * deriv φ x) ⊆ (Ω₁ : Set ℝ) := by
    intro x hx
    have hderiv : deriv φ x ≠ 0 := by
      intro hz
      exact hx (by simp [hz])
    exact φ.tsupport_subset (support_deriv_subset hderiv)
  have hrightSupport :
      Function.support (fun x ↦ g x * φ x) ⊆ (Ω₁ : Set ℝ) := by
    intro x hx
    have hφ : φ x ≠ 0 := by
      intro hz
      exact hx (by simp [hz])
    exact φ.tsupport_subset (subset_tsupport _ hφ)
  have hleft := integral_restrict_eq_of_tsupport_subset hΩ hleftSupport
  have hright := integral_restrict_eq_of_tsupport_subset hΩ hrightSupport
  simpa [ψ, WeakDerivativeOn, hleft, hright] using hweak

/-- Weak derivatives on an arbitrary open set are invariant under changing
both representatives almost everywhere. -/
theorem WeakDerivativeOn.congr_ae {Ω : TopologicalSpace.Opens ℝ}
    {f f' g g' : ℝ → ℝ} (hfg : WeakDerivativeOn Ω f g)
    (hff' : f =ᵐ[volume.restrict (Ω : Set ℝ)] f')
    (hgg' : g =ᵐ[volume.restrict (Ω : Set ℝ)] g') :
    WeakDerivativeOn Ω f' g' := by
  intro φ
  calc
    (∫ x, f' x * deriv φ x ∂(volume.restrict (Ω : Set ℝ))) =
        ∫ x, f x * deriv φ x ∂(volume.restrict (Ω : Set ℝ)) := by
          apply integral_congr_ae
          filter_upwards [hff'] with x hx
          rw [hx]
    _ = -(∫ x, g x * φ x ∂(volume.restrict (Ω : Set ℝ))) := hfg φ
    _ = -(∫ x, g' x * φ x ∂(volume.restrict (Ω : Set ℝ))) := by
          congr 1
          apply integral_congr_ae
          filter_upwards [hgg'] with x hx
          rw [hx]

/-- Integer-order Sobolev classes on an open set, represented by their chain of
`L²` weak derivatives from order zero through order `n`. -/
structure StandardSobolevOn (n : ℕ) (Ω : TopologicalSpace.Opens ℝ) where
  derivative : Fin (n + 1) → Lp ℝ 2 (volume.restrict (Ω : Set ℝ))
  weakDerivative_succ : ∀ (j : ℕ) (hj : j < n),
    WeakDerivativeOn Ω
      (derivative ⟨j, Nat.lt_succ_iff.mpr (Nat.le_of_lt hj)⟩ : ℝ → ℝ)
      (derivative ⟨j + 1, Nat.lt_succ_iff.mpr (Nat.succ_le_of_lt hj)⟩ : ℝ → ℝ)

namespace StandardSobolevOn

variable {Ω : TopologicalSpace.Opens ℝ}

/-- A total function-valued representative of the `j`th `Lp` derivative class.  Values above
the Sobolev order are set to zero and are never part of the public semantics. -/
def derivativeFn {n : ℕ} (w : StandardSobolevOn n Ω) (j : ℕ) : ℝ → ℝ :=
  if h : j ≤ n then
    (w.derivative ⟨j, by omega⟩ : ℝ → ℝ)
  else
    0

@[simp] theorem derivativeFn_eq {n : ℕ} (w : StandardSobolevOn n Ω)
    {j : ℕ} (hj : j ≤ n) :
    w.derivativeFn j = (w.derivative ⟨j, by omega⟩ : ℝ → ℝ) := by
  simp [derivativeFn, hj]

theorem derivativeFn_memLp {n : ℕ} (w : StandardSobolevOn n Ω)
    {j : ℕ} (hj : j ≤ n) :
    MemLp (w.derivativeFn j) 2 (volume.restrict (Ω : Set ℝ)) := by
  rw [w.derivativeFn_eq hj]
  exact Lp.memLp _

theorem derivativeFn_weakDerivative_succ {n : ℕ}
    (w : StandardSobolevOn n Ω) {j : ℕ} (hj : j < n) :
    WeakDerivativeOn Ω (w.derivativeFn j) (w.derivativeFn (j + 1)) := by
  rw [w.derivativeFn_eq (Nat.le_of_lt hj),
    w.derivativeFn_eq (Nat.succ_le_of_lt hj)]
  exact w.weakDerivative_succ j hj

end StandardSobolevOn

end Exp2
