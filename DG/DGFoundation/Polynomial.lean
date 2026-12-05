import DGFoundation.IntervalSobolev
import Mathlib.RingTheory.Polynomial.Basic

/-! Polynomial spaces and evaluation on the reference interval. -/

open scoped ENNReal MeasureTheory Topology
open MeasureTheory Set Filter

noncomputable section

namespace Exp2

/-- Real polynomials of degree at most `k`, represented by Mathlib's linear submodule of
polynomials of degree strictly less than `k + 1`.  The equivalence with the original predicate
`natDegree p ≤ k` is `Polynomial.degreeLT_succ_eq_degreeLE`. -/
abbrev PolyLE (k : ℕ) := Polynomial.degreeLT ℝ (k + 1)

/-- Membership in the linear polynomial submodule is exactly the original degree bound. -/
theorem mem_PolyLE_iff {k : ℕ} {p : Polynomial ℝ} :
    p ∈ PolyLE k ↔ p.natDegree ≤ k := by
  change p ∈ Polynomial.degreeLT ℝ (k + 1) ↔ p.natDegree ≤ k
  rw [Polynomial.degreeLT_succ_eq_degreeLE, Polynomial.mem_degreeLE,
    Polynomial.natDegree_le_iff_degree_le]

/-- Evaluation of a real polynomial is continuous as a function of the evaluation point. -/
theorem polynomial_eval_continuous (p : Polynomial ℝ) :
    Continuous (fun x : ℝ ↦ p.eval x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simpa using hp.add hq
  | monomial n a =>
      simpa [Polynomial.eval_monomial] using
        (continuous_const.mul (continuous_id.pow n) :
          Continuous (fun x : ℝ ↦ a * x ^ n))

/-- Polynomial evaluation is integrable on the bounded reference interval. -/
theorem polynomial_eval_integrable_reference (p : Polynomial ℝ) :
    Integrable (fun x : ℝ ↦ p.eval x) (volume.restrict referenceCell) := by
  have hIcc : IntegrableOn (fun x : ℝ ↦ p.eval x) (Set.Icc 0 1) volume :=
    (polynomial_eval_continuous p).integrableOn_Icc
  apply hIcc.mono_set
  intro x hx
  exact ⟨le_of_lt hx.1, le_of_lt (by simpa using hx.2)⟩

end Exp2
