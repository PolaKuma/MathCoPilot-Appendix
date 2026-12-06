import Exp2.Sobolev.StandardSpace

/-! The moment and trace conditions of the reference and physical Gauss–Radau projections. -/

open MeasureTheory
open scoped MeasureTheory

noncomputable section
namespace Exp2

/-- Equation (14) for all of `P_{k-1}`, including its zero element when `k = 0`. -/
theorem gaussRadau_moment (k : ℕ) (w : SobolevMapOn (k + 1) referenceCell)
    (v : MomentPoly k) :
    (∫ x, ((gaussRadau k w).1.eval x - w x) * v.1.eval x
      ∂(volume.restrict referenceCell)) = 0 := by
  by_cases hz : v.1 = 0
  · simp [hz]
  · exact (gaussRadau_spec k w).1 v.1
      ((Polynomial.natDegree_lt_iff_degree_lt hz).2 (Polynomial.mem_degreeLT.1 v.2))

/-- The two source conditions on the reference Sobolev space. The trace is
computed from the continuous representative of the zeroth `L²` class. -/
theorem standardGaussRadau_moment_and_trace (k : ℕ)
    (w : StandardSobolevOnReference (k + 1)) :
    (∀ v : MomentPoly k,
      (∫ x, ((standardGaussRadau k w).1.eval x - w.derivativeFn 0 x) * v.1.eval x
        ∂(volume.restrict referenceCell)) = 0) ∧
    (standardGaussRadau k w).1.eval 1 = w.continuousRepresentative k 1 := by
  refine ⟨?_, (gaussRadau_spec k (w.continuousRepresentative k)).2⟩
  intro v
  rw [← gaussRadau_moment k (w.continuousRepresentative k) v]
  apply integral_congr_ae
  have h := w.continuousRepresentative_ae k 0 (Nat.zero_le (k + 1))
  rw [(w.continuousRepresentative k).derivative_zero] at h
  filter_upwards [h] with x hx
  change ((gaussRadau k (w.continuousRepresentative k)).1.eval x - w.derivativeFn 0 x) *
    v.1.eval x = _
  rw [← hx]

/-- The physical-cell projection satisfies the right trace equation after
transporting the trace from the reference interval. -/
theorem standardPhysicalProjection_right_trace (k : ℕ) {a h : ℝ} (hh : 0 < h)
    (w : StandardSobolevOnCell (k + 1) a h) :
    standardPhysicalProjection k hh w (a + h) = (w.pullback hh).continuousRepresentative k 1 := by
  have hendpoint : (a + h - a) / h = 1 := by
    rw [add_sub_cancel_left, div_self hh.ne']
  rw [standardPhysicalProjection, hendpoint]
  exact (standardGaussRadau_moment_and_trace k (w.pullback hh)).2

/-- Affine pullback of a real polynomial preserves the upper bound on degree. -/
private theorem natDegree_comp_affine_le (p : Polynomial ℝ) (a h : ℝ) :
    (p.comp (Polynomial.C a + Polynomial.C h * Polynomial.X)).natDegree ≤ p.natDegree := by
  have hAffine : (Polynomial.C a + Polynomial.C h * Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by
    apply (Polynomial.natDegree_add_le _ _).trans
    rw [max_le_iff]
    exact ⟨by simp, Polynomial.natDegree_mul_le.trans (by simp)⟩
  exact Polynomial.natDegree_comp_le.trans (by
    simpa using Nat.mul_le_mul_left p.natDegree hAffine)

/-- The physical projection belongs to `P_k` in the physical coordinate. -/
theorem standardPhysicalProjection_isPolynomial (k : ℕ) {a h : ℝ} (hh : 0 < h)
    (w : StandardSobolevOnCell (k + 1) a h) :
    ∃ p : PolyLE k, standardPhysicalProjection k hh w = fun x => p.1.eval x := by
  let p := (standardGaussRadau k (w.pullback hh)).1
  let q := p.comp (Polynomial.C (-a / h) + Polynomial.C h⁻¹ * Polynomial.X)
  have hdeg : p.natDegree ≤ k := (mem_PolyLE_iff).1 (standardGaussRadau k (w.pullback hh)).2
  refine ⟨⟨q, (mem_PolyLE_iff).2 ((natDegree_comp_affine_le p (-a / h) h⁻¹).trans hdeg)⟩, ?_⟩
  funext x
  change p.eval ((x - a) / h) = q.eval x
  simp only [q, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_mul, Polynomial.eval_X]
  congr 1
  ring

/-- The physical-cell error is orthogonal to every polynomial in `P_{k-1}`
expressed directly in the physical coordinate. -/
theorem standardPhysicalProjection_moment (k : ℕ) {a h : ℝ} (hh : 0 < h)
    (w : StandardSobolevOnCell (k + 1) a h) (v : MomentPoly k) :
    (∫ y, (standardPhysicalProjection k hh w y - w.derivativeFn 0 y) * v.1.eval y
      ∂(volume.restrict (cell a h : Set ℝ))) = 0 := by
  let q : Polynomial ℝ := v.1.comp (Polynomial.C a + Polynomial.C h * Polynomial.X)
  have hq : q ∈ MomentPoly k := by
    by_cases hv : v.1 = 0
    · simp [q, hv]
    · exact mem_MomentPoly_of_natDegree_lt ((natDegree_comp_affine_le v.1 a h).trans_lt
        ((Polynomial.natDegree_lt_iff_degree_lt hv).2 (Polynomial.mem_degreeLT.1 v.2)))
  let F : ℝ → ℝ := fun y =>
    (standardPhysicalProjection k hh w y - w.derivativeFn 0 y) * v.1.eval y
  have hchange := Exp2AffineMeasure.setIntegral_comp_affine_Ioo F (a := a) hh
  have hzero : (∫ x, F (a + h * x) ∂(volume.restrict referenceCell)) = 0 := by
    rw [← gaussRadau_moment k ((w.pullback hh).continuousRepresentative k) ⟨q, hq⟩]
    apply integral_congr_ae
    filter_upwards [w.continuousRepresentative_zero_ae k hh] with x hx
    have hcoord : (a + h * x - a) / h = x := by
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hh.ne']
    have hw0 : w.derivativeFn 0 (a + h * x) = (w.pullback hh).continuousRepresentative k x := by
      simpa only [w.derivativeFn_eq (Nat.zero_le (k + 1))] using hx.symm
    dsimp only [F, standardPhysicalProjection]
    rw [hcoord, hw0]
    simp [standardGaussRadau, q]
  have hzero' : (∫ x in Set.Ioo (0 : ℝ) 1, F (a + h * x)) = 0 := by
    simpa [referenceCell, cell] using hzero
  rw [hzero', smul_eq_mul] at hchange
  have hscaled := hchange.symm
  exact (mul_eq_zero.mp hscaled).resolve_left (inv_ne_zero hh.ne')

end Exp2
