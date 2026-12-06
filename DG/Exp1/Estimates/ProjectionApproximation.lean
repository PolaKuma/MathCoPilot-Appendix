import Exp1.Estimates.GlobalL2
import Exp2.Projection.FiniteCoordinates
import Mathlib.Analysis.Calculus.Taylor

open scoped BigOperators ENNReal MeasureTheory
open MeasureTheory Set
open Exp2

noncomputable section
namespace Exp1

private theorem referenceMeasure_univ :
    volume.restrict (referenceCell : Set ℝ) Set.univ = 1 := by
  simp [referenceCell, cell, Real.volume_Ioo]

/-- Uniform stability of the reference Gauss–Radau moment and trace conditions. -/
private theorem referenceProjection_uniform_bound (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (f : ℝ → ℝ) (p : PolyLE k) (B : ℝ), 0 ≤ B →
      ContinuousOn f (Icc 0 1) →
      (∀ x ∈ Icc 0 1, ‖f x‖ ≤ B) →
      (∀ v : Polynomial ℝ, v.natDegree < k →
        (∫ x, (f x - p.1.eval x) * v.eval x ∂(volume.restrict referenceCell)) = 0) →
      p.1.eval 1 = f 1 →
      ∀ x ∈ Icc 0 1, ‖p.1.eval x‖ ≤ A * B := by
  let b := momentBasis k
  have hex (i : Module.Free.ChooseBasisIndex ℝ (MomentPoly k)) :
      ∃ L : ℝ, ∀ x ∈ Icc 0 1, ‖(b i).1.eval x‖ ≤ L :=
    isCompact_Icc.exists_bound_of_continuousOn (polynomial_eval_continuous (b i).1).continuousOn
  choose L hL using hex
  have hL0 i : 0 ≤ L i := (norm_nonneg _).trans (hL i 0 (by simp))
  let S : ℝ := ∑ i, L i
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ ↦ hL0 i)
  have hLS (i : Module.Free.ChooseBasisIndex ℝ (MomentPoly k)) : L i ≤ S :=
    Finset.single_le_sum (fun j _ ↦ hL0 j) (Finset.mem_univ i)
  let M := ‖(radauCoordinateInverse k).toContinuousLinearMap‖
  refine ⟨1 + M * (2 * S) * S, by dsimp [M]; positivity, ?_⟩
  intro f p B hB hf hfB hm ht x hx
  let d := p.1 - Polynomial.C (f 1)
  have hd : d.natDegree ≤ k := by
    apply (Polynomial.natDegree_sub_le _ _).trans
    simpa using (mem_PolyLE_iff.1 p.2)
  let r : MomentPoly k := ⟨endpointQuotient d, endpointQuotient_mem hd⟩
  have hp : p.1 = Polynomial.C (f 1) + (Polynomial.X - Polynomial.C 1) * r.1 := by
    have h := endpoint_decomposition (d := d) (by simp [d, ht])
    change (Polynomial.X - Polynomial.C 1) * r.1 = d at h
    rw [h]
    dsimp [d]
    ring
  have heval (y : ℝ) : p.1.eval y = f 1 + (y - 1) * r.1.eval y := by
    conv_lhs => rw [hp]
    simp
  let μ : Measure ℝ := volume.restrict (referenceCell : Set ℝ)
  have hμuniv : μ univ = 1 := referenceMeasure_univ
  letI : IsFiniteMeasure μ := ⟨by rw [hμuniv]; simp⟩
  have hμ : μ.real univ = 1 := by simp only [measureReal_def, hμuniv, ENNReal.toReal_one]
  have hmem : ∀ᵐ y ∂μ, y ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [ae_restrict_mem (μ := volume) referenceCell.2.measurableSet]
      with y hy
    exact Ioo_subset_Icc_self (by simpa [referenceCell, cell] using hy)
  let data := b.dualBasis.equivFun (weightedMomentMap k r)
  have hdata (i : Module.Free.ChooseBasisIndex ℝ (MomentPoly k)) :
      data i = ∫ y, (f 1 - f y) * (b i).1.eval y ∂μ := by
    rw [show data i = weightedMomentMap k r (b i) from dualCoordinates_apply k _ i]
    change (∫ y, (1 - y) * r.1.eval y * (b i).1.eval y ∂μ) = _
    by_cases hz : (b i).1 = 0
    · simp [hz]
    let v := (b i).1
    have hvdeg : v.natDegree < k :=
      (Polynomial.natDegree_lt_iff_degree_lt hz).2 (Polynomial.mem_degreeLT.1 (b i).2)
    have hleft : Integrable (fun y ↦ (f 1 - f y) * v.eval y) μ := by
      have hcont : ContinuousOn (fun y ↦ (f 1 - f y) * v.eval y) (Icc 0 1) :=
        (continuousOn_const.sub hf).mul (polynomial_eval_continuous v).continuousOn
      exact hcont.integrableOn_Icc.mono_set
        (fun y hy ↦ Ioo_subset_Icc_self (by simpa [referenceCell, cell] using hy))
    have hright := polynomial_weighted_product_integrable r.1 v
    have hzero := hm v hvdeg
    change (∫ y, (f y - p.1.eval y) * v.eval y ∂μ) = 0 at hzero
    have hsplit : (fun y ↦ (f y - p.1.eval y) * v.eval y) =
        fun y ↦ (1 - y) * r.1.eval y * v.eval y - (f 1 - f y) * v.eval y := by
      funext y
      rw [heval]
      ring
    rw [hsplit, integral_sub hright hleft] at hzero
    exact sub_eq_zero.mp hzero
  have h1 : ‖f 1‖ ≤ B := hfB 1 (by simp)
  have hdataNorm : ‖data‖ ≤ 2 * B * S := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [hdata]
    have hb : ∀ᵐ y ∂μ, ‖(f 1 - f y) * (b i).1.eval y‖ ≤ 2 * B * S := by
      filter_upwards [hmem] with y hy
      rw [norm_mul]
      apply mul_le_mul _ ((hL i y hy).trans (hLS i)) (norm_nonneg _) (by positivity)
      exact (norm_sub_le _ _).trans (by linarith [hfB y hy])
    simpa only [hμ, mul_one] using norm_integral_le_of_norm_le_const hb
  let a := b.equivFun r
  have hcoord : (radauCoordinateInverse k).toContinuousLinearMap data = a := by
    simp [radauCoordinateInverse, data, a, b, weightedMomentEquiv]
  have ha : ‖a‖ ≤ M * (2 * B * S) := by
    rw [← hcoord]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left hdataNorm (norm_nonneg _))
  have hr : ‖r.1.eval x‖ ≤ ‖a‖ * S := by
    have hrsub : ∑ i, a i • b i = r := b.sum_equivFun r
    have hrpoly : ∑ i, a i • (b i).1 = r.1 := by
      simpa using congrArg Subtype.val hrsub
    rw [← hrpoly]
    change ‖(Polynomial.evalRingHom x) (∑ i, a i • (b i).1)‖ ≤ _
    rw [map_sum, Finset.mul_sum]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    change ‖(a i • (b i).1).eval x‖ ≤ _
    rw [Polynomial.eval_smul, norm_smul]
    exact mul_le_mul (norm_le_pi_norm a i) (hL i x hx) (norm_nonneg _) (norm_nonneg _)
  calc
    ‖p.1.eval x‖ ≤ ‖f 1‖ + ‖(x - 1) * r.1.eval x‖ := by
      rw [heval]
      exact norm_add_le _ _
    _ ≤ B + ‖r.1.eval x‖ := by
      rw [norm_mul]
      have hx1 : ‖x - 1‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hx.2)]
        linarith [hx.1]
      exact add_le_add h1 (by
        simpa using mul_le_mul_of_nonneg_right hx1 (norm_nonneg (r.1.eval x)))
    _ ≤ B + M * (2 * B * S) * S :=
      add_le_add le_rfl (hr.trans (mul_le_mul_of_nonneg_right ha hS))
    _ = (1 + M * (2 * S) * S) * B := by ring

/-- In reference coordinates, the Taylor polynomial on each physical cell has
a remainder bounded by the same derivative constant times the cell length
to the power `k + 1`. -/
private theorem exists_cellTaylorBound (k : ℕ) (w : ℝ → ℝ)
    (hw : ContDiffOn ℝ ⊤ w (Icc 0 1)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∃ q : PolyLE k, ∀ y ∈ Icc (0 : ℝ) 1,
        ‖w (a + (b - a) * y) - q.1.eval y‖ ≤ D * (b - a) ^ (k + 1) := by
  have hwK : ContDiffOn ℝ (↑(k + 1) : WithTop ℕ∞) w (Icc 0 1) := hw.of_le le_top
  have hunit : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hwK.continuousOn_iteratedDerivWithin (m := k + 1) le_rfl hunit)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  refine ⟨M / (k.factorial : ℝ), by positivity, ?_⟩
  intro a b ha hab hb
  let h := b - a
  have hh : 0 < h := sub_pos.mpr hab
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha hb
  let coeff : ℕ → ℝ := fun i ↦ (i.factorial : ℝ)⁻¹ * iteratedDerivWithin i w (Icc a b) a
  let poly : Polynomial ℝ := ∑ i ∈ Finset.range (k + 1),
    Polynomial.C (coeff i) * (Polynomial.C h * Polynomial.X) ^ i
  have hlinear : (Polynomial.C h * Polynomial.X : Polynomial ℝ).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have hdegree : poly.natDegree ≤ k := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      (((Polynomial.natDegree_pow_le_of_le i hlinear).trans (by simp)).trans
        (Nat.le_of_lt_succ (Finset.mem_range.1 hi)))
  refine ⟨⟨poly, mem_PolyLE_iff.2 hdegree⟩, ?_⟩
  intro y hy
  let x := a + h * y
  have hxy : x - a = h * y := by dsimp [x]; ring
  have hx : x ∈ Icc a b := by
    have h0 : 0 ≤ h * y := mul_nonneg hh.le hy.1
    have h1 : h * y ≤ h := mul_le_of_le_one_right hh.le hy.2
    dsimp [x, h] at *
    exact ⟨by linarith, by linarith⟩
  have hTaylor : poly.eval y = taylorWithinEval w k (Icc a b) a x := by
    rw [taylor_within_apply]
    simp only [poly, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, coeff, smul_eq_mul, hxy]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hbound : ∀ z ∈ Icc a b, ‖iteratedDerivWithin (k + 1) w (Icc a b) z‖ ≤ M := by
    intro z hz
    simpa only [iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_subset hsub (uniqueDiffOn_Icc hab) hunit hwK hz]
      using hM z (hsub hz)
  change ‖w x - poly.eval y‖ ≤ _
  rw [hTaylor]
  have hremainder := taylor_mean_remainder_bound hab.le (hwK.mono hsub) hx hbound
  refine hremainder.trans ?_
  rw [show M * (x - a) ^ (k + 1) / (k.factorial : ℝ) =
    (M / (k.factorial : ℝ)) * (x - a) ^ (k + 1) by ring]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sub_nonneg.mpr hx.1) (by linarith [hx.2]) _) (by positivity)

private theorem gaussRadau_projection_pointwise_error (k : ℕ) (w : ℝ → ℝ)
    (hw : ContDiffOn ℝ ⊤ w (Icc 0 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ} (mesh : PeriodicMesh N) (projection : DGField N),
      IsLocalGaussRadauProjection k mesh w projection →
      ∀ j : Fin N, ∀ x ∈ Icc (cellLeft mesh j) (cellRight mesh j),
        ‖w x - projection j x‖ ≤ C * cellLength mesh j ^ (k + 1) := by
  obtain ⟨D, hD, htaylor⟩ := exists_cellTaylorBound k w hw
  obtain ⟨A, hA, hstable⟩ := referenceProjection_uniform_bound k
  refine ⟨(1 + A) * D, by positivity, ?_⟩
  intro N mesh projection hproject j x hx
  let a := cellLeft mesh j
  let b := cellRight mesh j
  let h := cellLength mesh j
  have hh : 0 < h := cellLength_pos mesh j
  have hab : a < b := sub_pos.mp hh
  have ha : 0 ≤ a := by
    have hn := mesh.nodes_strictMono.monotone (Fin.zero_le j.castSucc)
    rwa [mesh.left_boundary] at hn
  have hb : b ≤ 1 := by
    have hn := mesh.nodes_strictMono.monotone (Fin.le_last j.succ)
    rwa [mesh.right_boundary] at hn
  obtain ⟨q, hq⟩ := htaylor a b ha hab hb
  obtain ⟨p, hp⟩ := hproject.1 j
  let residual : ℝ → ℝ := fun y ↦ w (a + h * y) - q.1.eval y
  have hyCell : ∀ y ∈ Icc (0 : ℝ) 1, a + h * y ∈ Icc a b := by
    intro y hy
    have h0 := mul_nonneg hh.le hy.1
    have h1 := mul_le_of_le_one_right hh.le hy.2
    have heq : h = b - a := rfl
    exact ⟨by linarith, by linarith⟩
  have hcoord (y : ℝ) : (a + h * y - a) / h = y := by
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hh.ne']
  have hpref (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      projection j (a + h * y) = p.1.eval y := by
    rw [hp _ (hyCell y hy)]
    exact congrArg p.1.eval (hcoord y)
  have hresCont : ContinuousOn residual (Icc 0 1) := by
    apply ContinuousOn.sub _ (polynomial_eval_continuous q.1).continuousOn
    exact hw.continuousOn.comp (by fun_prop)
      (fun y hy ↦ Icc_subset_Icc ha hb (hyCell y hy))
  have hmom : ∀ v : Polynomial ℝ, v.natDegree < k →
      (∫ y, (residual y - (p - q).1.eval y) * v.eval y
        ∂(volume.restrict referenceCell)) = 0 := by
    intro v hv
    rw [← (hproject.2 j).1 v hv]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) referenceCell.2.measurableSet]
      with y hy
    rw [hpref y (Ioo_subset_Icc_self (by simpa [referenceCell, cell] using hy))]
    simp only [residual, Submodule.coe_sub, Polynomial.eval_sub]
    ring
  have htrace : (p - q).1.eval 1 = residual 1 := by
    have hp1 := hpref 1 (by simp)
    have hright : a + h * 1 = b := by simp [h, a, b, cellLength]
    rw [hright, (hproject.2 j).2] at hp1
    change (p.1 - q.1).eval 1 = w (a + h * 1) - q.1.eval 1
    rw [hright, Polynomial.eval_sub, ← hp1]
  let y := (x - a) / h
  have hy : y ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (sub_nonneg.mpr hx.1) hh.le, (div_le_one hh).2 ?_⟩
    exact sub_le_sub_right hx.2 a
  have hback : a + h * y = x := by
    dsimp [y]
    field_simp
    ring
  have hres := hstable residual (p - q) (D * h ^ (k + 1))
    (by positivity) hresCont hq hmom htrace y hy
  have hsum : w x - projection j x = residual y - (p - q).1.eval y := by
    have hpy := hpref y hy
    rw [hback] at hpy
    simp only [hpy, residual, hback, Submodule.coe_sub, Polynomial.eval_sub]
    ring
  rw [hsum]
  calc
    _ ≤ ‖residual y‖ + ‖(p - q).1.eval y‖ := norm_sub_le _ _
    _ ≤ D * h ^ (k + 1) + A * (D * h ^ (k + 1)) := add_le_add (hq y hy) hres
    _ = ((1 + A) * D) * cellLength mesh j ^ (k + 1) := by dsimp [h]; ring

/-- Equation (6) of Exp.1, including the mesh-size-weighted essential
supremum term. The open-cell representative suffices for both norms. -/
def projectionEstimate6AsStated (K : ℕ) (ρ : ℝ) : Prop :=
  1 ≤ ρ →
    ∀ w : ℝ → ℝ, ContDiffOn ℝ ⊤ w (Set.Icc 0 1) →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ {N : ℕ} (mesh : PeriodicMesh N), IsQuasiUniform ρ mesh →
          ∀ projection : DGField N,
            IsLocalGaussRadauProjection K mesh w projection →
            let error := assembleGlobal mesh (fun j x ↦ w x - projection j x)
            let μ := volume.restrict (Exp2.referenceCell : Set ℝ)
            eLpNorm error 2 μ + ENNReal.ofReal mesh.meshSize * eLpNorm error ⊤ μ ≤
              ENNReal.ofReal (C * mesh.meshSize ^ (K + 1))

/-- Equation (6) follows from the cellwise Taylor estimate and stability of
the reference Gauss–Radau moments and trace. -/
theorem projectionEstimate6 (K : ℕ) (ρ : ℝ) : projectionEstimate6AsStated K ρ := by
  intro _ w hw
  obtain ⟨C, hC, hpoint⟩ := gaussRadau_projection_pointwise_error K w hw
  refine ⟨2 * C, by positivity, ?_⟩
  intro N mesh _ projection hprojection
  let error := assembleGlobal mesh (fun j x ↦ w x - projection j x)
  let μ := volume.restrict (referenceCell : Set ℝ)
  let B := C * mesh.meshSize ^ (K + 1)
  have hB : 0 ≤ B := mul_nonneg hC (pow_nonneg mesh.meshSize_pos.le _)
  have ha : ∀ᵐ x ∂μ, ‖error x‖ ≤ B := by
    filter_upwards [meshCells_ae_cover_reference mesh] with x hx
    obtain ⟨j, hj⟩ := hx
    rw [show error x = w x - projection j x from assembleGlobal_apply_of_mem
      mesh (fun j x ↦ w x - projection j x) j hj]
    have hx' : x ∈ Icc (cellLeft mesh j) (cellRight mesh j) :=
      ⟨hj.1.le, by simpa [meshCell, cell, cellLength] using hj.2.le⟩
    apply (hpoint mesh projection hprojection j x hx').trans
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (cellLength_pos mesh j).le (mesh.cellLength_le_meshSize j) _) hC
  have h2 : eLpNorm error 2 μ ≤ ENNReal.ofReal B := by
    have hμuniv : μ univ = 1 := referenceMeasure_univ
    simpa only [hμuniv, ENNReal.one_rpow, one_mul] using eLpNorm_le_of_ae_bound (p := 2) ha
  have htop : eLpNorm error ⊤ μ ≤ ENNReal.ofReal B := by
    rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_bound ha
  obtain ⟨j, hj⟩ := mesh.meshSize_attained
  have hh₁ : mesh.meshSize ≤ 1 := by
    rw [← hj]
    have hleft := mesh.nodes_strictMono.monotone (Fin.zero_le j.castSucc)
    have hright := mesh.nodes_strictMono.monotone (Fin.le_last j.succ)
    rw [mesh.left_boundary] at hleft
    rw [mesh.right_boundary] at hright
    linarith
  have hh₁' : ENNReal.ofReal mesh.meshSize ≤ 1 := by
    simpa using ENNReal.ofReal_le_ofReal hh₁
  change eLpNorm error 2 μ + ENNReal.ofReal mesh.meshSize * eLpNorm error ⊤ μ ≤ _
  calc
    _ ≤ ENNReal.ofReal B + ENNReal.ofReal B := by
      simpa using add_le_add h2 (mul_le_mul' hh₁' htop)
    _ = ENNReal.ofReal ((2 * C) * mesh.meshSize ^ (K + 1)) := by
      rw [← ENNReal.ofReal_add hB hB]
      congr 1
      dsimp [B]
      ring

end Exp1
