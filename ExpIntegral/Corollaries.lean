module

public import ExpIntegral.Profiles
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Two special cases

The first result is the two-variable estimate conjectured by Anders Kaseorg
in answer 4293278. We also recover the special integral proved in answer
5159199. The equality conditions follow from the same theorem.
-/

@[expose] public section

open Real Set MeasureTheory
noncomputable section
namespace ExpIntegral

def K (x : ℝ) : ℝ := x * exp (-log (1 + x^2/3) / 4)

lemma K_eq (x : ℝ) : K x / 2 = x / (2 * (1 + x^2/3) ^ (1/4 : ℝ)) := by
  unfold K
  rw [Real.rpow_def_of_pos (by positivity), neg_div, Real.exp_neg,
    show log (1 + x^2/3) * (1/4) = log (1 + x^2/3) / 4 by ring]
  field_simp

lemma k_integrand (x : ℝ) :
    exp (-kProfile (x^2) / 2) =
      exp (-log (1 + x^2/3)/4) * ((1 + x^2/6) / (1 + x^2/3)) := by
  have he : -kProfile (x^2) / 2 = -log (1 + x^2/3)/4 +
      (log (1 + x^2/6) - log (1 + x^2/3)) := by unfold kProfile; ring
  rw [he, Real.exp_add, Real.exp_sub, Real.exp_log (by positivity), Real.exp_log (by positivity)]

lemma K_deriv (x : ℝ) : HasDerivAt K (exp (-kProfile (x^2) / 2)) x := by
  have h := hasDerivAt_id' x
  have hd := (((h.pow 2).div_const 3).const_add 1).log
    (by change (1+x^2/3 : ℝ) ≠ 0; positivity)
  apply (h.mul (hd.neg.div_const 4).exp).congr_deriv
  rw [k_integrand]
  simp only [Pi.neg_apply, Pi.pow_apply]
  norm_num
  field_simp
  ring

lemma k_meas : AEMeasurable (fun x : ℝ => kProfile (x^2)) volume := by
  have hc : Continuous (fun x : ℝ => kProfile (x^2)) := by
    unfold kProfile
    fun_prop (disch := (intro x; positivity))
  exact hc.aemeasurable

lemma k_integral (u v : ℝ) :
    (∫ s in v..u, exp (-kProfile (s^2) / 2)) / 2 =
      u / (2 * (1 + u^2/3) ^ (1/4 : ℝ)) - v / (2 * (1 + v^2/3) ^ (1/4 : ℝ)) := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => K_deriv x) (integrable k_meas k_bounds u v)
  rw [he, sub_div, K_eq, K_eq]

/-- Kaseorg's estimate in logarithmic coordinates. -/
theorem kaseorg_log (u v : ℝ) :
    u / (2 * (1 + u^2/3) ^ (1/4 : ℝ)) - v / (2 * (1 + v^2/3) ^ (1/4 : ℝ)) ≤
      exp ((u * exp v - v) / 2) - 1 := by
  rw [← k_integral]
  exact envelope_ae k_meas k_bounds u v

lemma power_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    √(x ^ y / y) = exp ((log x * exp (log y) - log y)/2) := by
  rw [Real.exp_log hy, Real.exp_half, Real.exp_sub, Real.exp_log hy, Real.rpow_def_of_pos hx]

/-- The conjectured two-variable inequality in its original variables. -/
theorem kaseorg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log x / (2 * (1 + (log x)^2/3) ^ (1/4 : ℝ)) -
    log y / (2 * (1 + (log y)^2/3) ^ (1/4 : ℝ)) ≤ √(x ^ y / y) - 1 := by
  rw [power_eq hx hy]
  exact kaseorg_log (log x) (log y)

/-- The unique equality case in positive variables. -/
theorem kaseorg_eq_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log x / (2 * (1 + (log x)^2/3) ^ (1/4 : ℝ)) -
    log y / (2 * (1 + (log y)^2/3) ^ (1/4 : ℝ)) = √(x ^ y / y) - 1 ↔
      x = 1 ∧ y = 1 := by
  rw [← k_integral, power_eq hx hy, envelope_eq_iff k_meas k_bounds]
  constructor
  · rintro ⟨hx0, hy0⟩
    exact ⟨by rw [← Real.exp_log hx, hx0, Real.exp_zero],
      by rw [← Real.exp_log hy, hy0, Real.exp_zero]⟩
  · rintro ⟨rfl, rfl⟩
    simp

lemma a_meas : AEMeasurable (fun x : ℝ => aProfile (x^2)) volume := by
  have hc : Continuous (fun x : ℝ => aProfile (x^2)) := by
    unfold aProfile
    fun_prop (disch := (intro x; positivity))
  exact hc.aemeasurable

lemma a_integral (u v : ℝ) : (∫ s in v..u, 1 / √(4 + 2*s^2)) =
    (∫ s in v..u, exp (-aProfile (s^2) / 2)) / 2 := by
  rw [← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro x _
  change 1 / √(4 + 2*x^2) = exp (-aProfile (x^2) / 2) / 2
  unfold aProfile
  rw [neg_div, Real.exp_neg, Real.exp_half, Real.exp_log (by positivity),
    show 4 + 2*x^2 = 2^2 * (1+x^2/2) by ring, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]
  field_simp

/-- Recovery of the earlier inverse hyperbolic sine estimate. -/
theorem arsinh_integral (u v : ℝ) :
    (∫ s in v..u, 1 / √(4 + 2*s^2)) ≤ exp ((u * exp v - v)/2) - 1 := by
  rw [a_integral]
  exact envelope_ae a_meas a_bounds u v

theorem arsinh_integral_eq_iff (u v : ℝ) :
    (∫ s in v..u, 1 / √(4 + 2*s^2)) = exp ((u * exp v - v)/2) - 1 ↔
      u = 0 ∧ v = 0 := by
  rw [a_integral, envelope_eq_iff a_meas a_bounds]

end ExpIntegral
