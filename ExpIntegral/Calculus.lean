module

public import ExpIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Primitives and derivatives of the gap

Only the continuous extremal integrands are differentiated. The measurable
function in the final theorem is handled by comparison of integrals.
-/

@[expose] public section

open Real Set MeasureTheory
noncomputable section
namespace ExpIntegral

/-- Even integrand associated with an envelope on the nonnegative half-line. -/
def weight (h : ℝ → ℝ) (x : ℝ) : ℝ := exp (-h |x| / 2)

/-- A primitive based at zero. -/
def prim (h : ℝ → ℝ) (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, weight h s

/-- Twice the difference of the two sides for an envelope. -/
def gap (h : ℝ → ℝ) (u v : ℝ) : ℝ :=
  2 * (exp ((u * exp v - v)/2) - 1) - (prim h u - prim h v)

def du (h : ℝ → ℝ) (u v : ℝ) : ℝ :=
  exp ((u * exp v + v)/2) - weight h u

def dv (h : ℝ → ℝ) (u v : ℝ) : ℝ :=
  (u * exp v - 1) * exp ((u * exp v - v)/2) + weight h v

@[simp] lemma weight_neg (h : ℝ → ℝ) (x : ℝ) : weight h (-x) = weight h x := by
  simp [weight]

@[simp] lemma prim_zero (h : ℝ → ℝ) : prim h 0 = 0 := by simp [prim]

@[simp] lemma gap_origin (h : ℝ → ℝ) : gap h 0 0 = 0 := by simp [gap]

lemma cont_ell : Continuous (fun x : ℝ => ell |x|) := by
  unfold ell
  fun_prop (disch := (intro x; positivity))

lemma cont_m : Continuous (fun x : ℝ => m |x|) := by
  exact (show Continuous (fun x : ℝ => |x|^2) by fun_prop).sub cont_ell

lemma cont_lo : Continuous (weight lo) := by
  have h : Continuous (fun x : ℝ => lo |x|) :=
    (continuous_const.add cont_ell).log (fun x => by
      change 1 + ell |x| ≠ 0
      have := ell_nonneg (abs_nonneg x)
      positivity)
  exact (h.neg.div_const 2).rexp

lemma cont_hi : Continuous (weight hi) := by
  have hm : Continuous (fun x : ℝ => log (1 + m |x|)) :=
    (continuous_const.add cont_m).log (fun x => by
      change 1 + m |x| ≠ 0
      have := m_nonneg (abs_nonneg x)
      positivity)
  have hq : Continuous (fun x : ℝ => log (1 + |x|^2)) :=
    Continuous.log (by fun_prop) (by intro x; positivity)
  have h : Continuous (fun x : ℝ => hi |x|) :=
    ((show Continuous (fun x : ℝ => |x|^2 / 2) by fun_prop).min hq).max hm
  exact (h.neg.div_const 2).rexp

lemma prim_deriv {h : ℝ → ℝ} (hc : Continuous (weight h)) (u : ℝ) :
    HasDerivAt (prim h) (weight h u) u :=
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

lemma prim_cont {h : ℝ → ℝ} (hc : Continuous (weight h)) : Continuous (prim h) :=
  continuous_iff_continuousAt.mpr (fun x => (prim_deriv hc x).continuousAt)

lemma integral_weight {h : ℝ → ℝ} (hc : Continuous (weight h)) (u v : ℝ) :
    (∫ s in v..u, weight h s) = prim h u - prim h v :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => prim_deriv hc x)
    (hc.intervalIntegrable _ _)

lemma gap_cont {h : ℝ → ℝ} (hc : Continuous (weight h)) :
    Continuous (fun p : ℝ × ℝ => gap h p.1 p.2) := by
  have hp := prim_cont hc
  unfold gap
  fun_prop

lemma gap_du {h : ℝ → ℝ} (hc : Continuous (weight h)) (u v : ℝ) :
    HasDerivAt (fun z => gap h z v) (du h u v) u := by
  have hu := hasDerivAt_id' u
  have he := (((hu.mul_const (exp v)).sub_const v).div_const 2).exp
  have hd := ((he.sub_const 1).const_mul 2).sub ((prim_deriv hc u).sub_const (prim h v))
  apply hd.congr_deriv
  have heq : exp ((u * exp v + v)/2) = exp ((u * exp v - v)/2) * exp v := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold du
  rw [heq]
  ring

lemma gap_dv {h : ℝ → ℝ} (hc : Continuous (weight h)) (u v : ℝ) :
    HasDerivAt (gap h u) (dv h u v) v := by
  have hv := hasDerivAt_id' v
  have he := ((((hv.exp.const_mul u).sub hv).div_const 2).exp)
  have hd := ((he.sub_const 1).const_mul 2).sub ((prim_deriv hc v).const_sub (prim h u))
  apply hd.congr_deriv
  unfold dv
  simp only [Pi.sub_apply]
  ring

lemma gap_du_neg {h : ℝ → ℝ} (hc : Continuous (weight h)) (x w : ℝ) :
    HasDerivAt (fun z => gap h (-z) w) (-du h (-x) w) x := by
  apply ((gap_du hc (-x) w).comp x (hasDerivAt_id' x).neg).congr_deriv
  ring

lemma gap_dv_neg {h : ℝ → ℝ} (hc : Continuous (weight h)) (x w : ℝ) :
    HasDerivAt (fun z => gap h x (-z)) (-dv h x (-w)) w := by
  apply ((gap_dv hc x (-w)).comp w (hasDerivAt_id' w).neg).congr_deriv
  ring

end ExpIntegral
