module

public import ExpIntegral.Crossing
public import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Intervals on one side of zero and the two envelope inequalities

For a reverse interval with both endpoints nonpositive, the primitive of
1 / sqrt (1 + s²) gives a convenient lower bound on its unsigned mass.
-/

@[expose] public section

open Real Set
noncomputable section
namespace ExpIntegral

lemma prim_lo_le {u v : ℝ} (hvu : v ≤ u) : prim lo u - prim lo v ≤ u - v := by
  have h : v - prim lo v ≤ u - prim lo u := by
    apply rise (f := fun x => x - prim lo x) hvu
    intro x _
    refine ⟨_, (hasDerivAt_id' x).sub (prim_deriv cont_lo x), ?_⟩
    rw [sub_nonneg, weight, Real.exp_le_one_iff]
    linarith [lo_nonneg (abs_nonneg x)]
  linarith

lemma forward_same {u v : ℝ} (h : v < u) (hs : 0 ≤ v ∨ u ≤ 0) :
    0 < gap lo u v := by
  have hx : u ≤ u * exp v := by
    rcases hs with hv | hu
    · exact le_mul_of_one_le_right (hv.trans h.le) (Real.one_le_exp hv)
    have he : exp v ≤ 1 := Real.exp_le_one_iff.mpr (h.le.trans hu)
    nlinarith
  have hp : 0 < (u * exp v - v)/2 := by linarith
  unfold gap
  linarith [Real.add_one_lt_exp hp.ne', prim_lo_le h.le]

lemma diagonal {h : ℝ → ℝ} {v : ℝ} (hv : v ≠ 0) : 0 < gap h v v := by
  have hx : 0 < v * exp v - v := by
    rw [← mul_sub_one]
    rcases lt_or_gt_of_ne hv with hneg | hpos
    · exact mul_pos_of_neg_of_neg hneg (sub_neg.mpr (Real.exp_lt_one_iff.mpr hneg))
    exact mul_pos hpos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hpos))
  unfold gap
  rw [sub_self, sub_zero]
  exact mul_pos (by norm_num) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))

lemma reverse_right {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) : 0 < gap hi u v := by
  have h0 : 0 < gap hi 0 v := by simpa using reverse_cross (x := 0) le_rfl hv
  refine h0.trans_le (rise (f := fun x => gap hi x v) hu ?_)
  intro x hx
  have hn := hx.1
  refine ⟨_, gap_du cont_hi x v, ?_⟩
  rw [du, weight, sub_nonneg, Real.exp_le_exp]
  linarith [hi_nonneg (abs_nonneg x), mul_nonneg hn (Real.exp_pos v).le]

lemma inv_sqrt_eq (x : ℝ) :
    (√(1+x^2))⁻¹ = exp (-log (1+x^2)/2) := by
  rw [neg_div, Real.exp_neg, Real.exp_half, Real.exp_log (by positivity)]

lemma arsinh_bound {u v : ℝ} (h : u ≤ v) :
    arsinh v - arsinh u ≤ prim hi v - prim hi u := by
  have hr : prim hi u - arsinh u ≤ prim hi v - arsinh v := by
    apply rise (f := fun x => prim hi x - arsinh x) h
    intro x _
    refine ⟨_, (prim_deriv cont_hi x).sub (Real.hasDerivAt_arsinh x), ?_⟩
    rw [sub_nonneg, weight, inv_sqrt_eq, Real.exp_le_exp]
    have hhi := hi_le_log (abs_nonneg x)
    rw [sq_abs] at hhi
    linarith
  linarith

lemma arsinh_strict {d : ℝ} (hd : 0 < d) :
    2 * (1 - exp (-d/2)) < arsinh d := by
  let f := fun x : ℝ => arsinh x + 2 * exp (-x/2)
  have hr : f 0 < f d := by
    apply strictRise hd
    intro x _
    have hh := (((hasDerivAt_id' x).neg.div_const 2).exp).const_mul 2
    refine ⟨_, (Real.hasDerivAt_arsinh x).add hh, ?_⟩
    intro hx
    have hlt : exp (-x/2) < exp (-log (1+x^2)/2) :=
      Real.exp_lt_exp.mpr (by linarith [log_quad_lt hx])
    rw [inv_sqrt_eq]
    simp only [Pi.neg_apply]
    linarith only [hlt]
  have h0 : f 0 = 2 := by simp [f]
  rw [h0] at hr
  unfold f at hr
  linarith

/-- The hyperbolic addition formula implements the comparison of intervals. -/
lemma arsinh_shift {x y d : ℝ} (hy : 0 ≤ y) (hd : 0 ≤ d)
    (he : d = x * exp (-y) - y) : arsinh d + arsinh y ≤ arsinh x := by
  have hid : (d + y) * exp y = x := by
    rw [he, sub_add_cancel, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have h₁ : √(1+y^2) ≤ 1 + y^2/2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by linarith [show 0 ≤ y^4 by positivity]⟩
  have h₂ : √(1+d^2) ≤ 1 + d := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by linarith⟩
  rw [← Real.sinh_le_sinh, Real.sinh_add, Real.sinh_arsinh, Real.sinh_arsinh,
    Real.sinh_arsinh, Real.cosh_arsinh, Real.cosh_arsinh]
  calc
    _ ≤ d * (1+y^2/2) + (1+d) * y := by gcongr
    _ ≤ (d+y) * (1+y+y^2/2) := by
      linarith [sq_nonneg y, show 0 ≤ y^3 by positivity]
    _ ≤ (d+y) * exp y := mul_le_mul_of_nonneg_left (taylor₂ hy) (by positivity)
    _ = x := hid

lemma reverse_left {u v : ℝ} (h : u < v) (hv : v ≤ 0) : 0 < gap hi u v := by
  let d := v - u * exp v
  have ha := arsinh_bound h.le
  have he : u * exp v - v = -d := by unfold d; ring
  unfold gap
  rw [he]
  rcases le_or_gt d 0 with hd | hd
  · have hh := Real.arsinh_strictMono h
    have hp : 1 ≤ exp (-d/2) := Real.one_le_exp (by linarith)
    linarith
  · have hid : d = (-u) * exp (- -v) - (-v) := by unfold d; rw [neg_neg]; ring
    have hb := arsinh_shift (neg_nonneg.mpr hv) hd.le hid
    rw [Real.arsinh_neg, Real.arsinh_neg] at hb
    linarith [arsinh_strict hd]

/-- The envelope comparison in increasing orientation. -/
theorem forward_strict {u v : ℝ} (h : v < u) : 0 < gap lo u v := by
  by_cases hs : 0 ≤ v ∨ u ≤ 0
  · exact forward_same h hs
  push Not at hs
  simpa only [neg_neg] using forward_cross hs.2.le (neg_pos.mpr hs.1)

/-- The envelope comparison in decreasing orientation. -/
theorem reverse_strict {u v : ℝ} (h : u < v) : 0 < gap hi u v := by
  rcases le_or_gt v 0 with hv | hv
  · exact reverse_left h hv
  rcases le_or_gt 0 u with hu | hu
  · exact reverse_right hu hv
  simpa only [neg_neg] using reverse_cross (neg_nonneg.mpr hu.le) hv

end ExpIntegral
