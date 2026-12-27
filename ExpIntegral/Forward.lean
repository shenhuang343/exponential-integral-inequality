module

public import ExpIntegral.Basic

/-!
# The quadrant with positive upper endpoint

For w > 0, write t = x exp(-w) at a horizontal stationary point, x ≥ 0.
The rational curve p(w) bounds t from above. Two independent one-variable
certificates then give the sign of the remaining partial derivative.
-/

@[expose] public section

open Real Set
noncomputable section
namespace ExpIntegral

namespace Forward

def p (w : ℝ) : ℝ := (4*w^2 + 6*w) / (4*w^2 + 7*w + 6)
def b (w : ℝ) : ℝ := (6 - 2*w) / (w^2 + 4*w + 6)

@[simp] lemma p_zero : p 0 = 0 := by norm_num [p]

lemma p_pos {w : ℝ} (hw : 0 < w) : 0 < p w := by unfold p; positivity

lemma p_lt_one {w : ℝ} (hw : 0 ≤ w) : p w < 1 := by
  unfold p
  rw [div_lt_iff₀ (by positivity)]
  linarith

/-- A rational lower bound valid even when its numerator changes sign. -/
lemma b_le {w : ℝ} (hw : 0 ≤ w) : b w ≤ exp (-w) := by
  let f := fun x : ℝ => (x^2 + 4*x + 6) * exp (-x) + 2*x
  have hr : f 0 ≤ f w := by
    apply rise hw
    intro x hx
    have h := hasDerivAt_id' x
    have hd := (((((h.pow 2).add (h.const_mul 4)).add_const 6).mul h.neg.exp).add
      (h.const_mul 2))
    refine ⟨_, hd, ?_⟩
    simp only [Pi.pow_apply, Pi.add_apply, Pi.neg_apply, Nat.cast_ofNat,
      Nat.reduceSub, pow_one, Real.exp_neg]
    field_simp
    linarith [taylor₂ hx.1]
  unfold b
  rw [div_le_iff₀ (by positivity)]
  simp [f] at hr
  linarith

lemma b_guard {w : ℝ} (hw : 0 ≤ w) : 0 < 30*b w + 7*p w := by
  unfold b p
  field_simp
  have hs : 0 ≤ w^2 * (w - 2)^2 := by positivity
  have ht : 0 ≤ w^2 * (w - 1)^2 := by positivity
  linarith [sq_nonneg w, show 0 ≤ w^4 by positivity]

lemma guard {w : ℝ} (hw : 0 < w) : 0 < 6*b w + 5*p w := by
  linarith [b_guard hw.le, p_pos hw]

/- The large rational comparison is checked by ring normalization.
After clearing positive denominators the numerator has positive coefficients. -/
set_option maxHeartbeats 1200000 in
lemma algebra {w : ℝ} (hw : 0 < w) :
    1 / (1 + p w + (p w)^2 / 2 + (p w)^3 / 6) <
      b w + 3 * (p w)^2 / (6*b w + 5*p w) := by
  have hp := p_pos hw
  have hg := guard hw
  have h : 0 < (b w * (6*b w + 5*p w) + 3 * (p w)^2) *
      (1 + p w + (p w)^2 / 2 + (p w)^3 / 6) - (6*b w + 5*p w) := by
    unfold b p
    field_simp
    ring_nf
    positivity
  rw [div_lt_iff₀ (by positivity), add_div' _ _ _ hg.ne']
  rw [div_mul_eq_mul_div, lt_div_iff₀ hg]
  linarith

lemma increase {w z : ℝ} (hw : 0 < w) (hz : 0 < z) (hb : b w ≤ z) :
    b w + 3 * (p w)^2 / (6*b w + 5*p w) ≤ z + 3 * (p w)^2 / (6*z + 5*p w) := by
  have hp := p_pos hw
  have hg := guard hw
  have hpos : 0 < (6*b w + 5*p w) * (6*z + 5*p w) - 18*(p w)^2 := by
    linarith only [mul_pos hp (b_guard hw.le), mul_pos hz hg]
  have h := mul_nonneg (sub_nonneg.mpr hb) hpos.le
  have hk : 0 < 6*z + 5*p w := by positivity
  rw [add_div' _ _ _ hg.ne', add_div' _ _ _ hk.ne', div_le_div_iff₀ hg hk]
  linarith only [h]

lemma first {w : ℝ} (hw : 0 < w) : w < p w + lo (p w * exp w) := by
  have hp := p_pos hw
  have he := ell_nonneg (show 0 ≤ p w * exp w by positivity)
  have hu : exp (-(p w)) ≤ 1 / (1 + p w + (p w)^2 / 2 + (p w)^3 / 6) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (taylor₃ hp.le)
  have h := (hu.trans_lt (algebra hw)).trans_le (increase hw (Real.exp_pos _) (b_le hw.le))
  have hid : exp (-w) + 3 * (p w)^2 / (6 * exp (-w) + 5*p w) =
      exp (-w) * (1 + ell (p w * exp w)) := by
    unfold ell
    rw [Real.exp_neg]
    field_simp
  rw [hid] at h
  rw [← sub_lt_iff_lt_add', lo, Real.lt_log_iff_exp_lt (by positivity)]
  calc
    exp (w - p w) = exp w * exp (-(p w)) := by rw [sub_eq_add_neg, Real.exp_add]
    _ < exp w * (exp (-w) * (1 + ell (p w * exp w))) := by gcongr
    _ = 1 + ell (p w * exp w) := by rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

lemma upper {w x : ℝ} (hw : 0 < w)
    (hstat : x * exp (-w) + lo x = w) : x * exp (-w) < p w := by
  by_contra! h
  have hc : p w * exp w ≤ x := by
    rw [Real.exp_neg, ← div_eq_mul_inv] at h
    exact (le_div_iff₀ (Real.exp_pos w)).mp h
  have hp := p_pos hw
  have ha := ell_nonneg (show 0 ≤ p w * exp w by positivity)
  have hcomp : lo (p w * exp w) ≤ lo x :=
    Real.log_le_log (by positivity) (add_le_add_right (ell_mono (by positivity) hc) 1)
  linarith [first hw]

lemma p_deriv {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt p ((4*x^2 + 48*x + 36)/(4*x^2 + 7*x + 6)^2) x := by
  have h := hasDerivAt_id' x
  have h2 := (h.pow 2).const_mul 4
  have hp := (h2.add (h.const_mul 6)).div ((h2.add (h.const_mul 7)).add_const 6)
    (by change (4*x^2 + 7*x + 6 : ℝ) ≠ 0; positivity)
  apply hp.congr_deriv
  simp only [Pi.pow_apply, Pi.add_apply]
  ring

lemma lo_deriv {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt lo ((36*x + 15*x^2)/((6+5*x)*(6+5*x+3*x^2))) x := by
  have hn : 0 < 1 + ell x := by have := ell_nonneg hx; positivity
  apply (((ell_deriv hx).const_add 1).log hn.ne').congr_deriv
  unfold ell
  field_simp

lemma phi_neg_deriv {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun w => phi (-p w))
      ((8*x^2+13*x+6)/(x+6) * ((4*x^2+48*x+36)/(4*x^2+7*x+6)^2)) x := by
  have h : -1 < -p x := by linarith [p_lt_one hx]
  apply ((phi_deriv h).comp x (p_deriv hx).neg).congr_deriv
  have he : (-p x - 1)/(1 + -p x) = -((8*x^2+13*x+6)/(x+6)) := by
    rw [div_eq_iff (by linarith : 1 + -p x ≠ 0)]
    unfold p
    field_simp
    ring
  rw [he]
  ring

lemma second {w : ℝ} (hw : 0 < w) : phi (-p w) < w + lo w := by
  let f := fun s : ℝ => s + lo s - phi (-p s)
  have hr : f 0 < f w := by
    apply strictRise hw
    intro x hx
    refine ⟨_, (((hasDerivAt_id' x).add (lo_deriv hx.1)).sub (phi_neg_deriv hx.1)), ?_⟩
    intro h
    field_simp
    ring_nf
    positivity
  have h0 : f 0 = 0 := by simp [f, phi]
  rw [h0] at hr
  exact sub_pos.mp hr

/-- At a stationary point the derivative in the w direction is positive. -/
lemma sign {w x : ℝ} (hw : 0 < w) (hx : 0 ≤ x)
    (hstat : x * exp (-w) + lo x = w) :
    exp (-lo w / 2) < (1 - x * exp (-w)) * exp ((x * exp (-w) + w)/2) := by
  set t := x * exp (-w)
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t < p w := upper hw hstat
  have hp : -1 < -p w := by linarith [p_lt_one hw.le]
  have hd : phi (-t) < w + lo w :=
    (phi_anti hp (by linarith) (by linarith)).trans_lt (second hw)
  have hone : 0 < 1 - t := by linarith
  unfold phi at hd
  rw [← sub_eq_add_neg] at hd
  calc
    exp (-lo w / 2) < exp (log (1-t) + (t+w)/2) :=
      Real.exp_lt_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_add, Real.exp_log hone]

end Forward
end ExpIntegral
