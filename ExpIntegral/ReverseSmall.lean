module

public import ExpIntegral.Basic

/-!
# The quadrant with negative upper endpoint, near the origin

This is where cancellation through third order matters. Here t = x exp(w)
at a stationary point, and r(w) bounds t from above for 0 < w ≤ 2/3.
-/

@[expose] public section

open Real Set
noncomputable section
namespace ExpIntegral.Reverse

def r (w : ℝ) : ℝ := w + w^2/2 - w^3/12
def D (w : ℝ) : ℝ := 1 + w + w^2/2

@[simp] lemma r_zero : r 0 = 0 := by norm_num [r]

lemma r_nonneg {w : ℝ} (hw : 0 ≤ w) (hw1 : w ≤ 1) : 0 ≤ r w := by
  unfold r
  linarith [mul_nonneg (sq_nonneg w) (sub_nonneg.mpr hw1), sq_nonneg w]

lemma r_le_one {w : ℝ} (hw : 0 ≤ w) (hw2 : w ≤ 2/3) : r w ≤ 1 := by
  unfold r
  nlinarith [show 0 ≤ w^3 by positivity]

lemma m_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : m x ≤ m y := by
  have hy := hx.trans hxy
  rw [m_eq hx, m_eq hy, mul_div_assoc, mul_div_assoc]
  apply mul_le_mul (by gcongr) _ (by positivity) (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- A rational certificate for the cubic comparison curve. -/
lemma first {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    m (r w / D w) < r w - w := by
  have hr := r_nonneg hw.le hw1
  have hd : 0 < D w := by unfold D; positivity
  have hq : 0 ≤ r w / D w := by positivity
  have hp : 0 < 15*w^6 - 223*w^5 - 348*w^4 + 3684*w^3 +
      15288*w^2 + 20736*w + 9648 := by
    have h4 : w^4 ≤ w^3 := by simpa [pow_succ] using
      (mul_le_mul_of_nonneg_left hw1 (by positivity : 0 ≤ w^3))
    have h5 : w^5 ≤ w^4 := by simpa [pow_succ] using
      (mul_le_mul_of_nonneg_left hw1 (by positivity : 0 ≤ w^4))
    linarith [show 0 < w^3 by positivity, sq_nonneg w, show 0 ≤ w^6 by positivity]
  rw [m_eq hq, div_lt_iff₀ (by positivity)]
  field_simp
  unfold r D
  linarith only [mul_pos (show 0 < w^4 by positivity) hp]

lemma radius_lt_one {x w : ℝ} (hw : 0 < w)
    (hs : x * exp w = w + hi x) : x < 1 := by
  by_contra! hx
  have h := hi_lt (by linarith : 0 < x)
  nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp w) (by linarith : 0 ≤ x)]

lemma radius_le {x w : ℝ} (hw : 0 < w) (hx : 0 ≤ x)
    (hs : x * exp w = w + hi x) : x ≤ w := by
  have h := radius_lt_one hw hs
  have h2 := (hi_le_m hx).trans (m_le_sq hx)
  by_contra! ha
  linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp w) hx,
    mul_pos (sub_pos.mpr h) (sub_pos.mpr ha)]

lemma upper {w x : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (hx : 0 ≤ x)
    (hs : x * exp w = w + hi x) : x * exp w < r w := by
  let y := r w / D w
  have hr := r_nonneg hw.le hw1
  have hd : 0 < D w := by unfold D; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  have he : r w ≤ y * exp w := by
    calc
      r w = y * D w := (div_mul_cancel₀ _ hd.ne').symm
      _ ≤ y * exp w := mul_le_mul_of_nonneg_left (taylor₂ hw.le) hy
  have hf : m y < r w - w := first hw hw1
  rcases le_total x y with hxy | hxy
  · linarith [hi_le_m hx, m_mono hx hxy]
  have hrad := radius_le hw hx hs
  have hsum : x + y ≤ exp w := by linarith [Real.add_one_le_exp w]
  have hdiff := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hxy)
  have hm : m x - m y ≤ x^2 - y^2 := by
    unfold m
    linarith [ell_mono hy hxy]
  linarith [hi_le_m hx]

/-- This derivative will also control the interval starting at 2/3. -/
lemma log_m_deriv {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun w => log (1 + m w))
      ((2*x*(6+5*x)^2 - 36*x - 15*x^2)/((6+5*x)*(6+5*x+3*x^2+5*x^3))) x := by
  have hn : 0 < 1 + m x := by have := m_nonneg hx; positivity
  apply (((m_deriv hx).const_add 1).log hn.ne').congr_deriv
  rw [div_eq_iff hn.ne', m_eq hx]
  field_simp
  ring

lemma r_deriv (x : ℝ) : HasDerivAt r (1 + x - x^2/4) x := by
  have h := hasDerivAt_id' x
  apply ((h.add ((h.pow 2).div_const 2)).sub ((h.pow 3).div_const 12)).congr_deriv
  ring

lemma cert_pos {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    0 < 25*x^6 - 205*x^5 - 307*x^4 + 2710*x^3 + 4888*x^2 + 1908*x + 384 := by
  have h4 : x^4 ≤ x^3 := by simpa [pow_succ] using
    (mul_le_mul_of_nonneg_left hx1 (by positivity : 0 ≤ x^3))
  have h5 : x^5 ≤ x^4 := by simpa [pow_succ] using
    (mul_le_mul_of_nonneg_left hx1 (by positivity : 0 ≤ x^4))
  linarith [show 0 < x^3 by positivity, sq_nonneg x, show 0 ≤ x^6 by positivity]

lemma second {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) : hi w < w + phi (r w) := by
  let f := fun s : ℝ => s + phi (r s) - log (1 + m s)
  have hr : f 0 < f w := by
    apply strictRise hw
    intro x hx
    have hx1 := hx.2.trans hw1
    have hn := r_nonneg hx.1 hx1
    have hd := (phi_deriv (by linarith : -1 < r x)).comp x (r_deriv x)
    refine ⟨_, (((hasDerivAt_id' x).add hd).sub (log_m_deriv hx.1)), ?_⟩
    intro h
    field_simp
    unfold r
    linarith only [mul_pos (show 0 < x^3 by positivity) (cert_pos h hx1)]
  have h0 : f 0 = 0 := by simp [f, phi]
  rw [h0] at hr
  rw [hi_unit hw.le hw1]
  exact sub_pos.mp hr

lemma small {w x : ℝ} (hw : 0 < w) (hw2 : w ≤ 2/3) (hx : 0 ≤ x)
    (hs : x * exp w = w + hi x) : hi w < w + phi (x * exp w) := by
  have hw1 : w ≤ 1 := by linarith
  have ht : 0 ≤ x * exp w := by positivity
  have hd := phi_anti (by linarith : -1 < x * exp w) (upper hw hw1 hx hs).le (r_le_one hw.le hw2)
  exact (second hw hw1).trans_le (add_le_add_right hd w)

end ExpIntegral.Reverse
