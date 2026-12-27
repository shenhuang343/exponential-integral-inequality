module

public import ExpIntegral.ReverseSmall

/-!
# The reverse integral away from the origin

The three cutoff comparisons are proved using finite lower bounds for exp.
The branch containing log (1+m(w)) only has to be treated up to 8/5.
-/

@[expose] public section

open Real Set
noncomputable section
namespace ExpIntegral.Reverse

lemma middle_start : log (1 + m (2/3)) < 2/3 + phi 1 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (5/3 : ℝ)) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have he : log ((1 + m (2/3)) * (1+1)^2) < 5/3 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num [m, ell])]
    norm_num [m, ell]
    linarith
  rw [Real.log_mul (by norm_num [m, ell]) (by norm_num), Real.log_pow] at he
  norm_num only [Nat.cast_ofNat] at he
  unfold phi
  linarith

lemma middle {w : ℝ} (hl : 2/3 ≤ w) (hu : w ≤ 8/5) :
    log (1 + m w) < w + phi 1 := by
  have hr : 2/3 - log (1 + m (2/3)) ≤ w - log (1 + m w) := by
    apply rise (f := fun x => x - log (1 + m x)) hl
    intro x hx
    have hx0 : 0 ≤ x := by linarith [hx.1]
    refine ⟨_, (hasDerivAt_id' x).sub (log_m_deriv hx0), ?_⟩
    field_simp
    have hs := sq_nonneg (10*x^2 - x - 12)
    have hp := mul_nonneg hx0 (show 0 ≤ 8-x by linarith [hx.2])
    linarith only [hs, hp]
  linarith [middle_start]

lemma quadratic_end : (8/5 : ℝ)^2/2 < 8/5 + phi (8/5) := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (24/25 : ℝ)) 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have he : log (1+8/5) < 24/25 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith
  unfold phi
  linarith

lemma quadratic {w : ℝ} (hl : 1 ≤ w) (hu : w ≤ 8/5) :
    w^2/2 < w + phi w := by
  have hr : w^2/2 - w - phi w ≤ (8/5 : ℝ)^2/2 - 8/5 - phi (8/5) := by
    apply rise (f := fun x => x^2/2 - x - phi x) hu
    intro x hx
    have hx1 := hl.trans hx.1
    have hx0 : 0 ≤ x := by linarith
    have h := hasDerivAt_id' x
    refine ⟨_, (((h.pow 2).div_const 2).sub h).sub (phi_deriv (by linarith)), ?_⟩
    norm_num
    field_simp
    linarith only [mul_nonneg hx0 (sub_nonneg.mpr hx1)]
  linarith [quadratic_end]

lemma tail_start : log (1+(8/5 : ℝ)^2) < 8/5 + phi (8/5) := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (16/5 : ℝ)) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have he : log ((1+(8/5 : ℝ)^2) * (1+8/5)^2) < 16/5 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith
  rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at he
  norm_num only [Nat.cast_ofNat] at he
  unfold phi
  linarith

lemma tail {w : ℝ} (hl : 8/5 ≤ w) : log (1+w^2) < w + phi w := by
  have hr : 8/5 + phi (8/5) - log (1+(8/5 : ℝ)^2) ≤ w + phi w - log (1+w^2) := by
    apply rise (f := fun x => x + phi x - log (1+x^2)) hl
    intro x hx
    have hx1 : 1 ≤ x := by linarith [hx.1]
    have hx0 : 0 ≤ x := by linarith
    have h := hasDerivAt_id' x
    have hh := ((h.pow 2).const_add 1).log (by change (1 + x^2 : ℝ) ≠ 0; positivity)
    refine ⟨_, (h.add (phi_deriv (by linarith))).sub hh, ?_⟩
    norm_num
    field_simp
    linarith only [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx1)]
  linarith [tail_start]

lemma large {w t : ℝ} (hw : 2/3 ≤ w) (ht : w ≤ t) : hi w < w + phi t := by
  have hw0 : 0 ≤ w := by linarith
  have hm := phi_min (hw0.trans ht)
  by_cases hu : w ≤ 8/5
  · have hmiddle := (middle hw hu).trans_le (add_le_add_right hm w)
    rcases le_total w 1 with hw1 | hw1
    · rw [hi_unit hw0 hw1]
      exact hmiddle
    exact max_lt (lt_of_le_of_lt (min_le_left _ _)
      ((quadratic hw1 hu).trans_le (add_le_add_right (phi_mono hw1 ht) w))) hmiddle
  have hw1 : 1 ≤ w := by linarith
  exact (hi_le_log hw0).trans_lt ((tail (le_of_not_ge hu)).trans_le
    (add_le_add_right (phi_mono hw1 ht) w))

/-- The desired strict comparison, including both changeover points. -/
lemma sign {w x : ℝ} (hw : 0 < w) (hx : 0 ≤ x)
    (hs : x * exp w = w + hi x) :
    (1 + x * exp w) * exp ((-x * exp w - w)/2) < exp (-hi w/2) := by
  have ht : 0 ≤ x * exp w := by positivity
  have hd : hi w < w + phi (x * exp w) := by
    rcases le_total w (2/3) with hw2 | hw2
    · exact small hw hw2 hx hs
    exact large hw2 (by linarith [hi_nonneg hx])
  unfold phi at hd
  calc
    _ = exp (log (1 + x * exp w) + (-x * exp w - w)/2) := by
      rw [Real.exp_add, Real.exp_log (by positivity)]
    _ < _ := Real.exp_lt_exp.mpr (by linarith)

end ExpIntegral.Reverse
