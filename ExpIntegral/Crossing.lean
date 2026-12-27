module

public import ExpIntegral.Calculus
public import ExpIntegral.Forward
public import ExpIntegral.Reverse
public import ExpIntegral.Rectangle

/-!
# Intervals that cross zero

The two stationary point comparisons are now attached to the compact
minimum argument. In each case the width is chosen after fixing the point
to be tested, so no compactness at infinity is needed.
-/

@[expose] public section

open Real Set
noncomputable section
namespace ExpIntegral

lemma forward_base (x : ℝ) (hx : 0 ≤ x) : 0 ≤ gap lo x 0 := by
  conv_lhs => rw [← gap_origin lo]
  apply rise (f := fun z => gap lo z 0) hx
  intro z hz
  refine ⟨_, gap_du cont_lo z 0, ?_⟩
  rw [du, weight, sub_nonneg, Real.exp_le_exp, Real.exp_zero, abs_of_nonneg hz.1]
  linarith [lo_nonneg hz.1, hz.1]

lemma reverse_base (x : ℝ) (hx : 0 ≤ x) : 0 ≤ gap hi (-x) 0 := by
  have h0 : gap hi (-0) 0 = 0 := by simp
  conv_lhs => rw [← h0]
  apply rise (f := fun z => gap hi (-z) 0) hx
  intro z hz
  refine ⟨_, gap_du_neg cont_hi z 0, ?_⟩
  rw [neg_nonneg, du, weight_neg, weight, sub_nonpos, Real.exp_le_exp, Real.exp_zero,
    abs_of_nonneg hz.1]
  linarith [hi_le hz.1]

/-- Forward crossing, including a zero upper endpoint. -/
lemma forward_cross {x w : ℝ} (hx : 0 ≤ x) (hw : 0 < w) : 0 < gap lo x (-w) := by
  let X := x + w * exp w + 1
  have hX : 0 < X := by unfold X; positivity
  have hxX : x ∈ Icc 0 X := ⟨hx, by unfold X; linarith [mul_pos hw (Real.exp_pos w)]⟩
  refine rectangle (F := fun z y => gap lo z (-y))
    (Dx := fun z y => du lo z (-y)) (Dw := fun z y => -dv lo z (-y))
    hX hw ?_ (fun z y => gap_du cont_lo z (-y)) (gap_dv_neg cont_lo)
    (fun z hz => by simpa only [neg_zero] using forward_base z hz) ?_ ?_ ?_ hxX
  · have h := (gap_cont cont_lo).comp
      (show Continuous (fun p : ℝ × ℝ => (p.1, -p.2)) by fun_prop)
    exact h
  · intro y hy
    rw [du, weight, sub_neg, Real.exp_lt_exp, abs_zero, lo_zero]
    linarith
  · intro y hy hyw
    have hxy : y < X * exp (-y) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _)]
      have hh : y * exp y ≤ w * exp w := by gcongr
      unfold X
      linarith
    rw [du, weight, sub_pos, Real.exp_lt_exp, abs_of_pos hX]
    linarith [lo_nonneg hX.le]
  · intro z y hz hy hs
    rw [du, weight, sub_eq_zero, Real.exp_injective.eq_iff, abs_of_pos hz] at hs
    have he : z * exp (-y) + lo z = y := by linarith
    have hd := Forward.sign hy hz.le he
    rw [dv, weight_neg, weight, abs_of_pos hy, sub_neg_eq_add]
    linarith only [hd]

/-- Reverse crossing, including a zero upper endpoint in the oriented integral. -/
lemma reverse_cross {x w : ℝ} (hx : 0 ≤ x) (hw : 0 < w) : 0 < gap hi (-x) w := by
  let X := x + 1
  have hX : 0 < X := by unfold X; positivity
  have hxX : x ∈ Icc 0 X := ⟨hx, by unfold X; linarith⟩
  refine rectangle (F := fun z y => gap hi (-z) y)
    (Dx := fun z y => -du hi (-z) y) (Dw := fun z y => dv hi (-z) y)
    hX hw ?_ (gap_du_neg cont_hi) (fun z y => gap_dv cont_hi (-z) y)
    reverse_base ?_ ?_ ?_ hxX
  · have h := (gap_cont cont_hi).comp
      (show Continuous (fun p : ℝ × ℝ => (-p.1, p.2)) by fun_prop)
    exact h
  · intro y hy
    rw [neg_neg_iff_pos, du, weight_neg, weight, sub_pos, Real.exp_lt_exp, abs_zero, hi_zero]
    linarith
  · intro y hy _
    have hX1 : 1 ≤ X := by unfold X; linarith
    have hxy := mul_le_mul_of_nonneg_left (Real.add_one_le_exp y) hX.le
    rw [neg_pos, du, weight_neg, weight, sub_neg, Real.exp_lt_exp, abs_of_pos hX]
    nlinarith [hi_lt hX]
  · intro z y hz hy hs
    rw [neg_eq_zero, du, weight_neg, weight, sub_eq_zero, Real.exp_injective.eq_iff,
      abs_of_pos hz] at hs
    have he : z * exp y = y + hi z := by linarith
    have hd := Reverse.sign hy hz.le he
    rw [dv, weight, abs_of_pos hy]
    linarith only [hd]

end ExpIntegral
