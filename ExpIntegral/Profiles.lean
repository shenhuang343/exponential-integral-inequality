module

public import ExpIntegral.Main

/-!
# A derivative test for the two profiles in the original question

Writing h(x) = k(x²) makes a common test particularly short. The proof below
uses the stronger pointwise bounds in display (1) of the question.
-/

@[expose] public section

open Real Set MeasureTheory Filter
noncomputable section
namespace ExpIntegral

lemma lo_le_log_half {x : ℝ} (hx : 0 ≤ x) : lo x ≤ log (1 + x^2) / 2 := by
  have he := ell_nonneg hx
  have hs : (1 + ell x)^2 ≤ 1 + x^2 := by
    rw [← sub_nonneg]
    unfold ell
    field_simp
    ring_nf
    positivity
  have hl := Real.log_le_log (by positivity) hs
  rw [Real.log_pow, Nat.cast_ofNat] at hl
  unfold lo
  linarith

/-- Sufficient slope bounds in the variable t = x². -/
lemma bounds_of_profile {k k' : ℝ → ℝ} (h0 : k 0 = 0)
    (hd : ∀ t, 0 ≤ t → HasDerivAt k (k' t) t)
    (hs : ∀ t, 0 ≤ t → 1/(2*(1+t)) ≤ k' t ∧ k' t ≤ 1/2 ∧ k' t ≤ 1/(1+t)) :
    BoundsAE (fun x => k (x^2)) := by
  apply Eventually.of_forall
  intro x
  have aux (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (fun z => log (1+z)) (1/(1+t)) t :=
    ((hasDerivAt_id' t).const_add 1).log (by change (1+t : ℝ) ≠ 0; positivity)
  have h₁ : k 0 - log (1+0)/2 ≤ k (x^2) - log (1+x^2)/2 := by
    apply rise (f := fun z => k z - log (1+z)/2) (sq_nonneg x)
    intro t ht
    refine ⟨_, (hd t ht.1).sub ((aux t ht.1).div_const 2), ?_⟩
    have he : 1/(1+t)/2 = 1/(2*(1+t)) := by rw [div_div, mul_comm (1+t)]
    rw [he]
    exact sub_nonneg.mpr (hs t ht.1).1
  have h₂ : 0/2 - k 0 ≤ x^2/2 - k (x^2) := by
    apply rise (f := fun z => z/2 - k z) (sq_nonneg x)
    intro t ht
    exact ⟨_, ((hasDerivAt_id' t).div_const 2).sub (hd t ht.1),
      sub_nonneg.mpr (hs t ht.1).2.1⟩
  have h₃ : log (1+0) - k 0 ≤ log (1+x^2) - k (x^2) := by
    apply rise (f := fun z => log (1+z) - k z) (sq_nonneg x)
    intro t ht
    exact ⟨_, (aux t ht.1).sub (hd t ht.1), sub_nonneg.mpr (hs t ht.1).2.2⟩
  simp only [h0, add_zero, Real.log_one, zero_div, sub_zero] at h₁ h₂ h₃
  constructor
  · apply (lo_le_log_half (abs_nonneg x)).trans
    rw [sq_abs]
    exact sub_nonneg.mp h₁
  · apply le_max_of_le_left
    rw [sq_abs]
    exact le_min (sub_nonneg.mp h₂) (sub_nonneg.mp h₃)

/-- The exponent giving the fourth-root potential. -/
def kProfile (t : ℝ) : ℝ := 5/2 * log (1 + t/3) - 2 * log (1 + t/6)

/-- The exponent giving the inverse hyperbolic sine potential. -/
def aProfile (t : ℝ) : ℝ := log (1 + t/2)

lemma k_bounds : BoundsAE (fun x => kProfile (x^2)) := by
  apply bounds_of_profile (k' := fun t => (t+18)/(2*(3+t)*(6+t)))
  · simp [kProfile]
  · intro t ht
    have h := hasDerivAt_id' t
    have h₁ := ((h.div_const 3).const_add 1).log (by change (1+t/3 : ℝ) ≠ 0; positivity)
    have h₂ := ((h.div_const 6).const_add 1).log (by change (1+t/6 : ℝ) ≠ 0; positivity)
    apply ((h₁.const_mul (5/2)).sub (h₂.const_mul 2)).congr_deriv
    field_simp
    ring
  intro t ht
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    linarith
  · field_simp
    linarith [sq_nonneg t]
  · field_simp
    linarith [sq_nonneg (2*t-1)]

lemma a_bounds : BoundsAE (fun x => aProfile (x^2)) := by
  apply bounds_of_profile (k' := fun t => 1/(2+t))
  · simp [aProfile]
  · intro t ht
    have hd := (((hasDerivAt_id' t).div_const 2).const_add 1).log
      (by change (1+t/2 : ℝ) ≠ 0; positivity)
    apply hd.congr_deriv
    field_simp
  intro t ht
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    linarith
  · field_simp
    linarith
  · field_simp
    linarith

end ExpIntegral
