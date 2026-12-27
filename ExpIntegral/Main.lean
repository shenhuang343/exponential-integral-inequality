module

public import ExpIntegral.SameSide

/-!
# An exponential integral inequality with sharp cubic bounds

The conjecture is the pointwise specialization of `envelope_ae`.
We allow the requested bounds to fail on a null set. Neither evenness nor
continuity of h is required.
-/

@[expose] public section

open Real Set MeasureTheory Filter
noncomputable section
namespace ExpIntegral

/-- The exponent lies between the two stated envelopes, almost everywhere. -/
def BoundsAE (h : ℝ → ℝ) : Prop :=
  ∀ᵐ x ∂volume, lo |x| ≤ h x ∧ h x ≤ hi |x|

/-- The hypotheses guarantee genuine interval integrability. -/
theorem integrable {h : ℝ → ℝ} (hm : AEMeasurable h volume) (hb : BoundsAE h) (u v : ℝ) :
    IntervalIntegrable (fun x => exp (-h x / 2)) volume v u := by
  have he : AEMeasurable (fun x => exp (-h x / 2)) volume :=
    (hm.neg.div_const 2).exp
  apply (intervalIntegrable_const (c := (1 : ℝ))).mono_fun he.aestronglyMeasurable.restrict
  apply ae_restrict_of_ae
  filter_upwards [hb] with x hx
  simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_one]
  rw [Real.exp_le_one_iff]
  linarith [(lo_nonneg (abs_nonneg x)).trans hx.1]

/-- An equivalent comparison framed directly in terms of a bounded integrand. -/
theorem integral_strict_of_bounds {f : ℝ → ℝ} {u v : ℝ}
    (hfi : IntervalIntegrable f volume v u)
    (hl : weight hi ≤ᵐ[volume] f) (hu : f ≤ᵐ[volume] weight lo)
    (hne : u ≠ 0 ∨ v ≠ 0) :
    (∫ x in v..u, f x) / 2 < exp ((u * exp v - v)/2) - 1 := by
  rcases lt_trichotomy v u with h | h | h
  · have hc := intervalIntegral.integral_mono_ae h.le hfi (cont_lo.intervalIntegrable _ _) hu
    rw [integral_weight cont_lo] at hc
    have he := forward_strict h
    unfold gap at he
    linarith
  · subst v
    have hn : u ≠ 0 := hne.elim id id
    have he := diagonal (h := lo) hn
    unfold gap at he
    rw [intervalIntegral.integral_same]
    linarith
  · have hc := intervalIntegral.integral_mono_ae h.le (cont_hi.intervalIntegrable _ _)
      hfi.symm hl
    rw [integral_weight cont_hi] at hc
    have he := reverse_strict h
    unfold gap at he
    rw [intervalIntegral.integral_symm]
    linarith

/-- Strictness at every pair other than the origin. -/
theorem envelope_strict {h : ℝ → ℝ} (hm : AEMeasurable h volume) (hb : BoundsAE h)
    {u v : ℝ} (hne : u ≠ 0 ∨ v ≠ 0) :
    (∫ x in v..u, exp (-h x / 2)) / 2 < exp ((u * exp v - v)/2) - 1 := by
  refine integral_strict_of_bounds (integrable hm hb u v) ?_ ?_ hne
  · filter_upwards [hb] with x hx
    exact Real.exp_le_exp.mpr (by linarith [hx.2])
  · filter_upwards [hb] with x hx
    exact Real.exp_le_exp.mpr (by linarith [hx.1])

/-- The inequality with almost-everywhere hypotheses. -/
theorem envelope_ae {h : ℝ → ℝ} (hm : AEMeasurable h volume) (hb : BoundsAE h) (u v : ℝ) :
    (∫ x in v..u, exp (-h x / 2)) / 2 ≤ exp ((u * exp v - v)/2) - 1 := by
  by_cases hn : u ≠ 0 ∨ v ≠ 0
  · exact (envelope_strict hm hb hn).le
  push Not at hn
  simp [hn.1, hn.2]

/-- Equality is independent of h. -/
theorem envelope_eq_iff {h : ℝ → ℝ} (hm : AEMeasurable h volume) (hb : BoundsAE h)
    (u v : ℝ) :
    (∫ x in v..u, exp (-h x / 2)) / 2 = exp ((u * exp v - v)/2) - 1 ↔ u = 0 ∧ v = 0 := by
  constructor
  · intro he
    by_contra! hn
    exact (envelope_strict hm hb (or_iff_not_imp_left.mpr (by simpa using hn))).ne he
  · rintro ⟨rfl, rfl⟩
    simp

/-- The statement as posed in Math Stack Exchange question 5159213, with
both envelopes written out. -/
theorem envelope {h : ℝ → ℝ} (hm : Measurable h)
    (hb : ∀ x : ℝ,
      log (1 + 3*x^2 / (6 + 5*|x|)) ≤ h x ∧
      h x ≤ max (min (x^2/2) (log (1+x^2)))
        (log (1 + (x^2 - 3*x^2 / (6 + 5*|x|))))) (u v : ℝ) :
    (∫ x in v..u, exp (-h x / 2)) / 2 ≤ exp ((u * exp v - v)/2) - 1 := by
  apply envelope_ae hm.aemeasurable _ u v
  exact Eventually.of_forall fun x => by simpa only [lo, hi, m, ell, sq_abs] using hb x

end ExpIntegral
