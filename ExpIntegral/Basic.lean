module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

/-!
# The two envelopes

We write both envelopes as functions of a nonnegative radius. The only functions
evaluated at a signed argument in the statement are the given function and its
integrand. All constants and comparisons in this development are exact.
-/

@[expose] public section

open Real Set
noncomputable section
namespace ExpIntegral

/-- The lower quadratic correction, with the argument restricted to radii in use. -/
def ell (x : ℝ) : ℝ := 3 * x ^ 2 / (6 + 5 * x)

/-- The complementary quadratic correction. -/
def m (x : ℝ) : ℝ := x ^ 2 - ell x

/-- Lower envelope for the exponent. -/
def lo (x : ℝ) : ℝ := log (1 + ell x)

/-- Upper envelope for the exponent. -/
def hi (x : ℝ) : ℝ :=
  max (min (x ^ 2 / 2) (log (1 + x ^ 2))) (log (1 + m x))

@[simp] lemma ell_zero : ell 0 = 0 := by norm_num [ell]
@[simp] lemma m_zero : m 0 = 0 := by simp [m]
@[simp] lemma lo_zero : lo 0 = 0 := by simp [lo]
@[simp] lemma hi_zero : hi 0 = 0 := by simp [hi]

lemma rise {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, ∃ d, HasDerivAt f d x ∧ 0 ≤ d) : f a ≤ f b := by
  have dif : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x := by
    intro x hx
    obtain ⟨d, h, _⟩ := hd x hx
    exact h.differentiableAt
  have mon : MonotoneOn f (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x hx => (dif x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (dif x (interior_subset hx)).differentiableWithinAt
    · intro x hx
      obtain ⟨d, h, h'⟩ := hd x (interior_subset hx)
      rw [h.deriv]
      exact h'
  exact mon (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

lemma strictRise {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ x ∈ Icc a b, ∃ d, HasDerivAt f d x ∧ (a < x → 0 < d)) : f a < f b := by
  have mon : StrictMonoOn f (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · intro x hx
      obtain ⟨d, h, _⟩ := hd x hx
      exact h.continuousAt.continuousWithinAt
    · intro x hx
      obtain ⟨d, h, h'⟩ := hd x (interior_subset hx)
      rw [interior_Icc] at hx
      rw [h.deriv]
      exact h' hx.1
  exact mon (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab

lemma taylor₂ {x : ℝ} (hx : 0 ≤ x) : 1 + x + x ^ 2 / 2 ≤ exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma taylor₃ {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma one_add_sq_lt_exp {x : ℝ} (hx : 0 < x) : 1 + x ^ 2 < exp x := by
  have h : 0 < x * ((2*x - 3)^2 + 15) := by positivity
  linarith [taylor₃ hx.le]

lemma log_quad_lt {x : ℝ} (hx : 0 < x) : log (1 + x ^ 2) < x :=
  (Real.log_lt_iff_lt_exp (by positivity)).mpr (one_add_sq_lt_exp hx)

lemma ell_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ ell x := by unfold ell; positivity

lemma ell_le_half {x : ℝ} (hx : 0 ≤ x) : ell x ≤ x ^ 2 / 2 := by
  unfold ell
  rw [div_le_iff₀ (by positivity)]
  linarith [show 0 ≤ x^3 by positivity]

lemma ell_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : ell x ≤ ell y := by
  have hy := hx.trans hxy
  unfold ell
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [show 0 ≤ (y-x) * (6*(x+y) + 5*x*y) from
    mul_nonneg (sub_nonneg.mpr hxy) (by positivity)]

lemma m_eq {x : ℝ} (hx : 0 ≤ x) : m x = x ^ 2 * (3 + 5 * x) / (6 + 5 * x) := by
  unfold m ell
  field_simp
  ring

lemma m_half {x : ℝ} (hx : 0 ≤ x) : x ^ 2 / 2 ≤ m x := by
  unfold m
  linarith [ell_le_half hx]

lemma m_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ m x :=
  (by positivity : 0 ≤ x ^ 2 / 2).trans (m_half hx)

lemma m_le_sq {x : ℝ} (hx : 0 ≤ x) : m x ≤ x ^ 2 := by
  exact sub_le_self _ (ell_nonneg hx)

lemma lo_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ lo x :=
  Real.log_nonneg (le_add_of_nonneg_right (ell_nonneg hx))

lemma hi_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ hi x :=
  le_max_of_le_right (Real.log_nonneg (le_add_of_nonneg_right (m_nonneg hx)))

lemma hi_le_log {x : ℝ} (hx : 0 ≤ x) : hi x ≤ log (1 + x ^ 2) := by
  have hm := m_nonneg hx
  exact max_le (min_le_right _ _) (Real.log_le_log (by positivity)
    (add_le_add_right (m_le_sq hx) 1))

lemma hi_le_m {x : ℝ} (hx : 0 ≤ x) : hi x ≤ m x := by
  have hm := m_nonneg hx
  refine max_le (min_le_of_left_le (m_half hx)) ?_
  exact (Real.log_le_iff_le_exp (by positivity)).mpr (by linarith [Real.add_one_le_exp (m x)])

lemma hi_lt {x : ℝ} (hx : 0 < x) : hi x < x :=
  (hi_le_log hx.le).trans_lt (log_quad_lt hx)

lemma hi_le {x : ℝ} (hx : 0 ≤ x) : hi x ≤ x := by
  rcases hx.eq_or_lt with he | he
  · simp [← he]
  exact (hi_lt he).le

/-- On the unit interval the second branch of the upper envelope suffices. -/
lemma hi_unit {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    hi x = log (1 + m x) := by
  have hm := m_nonneg hx
  have h2 : x^2 ≤ 1 := by nlinarith
  apply max_eq_right
  apply min_le_of_left_le
  rw [Real.le_log_iff_exp_le (by positivity)]
  refine (Real.exp_le_two_add_div_two_sub (by positivity) (by linarith)).trans ?_
  rw [m_eq hx, div_le_iff₀ (by linarith : 0 < 2 - x^2/2)]
  have h : 0 ≤ x ^ 3 * (10 - 3*x - 5*x^2) :=
    mul_nonneg (by positivity) (by linarith)
  field_simp
  linarith

lemma ell_deriv {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt ell ((36*x + 15*x^2)/(6 + 5*x)^2) x := by
  have h := hasDerivAt_id' x
  have hd := ((h.pow 2).const_mul 3).div ((h.const_mul 5).const_add 6)
    (by change (6 + 5*x : ℝ) ≠ 0; positivity)
  apply hd.congr_deriv
  simp only [Pi.pow_apply]
  ring

lemma m_deriv {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt m (2*x - (36*x + 15*x^2)/(6 + 5*x)^2) x := by
  apply (((hasDerivAt_id' x).pow 2).sub (ell_deriv hx)).congr_deriv
  ring

/-- The same function controls both vertical derivatives. Its minimum on
the interval (-1,∞) is at 1. -/
def phi (t : ℝ) : ℝ := t - 2 * log (1 + t)

lemma phi_deriv {x : ℝ} (hx : -1 < x) :
    HasDerivAt phi ((x-1)/(1+x)) x := by
  have h := hasDerivAt_id' x
  have hpos : 0 < 1 + x := by linarith
  apply (h.sub (((h.const_add 1).log hpos.ne').const_mul 2)).congr_deriv
  field_simp
  ring

lemma phi_anti {x y : ℝ} (hx : -1 < x) (hxy : x ≤ y) (hy : y ≤ 1) :
    phi y ≤ phi x := by
  rw [← neg_le_neg_iff]
  apply rise (f := fun z => -phi z) hxy
  intro z hz
  have h : -1 < z := hx.trans_le hz.1
  refine ⟨_, (phi_deriv h).neg, neg_nonneg.mpr ?_⟩
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hz.2.trans hy)) (by linarith)

lemma phi_mono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) : phi x ≤ phi y := by
  apply rise hxy
  intro z hz
  have h := hx.trans hz.1
  exact ⟨_, phi_deriv (by linarith), div_nonneg (by linarith) (by linarith)⟩

lemma phi_min {x : ℝ} (hx : 0 ≤ x) : phi 1 ≤ phi x := by
  rcases le_total x 1 with h | h
  · exact phi_anti (by linarith) h le_rfl
  exact phi_mono le_rfl h

end ExpIntegral
