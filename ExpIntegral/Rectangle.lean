module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Tactic.Linarith

/-!
# A compact minimum argument

A first-derivative test on a closed rectangle. It is enough to know the sign
of the derivative with respect to the second coordinate at
zeros of the first partial derivative. No implicit minimizer is differentiated.
-/

@[expose] public section

open Set
noncomputable section
namespace ExpIntegral

private lemma inward {f : ℝ → ℝ} {b x y d : ℝ} (hx : x ∈ Icc 0 b)
    (hy : y ∈ Icc 0 b) (hm : IsMinOn f (Icc 0 b) x) (hd : HasDerivAt f d x) :
    0 ≤ (y - x) * d := by
  have htan : y - x ∈ posTangentConeAt (Icc 0 b) x :=
    sub_mem_posTangentConeAt_of_segment_subset ((convex_Icc (𝕜 := ℝ) 0 b).segment_subset hx hy)
  simpa only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul] using!
    hm.isLocalMinOn.hasFDerivWithinAt_nonneg hd.hasDerivWithinAt htan

/-- If the horizontal derivative points down on the left and up on the right,
and the vertical derivative is positive at every horizontal stationary point
above the base, positivity follows from nonnegativity on the base. -/
lemma rectangle {F Dx Dw : ℝ → ℝ → ℝ} {X W : ℝ}
    (hX : 0 < X) (hW : 0 < W)
    (hc : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (hdx : ∀ x w, HasDerivAt (fun z => F z w) (Dx x w) x)
    (hdw : ∀ x w, HasDerivAt (F x) (Dw x w) w)
    (hbase : ∀ x, 0 ≤ x → 0 ≤ F x 0)
    (hleft : ∀ w, 0 < w → Dx 0 w < 0)
    (hright : ∀ w, 0 < w → w ≤ W → 0 < Dx X w)
    (hstat : ∀ x w, 0 < x → 0 < w → Dx x w = 0 → 0 < Dw x w)
    {x : ℝ} (hx : x ∈ Icc 0 X) : 0 < F x W := by
  let R := Icc (0 : ℝ) X ×ˢ Icc (0 : ℝ) W
  let G := fun p : ℝ × ℝ => F p.1 p.2
  have hp : (x, W) ∈ R := ⟨hx, right_mem_Icc.mpr hW.le⟩
  have bottom : ∀ a b, (a, b) ∈ R → IsMinOn G R (a, b) → b = 0 := by
    intro a b hab hmin
    have ha : a ∈ Icc 0 X := hab.1
    have hb : b ∈ Icc 0 W := hab.2
    have hm : IsMinOn (fun z => F z b) (Icc 0 X) a :=
      isMinOn_iff.mpr fun z hz => hmin (show (z, b) ∈ R from ⟨hz, hb⟩)
    have hn : IsMinOn (F a) (Icc 0 W) b :=
      isMinOn_iff.mpr fun z hz => hmin (show (a, z) ∈ R from ⟨ha, hz⟩)
    by_contra hne
    have hb' : 0 < b := lt_of_le_of_ne hb.1 (Ne.symm hne)
    have h0 := inward ha (left_mem_Icc.mpr hX.le) hm (hdx a b)
    have h1 := inward ha (right_mem_Icc.mpr hX.le) hm (hdx a b)
    have h2 := inward hb (left_mem_Icc.mpr hW.le) hn (hdw a b)
    rcases ha.1.eq_or_lt with rfl | ha'
    · nlinarith [hleft b hb']
    rcases ha.2.eq_or_lt with rfl | ha''
    · nlinarith [hright b hb' hb.2]
    have hd : Dx a b = 0 := by
      apply le_antisymm
      · exact nonpos_of_mul_nonneg_right h0 (by linarith)
      · exact nonneg_of_mul_nonneg_right h1 (sub_pos.mpr ha'')
    nlinarith [hstat a b ha' hb' hd]
  obtain ⟨⟨a, b⟩, hab, hm⟩ : ∃ p ∈ R, IsMinOn G R p :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMinOn ⟨(x, W), hp⟩ hc.continuousOn
  have hb := bottom a b hab hm
  subst b
  by_contra! h
  have hle : G (x, W) ≤ G (a, 0) := h.trans (hbase a hab.1.1)
  have hmin : IsMinOn G R (x, W) :=
    isMinOn_iff.mpr fun p hp' => hle.trans (hm hp')
  exact hW.ne' (bottom x W hp hmin)

end ExpIntegral
