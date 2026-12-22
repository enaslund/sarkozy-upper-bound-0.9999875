module

public import Supplement.PhysicalSelectedJointOrbitMoments

/-! The centered chi-square root of Section 31, with a linear price for the
density-comparison errors in both the first and the second moment. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Production

open Finset Sarkozy.Variance

/-- The square-root term in the §31 lower solution. -/
noncomputable def foldDiscriminant (x T χ : ℝ) := √(χ*((1+χ)*T^2-x^2))

/-- The lower solution of the centered moment inequality in energy units. -/
noncomputable def foldChiBranch (x T χ : ℝ) := (x-foldDiscriminant x T χ)/(1+χ)

private theorem disc_sq {x T χ : ℝ} (hx : 0≤x) (hT : x≤T) (hc : 0≤χ) :
    (foldDiscriminant x T χ)^2=χ*((1+χ)*T^2-x^2) := by
  apply Real.sq_sqrt
  exact mul_nonneg hc (sub_nonneg.mpr ((pow_le_pow_left₀ hx hT 2).trans
    (le_mul_of_one_le_left (sq_nonneg _) (by linarith only [hc]))))

private theorem disc_floor {x T χ : ℝ} (hx : 0≤x) (hT : x≤T) (hc : 0≤χ) : χ*T≤foldDiscriminant x T χ := by
  apply Real.le_sqrt_of_sq_le
  nlinarith only [mul_nonneg hc (sub_nonneg.mpr (pow_le_pow_left₀ hx hT 2))]

private theorem root_gap {A B x y : ℝ} (hy : 0≤y) (hb : x≤A+B)
    (h : A^2-B^2=y*x) (hs : 0<A+B) : A-B≤y := by
  apply le_of_mul_le_mul_right _ hs
  calc (A-B)*(A+B)=A^2-B^2 := by ring
       _ = _ := h
       _ ≤ _ := mul_le_mul_of_nonneg_left hb hy

/-- Enlargement of the L² bound costs at most the increase itself. -/
theorem foldChiBranch_larger_moment {x T d χ : ℝ} (hx : 0≤x) (hT : x≤T) (hd : 0≤d) (hc : 0≤χ) :
    foldChiBranch x T χ ≤ foldChiBranch x (T+d) χ+d := by
  by_cases hχ : χ=0
  · simp only [hχ,foldChiBranch,foldDiscriminant,zero_mul,Real.sqrt_zero,sub_zero,add_zero,div_one]; linarith
  by_cases hh : d=0
  · simp [hh]
  have hp : 0<χ := lt_of_le_of_ne hc (Ne.symm hχ)
  have hTd : x≤T+d := by linarith
  have hp2 : 0<χ*(T+d) := mul_pos hp (by linarith [lt_of_le_of_ne hd (Ne.symm hh)])
  let A := foldDiscriminant x (T+d) χ
  let B := foldDiscriminant x T χ
  have hA : χ*(T+d)≤A := disc_floor hx hTd hc
  have hB : χ*T≤B := disc_floor hx hT hc
  have hBn : 0≤B := Real.sqrt_nonneg _
  have hgap : A-B≤(1+χ)*d := root_gap (mul_nonneg (by linarith) hd)
    (x:=χ*(T+d)+χ*T) (add_le_add hA hB) (by
      change (foldDiscriminant _ _ _)^2-(foldDiscriminant _ _ _)^2=_
      rw [disc_sq hx hTd hc,disc_sq hx hT hc];ring) (by linarith)
  change (x-B)/(1+χ)≤(x-A)/(1+χ)+d
  have hden : 0<1+χ := by linarith only [hc]
  rw [div_le_iff₀ hden,add_mul,div_mul_cancel₀ _ hden.ne']
  nlinarith

/-- Loss of root mean is charged with a coefficient at most two, including
when the lower mean reaches zero. -/
theorem foldChiBranch_smaller_mean {x y T χ : ℝ} (hy : 0≤y) (hyx : y≤x) (hT : x≤T) (hc : 0≤χ) :
    foldChiBranch x T χ ≤ foldChiBranch y T χ+2*(x-y) := by
  by_cases hχ : χ=0
  · simp only [hχ,foldChiBranch,foldDiscriminant,zero_mul,Real.sqrt_zero,sub_zero,add_zero,div_one]; linarith
  by_cases hh : y=x
  · simp [hh]
  have hp : 0<χ := lt_of_le_of_ne hc (Ne.symm hχ)
  have hx : 0<x := lt_of_le_of_lt hy (lt_of_le_of_ne hyx hh)
  let A := foldDiscriminant y T χ
  let B := foldDiscriminant x T χ
  have hA : χ*y≤A := (mul_le_mul_of_nonneg_left (hyx.trans hT) hc).trans (disc_floor hy (hyx.trans hT) hc)
  have hB : χ*x≤B := (mul_le_mul_of_nonneg_left hT hc).trans (disc_floor hx.le hT hc)
  have hn : 0≤A := Real.sqrt_nonneg _
  have hgap : A-B≤x-y := root_gap (sub_nonneg.mpr hyx) (x:=χ*y+χ*x) (add_le_add hA hB) (by
    change (foldDiscriminant _ _ _)^2-(foldDiscriminant _ _ _)^2=_
    rw [disc_sq hy (hyx.trans hT) hc,disc_sq hx.le hT hc];ring) (by linarith [mul_pos hp hx])
  change (x-B)/(1+χ)≤(y-A)/(1+χ)+2*(x-y)
  have hden : 0<1+χ := by linarith only [hc]
  rw [div_le_iff₀ hden,add_mul,div_mul_cancel₀ _ hden.ne']
  nlinarith [mul_nonneg hc (sub_nonneg.mpr hyx)]

/-- The finite native laws give the sharp chi-square lower bound for the
fold mean from the (possibly inexact) root mean and orbit second moment. -/
theorem chiBranch_le_fold_mean {X : Type} [Fintype X] (μ ν : FiniteLaw X)
    (hac : ∀ x,μ.weight x=0 → ν.weight x=0) (f : X → ℝ) (hf : ∀ x,0≤f x)
    {x T χ a d : ℝ} (hx : 0≤x) (hT : x≤T) (ha : 0≤a) (hd : 0≤d)
    (hχ : chiSq ν.weight μ.weight ≤χ) (hr : x-a≤ν.expect f)
    (h2 : √(μ.expect (fun z => f z^2))≤T+d) :
    foldChiBranch x T χ ≤ μ.expect f+(2*a+d) := by
  let w z := ν.weight z/μ.weight z
  have hw (z) : μ.weight z*w z=ν.weight z := by
    by_cases hz : μ.weight z=0
    · simp [hz,hac z hz]
    · dsimp only [w]; field_simp
  have hμ (g : X → ℝ) : μ.expect (fun z => w z*g z)=ν.expect g := by
    simp only [FiniteLaw.expect,←mul_assoc,hw]
  have hun : μ.expect w=1 := by simpa only [mul_one,FiniteLaw.expect_const] using hμ (fun _ => 1)
  have hc : μ.chiSquare w = chiSq ν.weight μ.weight := by
    unfold FiniteLaw.chiSquare chiSq FiniteLaw.expect
    apply sum_congr rfl; intro z _
    by_cases hz : μ.weight z=0
    · simp [hz]
    · dsimp only [w];field_simp
  let y := max 0 (x-a)
  have hy : 0≤y := le_max_left ..
  have hyx : y≤x := max_le hx (by linarith)
  have hyg : y≤ν.expect f := max_le (ν.expect_nonneg hf) hr
  have hsq0 := μ.expect_nonneg (fun z => sq_nonneg (f z))
  have h2sq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
  rw [Real.sq_sqrt hsq0] at h2sq
  have hc0 : 0≤χ := (μ.chiSquare_nonneg w).trans (hc ▸ hχ)
  have hb := μ.reweighted_mean_le_of_moment_bounds w f hun (hc ▸ hχ) h2sq
  rw [hμ] at hb
  have hres : foldChiBranch y (T+d) χ ≤ μ.expect f := restoration_quadratic_bound (μ.expect_nonneg hf) hc0
    (sub_nonneg.mpr ((μ.mean_sq_le_second_moment f).trans h2sq)) (hyg.trans hb)
  have hloss := foldChiBranch_smaller_mean hy hyx hT hc0
  have hcost := foldChiBranch_larger_moment hy (hyx.trans hT) hd hc0
  linarith only [hloss,hcost,hres,show x-a≤y from le_max_right ..]

end Sarkozy.RecordInduction.Production
