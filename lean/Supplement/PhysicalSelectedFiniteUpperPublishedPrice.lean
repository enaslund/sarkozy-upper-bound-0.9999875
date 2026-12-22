module

public import Supplement.PhysicalSelectedFiniteUpperMeanCompletion
import all Supplement.PhysicalSelectedJointPublishedPrice
import all Supplement.LedgerInputs

/-! Evaluate the joint finite-upper gross and mean terms with the same
Section 32 assignments. Every decimal endpoint is a rational number
with its direction certified in Lean. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
open Sarkozy.ClassData Sarkozy.MeanCredit2 Sarkozy.Allocation PublishedMiddlePrice

private theorem hypUpper (q lo hi c s : ℚ) (hlo : 0<lo)
    (hl : (lo:ℝ)≤Real.exp (q:ℝ)) (hu : Real.exp (q:ℝ)≤(hi:ℝ))
    (hc : (hi + 1 / lo) / 2 ≤ c) (hs : (hi - 1 / hi) / 2 ≤ s) :
    Real.cosh (q:ℝ)≤(c:ℝ) ∧ Real.sinh (q:ℝ)≤(s:ℝ) := by
  have h₁ := one_div_le_one_div_of_le (Real.exp_pos _) hu
  have h₂ := one_div_le_one_div_of_le (show 0<(lo:ℝ) by exact_mod_cast hlo) hl
  rw [Real.cosh_eq,Real.sinh_eq,Real.exp_neg,←one_div]
  exact ⟨le_trans (by linarith : _≤((hi:ℝ)+1/(lo:ℝ))/2) (by exact_mod_cast hc),
    le_trans (by linarith : _≤((hi:ℝ)-1/(hi:ℝ))/2) (by exact_mod_cast hs)⟩

private theorem capsUpper : publishedUpperParity false≤0.00876145957973412 ∧ publishedUpperParity true≤0.00289369013707264 := by
  have he : Real.exp (LedgerInputs.symUpper:ℝ)≤(1.008757309213086276:ℚ) :=
    exp_le_of_ps (by decide +kernel) (by decide +kernel) (n:=16) (by decide) (by decide +kernel)
  obtain ⟨hc,hs⟩ := hypUpper LedgerInputs.skewUpper 1.0028726835258135906 1.0028726835258135907
    1.000004114336134109 0.002868569189679483 (by decide +kernel)
    (le_exp_of_ps (by decide +kernel) (by decide +kernel) (n:=16) (by decide) (by decide +kernel))
    (exp_le_of_ps (by decide +kernel) (by decide +kernel) (n:=16) (by decide) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have c := mul_le_mul he hc (Real.cosh_pos _).le (by norm_num)
  have s := mul_le_mul he hs (Real.sinh_nonneg_iff.mpr (by norm_num [LedgerInputs.skewUpper])) (by norm_num)
  unfold publishedUpperParity
  norm_num at c s ⊢
  constructor <;> linarith

private theorem capsLower : 0.0087614595797337≤publishedUpperParity false ∧ 0.0028936901370721≤publishedUpperParity true := by
  obtain ⟨hc,hs⟩ := LedgerInputs.upperHyp
  have c := mul_le_mul LedgerInputs.expSE hc (by norm_num) (Real.exp_pos _).le
  have s := mul_le_mul LedgerInputs.expSE hs (by norm_num) (Real.exp_pos _).le
  unfold publishedUpperParity
  norm_num at c s ⊢
  constructor <;> linarith

private theorem fixedHypUpper : Real.cosh (x:ℝ)≤1.094802154022619 ∧ Real.sinh (x:ℝ)≤0.445636350012616 := by
  have h := hypUpper x 1.5404385040352341955 1.5404385040352341956 1.094802154022619 0.445636350012616
    (by decide +kernel) (le_exp_of_ps (by decide +kernel) (by decide +kernel) (n:=26) (by decide) (by decide +kernel))
    (exp_le_of_ps (by decide +kernel) (by decide +kernel) (n:=26) (by decide) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)
  simpa only [Rat.cast_ofScientific] using h

private theorem fixedHypLower : 1.013809699146616≤Real.cosh ((sigmaQ:ℝ)*x) ∧
    0.166763623382775≤Real.sinh ((sigmaQ:ℝ)*x) := by
  have h := LedgerInputs.hypLower y 1.1805733225293911222 1.1805733225293911223
    1.013809699146616 0.166763623382775 (by decide +kernel)
    (le_exp_of_ps (by decide +kernel) (by decide +kernel) (n:=22) (by decide) (by decide +kernel))
    (exp_le_of_ps (by decide +kernel) (by decide +kernel) (n:=22) (by decide) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)
  simpa only [y,Rat.cast_mul,Rat.cast_ofScientific] using h

private theorem fixedBackgroundLower : 3.65338402652≤upperMeanBackground false v g ∧ 6.14691912628≤upperMeanBackground true v g := by
  have hu : (lowerExp:ℝ) ≤ Real.exp ((v:ℝ)+(g:ℝ)) := by simpa only [u,Rat.cast_add] using lower_exp
  have hρ : (bgQ (fun j => rhoQ^j) 1 10 lowerExp v:ℝ)≤upperMeanBackground false v g := by
    simp only [upperMeanBackground,Bool.false_eq_true,ite_false,cast_bgQ,bgVal,aRho,Rat.cast_one,Rat.cast_pow]
    gcongr
  have hζ : (bgQ (fun j => zetaQ (j+1)) zeta0 8 lowerExp v:ℝ)≤upperMeanBackground true v g := by
    simp only [upperMeanBackground,ite_true,cast_bgQ,bgVal,aZeta]
    exact add_le_add (mul_le_mul_of_nonneg_left hu (by norm_num [zeta0])) le_rfl
  have r := Rat.cast_le (K:=ℝ) |>.mpr (show (3.65338402652:ℚ)≤bgQ (fun j => rhoQ^j) 1 10 lowerExp v by decide +kernel)
  have z := Rat.cast_le (K:=ℝ) |>.mpr (show (6.14691912628:ℚ)≤bgQ (fun j => zetaQ (j+1)) zeta0 8 lowerExp v by decide +kernel)
  simp only [Rat.cast_ofScientific] at r z
  exact ⟨r.trans hρ,z.trans hζ⟩

/-- Upper gross and lower mean at the common assigned resources. -/
theorem publishedUpperPrice : upperGrossValue x v g≤2.084140826382 ∧ 0.000716967431≤finiteUpperMeanValue x v g := by
  obtain ⟨hc,hs⟩ := fixedHypUpper
  obtain ⟨hyc,hys⟩ := fixedHypLower
  obtain ⟨c,o⟩ := capsUpper
  obtain ⟨c₀,o₀⟩ := capsLower
  obtain ⟨hb,hz⟩ := fixedBackgroundLower
  have hx : (0:ℝ)≤x := by norm_num [x]
  have hy : (0:ℝ)≤(sigmaQ:ℝ)*x := mul_nonneg (by norm_num [sigmaQ]) hx
  have hu : Real.exp ((v:ℝ)+(g:ℝ))≤(upperExp:ℝ) := by simpa only [u,Rat.cast_add] using upper_exp
  have lowerC : 0≤publishedUpperParity false := (by norm_num : (0:ℝ)≤0.0087614595797337).trans c₀
  have lowerO : 0≤publishedUpperParity true := (by norm_num : (0:ℝ)≤0.0028936901370721).trans o₀
  have hs0 := Real.sinh_nonneg_iff.mpr hx
  have hExp : (0:ℝ)≤63*(upperExp:ℝ) := by norm_num [upperExp]
  have hB : 0≤upperMeanBackground false v g := (by norm_num : (0:ℝ)≤3.65338402652).trans hb
  have hZ : 0≤upperMeanBackground true v g := (by norm_num : (0:ℝ)≤6.14691912628).trans hz
  constructor
  · unfold upperGrossValue
    calc
      _ ≤ 63*(upperExp:ℝ)*(0.00876145957973412*(1.094802154022619+(x:ℝ)*0.445636350012616)+
            0.00289369013707264*(0.445636350012616+(x:ℝ)*1.094802154022619)) := by gcongr
      _ ≤ _ := by norm_num [upperExp,x]
  · simp only [finiteUpperMeanValue]
    calc
      _ ≤ (0.0087614595797337*(1.013809699146616*3.65338402652+(x:ℝ)*0.166763623382775*6.14691912628)+
        0.0028936901370721*(0.166763623382775*3.65338402652+(x:ℝ)*1.013809699146616*6.14691912628))/64 := by norm_num [x]
      _ ≤ _ := by gcongr

theorem publishedUpperNet : upperGrossValue x v g-64*finiteUpperMeanValue x v g≤2.038254910798 := by
  linarith only [publishedUpperPrice.1,publishedUpperPrice.2]

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
