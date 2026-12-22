module

public import Supplement.SelectedUpperRootHistoricalDegreeTrace
import all Supplement.SelectedUpperRootHistoricalDegreeGram

/-! An individual physical Fourier Gram mode is the squared norm of the
unnormalized one-coordinate conditional measures of the cut. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.DegreeGram
open Finset Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.SpectralD.Cx Sarkozy.Labellings
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [Fact p.Prime] {W : Type*} [Fintype W] [DecidableEq W]
variable (D : Cuts.SpecData W) (hn : (injLabellings (ZMod p) D.G).Nonempty)

noncomputable def column (j : D.cut.Half) (x : D.cut.Half→ZMod p) (a : ZMod p) : ℝ :=
  rhoK (D.halfLaw hn).weight (cutKn D hn) x * condP (D.halfLaw hn).weight (cutKn D hn) j x a

theorem column_cov (j : D.cut.Half) (s c : ZMod p) (hs : s≠0) (hsq : IsSquare s)
    (x : D.cut.Half→ZMod p) (a : ZMod p) : column D hn j (affLab s c x) (s*a+c)=column D hn j x a := by
  unfold column
  rw [rhoK_affLab D hn hs hsq]
  exact congrArg (_ * ·) (covariance D hn j s c x a hs hsq)

private theorem mode_eq {J : Type*} [Fintype J] (Q : J→ZMod p→ℝ) (w : J→ℂ) :
    (p:ℂ)⁻¹*(∑ a,(∑ j,w j*((p:ℂ)*(Q j a:ℂ)-1))*ech 1 a) = ∑ j, w j*(∑ a,(Q j a:ℂ)*ech 1 a) := by
  simp_rw [sum_mul]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro j _
  have e (a : ZMod p) : w j*((p:ℂ)*(Q j a:ℂ)-1)*ech 1 a = (w j*(p:ℂ))*((Q j a:ℂ)*ech 1 a)-w j*ech 1 a := by ring
  simp only [e,sum_sub_distrib,←mul_sum,sum_ech,ite_eq_right (one_ne_zero: (1:ZMod p)≠0),mul_zero,sub_zero]
  calc _ = ((p:ℂ)⁻¹*(p:ℂ))*(w j*∑ a,(Q j a:ℂ)*ech 1 a) := by ring
       _ = _ := by rw [inv_mul_cancel₀ p_ne_zero_C,one_mul]

theorem physical_mode (hp2 : p≠2) (w : D.cut.Half→ℂ) :
    (qform (matrix D hn 1) w).re = ∑ x,(D.halfLaw hn).weight x*‖DegreeTrace.mode (column D hn) w x‖^2 := by
  have h := congrArg Complex.re (qform_couplingM hp2 (weight D hn) (action D hn) _ (row_total D hn)
    (covariance D hn) (ξ:=1) one_ne_zero w)
  simp only [Complex.re_sum,←Complex.ofReal_mul,Complex.ofReal_re] at h
  apply h.trans
  apply sum_congr rfl
  intro x _
  dsimp only [fieldW,psiField]
  rw [mode_eq]
  let ρ := rhoK (D.halfLaw hn).weight (cutKn D hn) x
  let Q := fun j=>condP (D.halfLaw hn).weight (cutKn D hn) j x
  have e : DegreeTrace.mode (column D hn) w x = (ρ:ℂ)*∑ j,w j*(∑ a,(Q j a:ℂ)*ech 1 a) := by
    unfold DegreeTrace.mode kerMap column
    dsimp only [ρ,Q]
    simp only [Complex.ofReal_mul,mul_sum]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro a _
    ring
  rw [e,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  unfold weight
  dsimp only [ρ,Q]
  ring

end Sarkozy.RecordInduction.UpperPrime.RootFrame.DegreeGram
