module

public import Sarkozy.SpectralD.CxInstanceA
public import Sarkozy.SpectralD.CxTransfer
public import Supplement.SelectedUpperRootHistoricalMidpointLower

/-! The output of the normalized physical cut on degree-one inputs. Weight
each conditional fibre by the square of its row density. Its Fourier Gram
then gives the exact squared output norm, with one matrix for each square class. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.DegreeGram

open Finset Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.SpectralD.Cx Sarkozy.Labellings
open Sarkozy.Characters
open scoped InnerProductSpace BigOperators ComplexConjugate

variable {p : ℕ} [Fact p.Prime] {W : Type*} [Fintype W] [DecidableEq W]
variable (D : Cuts.SpecData W) (hn : (injLabellings (ZMod p) D.G).Nonempty)

noncomputable def weight (x : D.cut.Half → ZMod p) : ℝ :=
  (D.halfLaw hn).weight x*rhoK (D.halfLaw hn).weight (cutKn D hn) x^2

private noncomputable def action : AffAction p (D.cut.Half → ZMod p) (weight D hn) where
  act := affLab
  bij := fun _ c hs _ => affLab_bijective hs c
  pres := fun s c x hs hsq => by
    unfold weight
    rw [(halfLaw_hyps D hn).2.2.1 s c x hs hsq,rhoK_affLab D hn hs hsq]

private theorem row_total (j : D.cut.Half) (x : D.cut.Half → ZMod p) (hx : weight D hn x≠0) :
    ∑ a,condP (D.halfLaw hn).weight (cutKn D hn) j x a=1 := by
  have hr : rhoK (D.halfLaw hn).weight (cutKn D hn) x≠0 := by
    rintro h; exact hx (by simp only [weight,h,zero_pow (by decide : 2≠0),mul_zero])
  unfold condP
  rw [←sum_div,sum_comm]
  simp only [sum_ite_eq,mem_univ,ite_true]
  exact div_self hr

private theorem covariance (j : D.cut.Half) (s c : ZMod p) (x : D.cut.Half → ZMod p)
    (a : ZMod p) (hs : s≠0) (hsq : IsSquare s) :
    condP (D.halfLaw hn).weight (cutKn D hn) j ((action D hn).act s c x) (s*a+c) =
      condP (D.halfLaw hn).weight (cutKn D hn) j x a := by
  change condP _ _ _ (affLab s c x) _=_
  unfold condP
  rw [rhoK_affLab D hn hs hsq]
  congr 1
  rw [←(affLab_bijective hs c).sum_comp]
  apply sum_congr rfl
  intro y _
  have he : affLab s c y j=s*a+c ↔ y j=a := by simp [affLab,hs]
  obtain ⟨_,_,hinv,_⟩ := halfLaw_hyps D hn
  simp only [he,hinv s c y hs hsq,cutKn,cutK_affLab D hs hsq]

noncomputable def matrix (ξ : ZMod p) : D.cut.Half → D.cut.Half → ℂ :=
  couplingM (weight D hn) (condP (D.halfLaw hn).weight (cutKn D hn)) ξ

theorem output (hp2 : p≠2) (g : D.cut.Half → ZMod p → ℂ) (hg : ∀ j,∑ a,g j a=0) :
    ‖kernelOpC (D.halfLaw hn).weight (cutKn D hn) (degMap (D.halfLaw hn).weight g)‖^2 =
      ∑ ξ ∈ univ.filter (fun ξ : ZMod p => ξ≠0),(qform (matrix D hn ξ) (fun j => fcoef (g j) ξ)).re := by
  have h := congrArg Complex.re (coupling_modes hp2 (weight D hn) (action D hn)
    (condP (D.halfLaw hn).weight (cutKn D hn)) (row_total D hn) (covariance D hn) g hg)
  simp only [Complex.re_sum,←Complex.ofReal_mul,Complex.ofReal_re] at h
  apply Eq.trans _ h
  rw [hTF_degMap _ (D.halfLaw hn).nonneg]
  apply sum_congr rfl
  intro x _
  rw [opFun_degFun_eq _ (D.halfLaw hn).nonneg _ (cutKn_nonneg D hn) g, norm_mul, mul_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]
  unfold weight
  ring

/-- It suffices to test the two matrices on the physical half-site set at
frequencies 1 and -1. -/
def Tests (B : ℝ) : Prop := ∀ σ : ZMod p, (σ=1 ∨ σ= -1) → ∀ w : D.cut.Half → ℂ,
  (qform (matrix D hn σ) w).re ≤ (rp p)^2*B*Spectral.sqn w

theorem frequency (hp3 : p%4=3) (ξ : ZMod p) (hξ : ξ≠0) :
    matrix D hn ξ=matrix D hn 1 ∨ matrix D hn ξ=matrix D hn (-1) := by
  have hp2 : p≠2 := by omega
  have hminus : chiC p (-1) = -1 := by
    exact (chiC_neg_one (p:=p) hp2).trans (by rw [ZMod.χ₄_nat_three_mod_four hp3]; norm_num)
  by_cases hs : IsSquare ξ
  · left; funext i j
    simp only [matrix,couplingM,gaussEig,chiC_of_isSquare hξ hs,map_one]
  · right; funext i j
    simp only [matrix,couplingM,gaussEig,chiC_of_not_isSquare hs,hminus]

theorem coupling (hp3 : p%4=3) {B : ℝ} (test : Tests D hn B) :
    CouplingBoundCx (D.halfLaw hn).weight (cutKn D hn) (fun _ _ => 0) B := by
  intro g hg
  let V := degSpace (D.halfLaw hn).weight
  let y := kernelOpC (D.halfLaw hn).weight (cutKn D hn) (degMap (D.halfLaw hn).weight g)
  have hproj : ‖y-V.starProjection y‖ ≤ ‖y‖ := by
    simpa only [Submodule.starProjection_orthogonal',sub_apply,one_apply_eq_self] using
      Vᗮ.norm_starProjection_apply_le y
  apply (pow_le_pow_left₀ (norm_nonneg _) hproj 2).trans
  dsimp only [y]
  rw [output D hn (by omega) g hg,mul_sum]
  apply sum_le_sum
  intro ξ hξ
  obtain h|h := frequency D hn hp3 ξ (mem_filter.mp hξ).2
  · rw [h,zero_add,←mul_assoc]
    exact test 1 (Or.inl rfl) _
  · rw [h,zero_add,←mul_assoc]
    exact test (-1) (Or.inr rfl) _

end Sarkozy.RecordInduction.UpperPrime.RootFrame.DegreeGram
