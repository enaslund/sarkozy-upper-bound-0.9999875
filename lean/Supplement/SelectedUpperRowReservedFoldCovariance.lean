module

public import Supplement.SelectedUpperRowReservedFoldLaw
public import Supplement.SelectedUpperRowThinCovariance

/-! Normalize by the physical middle mass before taking the folded
covariance. The two scalar subtractions use the folded pair's own
marginals, while the two test norms use the matching marginal. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold
open Finset Sarkozy.PartV Sarkozy.FiveType.TwoCoord Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.PartVLaws Sarkozy.BlockRows

variable {A : Type} [Fintype A] [DecidableEq A]
noncomputable def cov (P : FiniteLaw (A×A)) (f g : A→ℝ) :=
  P.expect (fun z=>f z.1*g z.2) - P.expect (fun z=>f z.1)*P.expect (fun z=>g z.2)

theorem fold_unit_expect (E F : FiniteLaw (Fin 3→A)) (hs : GamSupported E F) {b : A}
    (he : (nuOf E).weight b≠0) (hf : (nuOf F).weight b≠0) (f g : A→ℝ) :
    kf (nubOf E b) (foldUnit E F b) f g=(condLaw F b).expect (fun z=>f z.1*g z.2) := by
  unfold kf FiniteLaw.expect
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  have h := fold_term E F hs he x y
  rw [condLaw_weight F hf,foldUnit,midDens_eq_ratio E F hs he]
  calc _ = ((nubOf E b).weight x*(nubOf E b).weight y*kernelOf E F b x y)/
        ((nuOf F).weight b/(nuOf E).weight b)*(f x*g y) := by ring
       _ = _ := by rw [h];field_simp

omit [DecidableEq A] in
theorem folded_form (μ : FiniteLaw A) (T : A→A→ℝ) (f g : A→ℝ) :
    kf μ (foldCov μ T) f g=kf μ T f g-kf μ T f (fun _=>1)*kf μ T (fun _=>1) g := by
  rw [kf_one_right,kf_one_left]
  unfold foldCov kf ip FiniteLaw.expect
  rw [sum_mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun x _=>?_
  rw [←sum_sub_distrib]
  exact sum_congr rfl fun y _=>by ring

theorem fold_cov_eq (E F : FiniteLaw (Fin 3→A)) (hs : GamSupported E F) {b : A}
    (he : (nuOf E).weight b≠0) (hf : (nuOf F).weight b≠0) (f g : A→ℝ) :
    kf (nubOf E b) (foldCov (nubOf E b) (foldUnit E F b)) f g=cov (condLaw F b) f g := by
  rw [folded_form]
  simp only [fold_unit_expect E F hs he hf,mul_one,one_mul,cov]

theorem match_cov_eq (E : FiniteLaw (Fin 3→A))
    (hex : ∀ σ : Equiv.Perm (Fin 3),∀ ω,E.weight (ω ∘ σ)=E.weight ω) {b : A}
    (he : (nuOf E).weight b≠0) (f g : A→ℝ) :
    kf (nubOf E b) (matchCov (kernelOf E E b)) f g=cov (condLaw E b) f g := by
  have h := condLaw_exact E hex he
  unfold matchCov
  rw [kf_sub_one,kf_kernelOf_eq E E (gamSupported_self E (hex (Equiv.swap 0 2))) he rfl]
  simp only [cov,h.1 f,h.2 g,one_mul]

variable {B : Type} [Fintype B] [DecidableEq B]
omit [DecidableEq A] in
theorem cov_map (e : A≃B) (P : FiniteLaw (A×A)) (f g : A→ℝ) :
    cov (P.map (e.prodCongr e)) (f ∘ e.symm) (g ∘ e.symm)=cov P f g := by
  simp only [cov,FiniteLaw.expect_map,Equiv.prodCongr_apply,Function.comp_def,Prod.map,
    Equiv.symm_apply_apply]

theorem norm_left_map (e : A≃B) (E : FiniteLaw (Fin 3→A))
    (hex : ∀ σ : Equiv.Perm (Fin 3),∀ ω,E.weight (ω ∘ σ)=E.weight ω) {b : A}
    (he : (nuOf E).weight b≠0) (f : A→ℝ) :
    nrm (Thin.left ((condLaw E b).map (e.prodCongr e))) (f ∘ e.symm)=nrm (nubOf E b) f := by
  apply congrArg Real.sqrt
  unfold ip
  rw [Thin.left_expect,FiniteLaw.expect_map]
  simp only [Equiv.prodCongr_apply,Function.comp_def,Prod.map,Equiv.symm_apply_apply]
  simpa only [one_mul] using (condLaw_exact E hex he).1 (fun x=>f x*f x)

end Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold
