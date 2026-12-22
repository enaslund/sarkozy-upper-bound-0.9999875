module

public import Supplement.SelectedMiddleCoherentFreeLeaf

/-! The four physical singleton terms of the W feature each expose a free
marked coordinate against a core star of size at least two. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.L20Cap
open Sarkozy.SpectralC.TwoLabel Sarkozy.PositiveRoots.CoherentFrame
open Sarkozy.JointRows.StarOps (expect_finset_sum)
variable {p : ℕ} [Fact p.Prime]

noncomputable def rawW (S : Finset (Fin 4)) (F : ZMod p×ZMod p→ℝ) (C : CoreT (ZMod p)) :=
  ((fieldLaw p).product (fieldLaw p)).expect (fun z => coreFeature S C z.1*coreWKernel C z.2*F z)

theorem rawW_eval (S : Finset (Fin 4)) (F : ZMod p×ZMod p→ℝ) (C : CoreT (ZMod p)) :
    rawW S F C=(1/2:ℝ)*∑ i : Fin 4,evalStar S i (centerRight (fieldLaw p) F) C.val := by
  let π := fieldLaw p
  have e (z : ZMod p) : π.expect (fun s => coreFeature S C z*coreWKernel C s*F (z,s))=
      (1/2)*∑ i : Fin 4,coreFeature S C z*centerRight π F (z,C.val i) := by
    simp only [mul_assoc,FiniteLaw.expect_const_mul]
    change coreFeature S C z*recOp π coreWKernel (fun s => F (z,s)) C=_
    rw [coreW_action]
    simp only [centerRight,meanRight,mul_sub,sum_sub_distrib,sum_const,card_fin,nsmul_eq_mul,←mul_sum]
    ring
  rw [rawW,FiniteLaw.expect_product]
  change π.expect (fun z => π.expect (fun s => coreFeature S C z*coreWKernel C s*F (z,s)))=_
  simp only [e,FiniteLaw.expect_const_mul,expect_finset_sum]
  rfl

theorem rawW_bound (hp : 2^45≤p) (h3 : p%4=3) [Nonempty (CoreT (ZMod p))]
    (S : Finset (Fin 4)) (hS : 2≤S.card) (F : ZMod p×ZMod p→ℝ) :
    nrm coreLaw (rawW S F) ≤ (9*rad p)*nrm ((fieldLaw p).product (fieldLaw p)) F := by
  let π := fieldLaw p
  let a := fun i (C : CoreT (ZMod p)) => evalStar S i (centerRight π F) C.val
  have A (i : Fin 4) : nrm coreLaw (a i)≤ ((41/10)*rad p)*nrm (π.product π) F := by
    obtain ⟨j,hj,hji⟩ := S.exists_mem_ne hS i
    apply (evalStar_core hp h3 S i j hj hji _).trans
    exact mul_le_mul_of_nonneg_left (centerRight_norm π π F) (by positivity [rad_pos (p:=p)])
  rw [show rawW S F=fun C => (1/2:ℝ)*∑ i,a i C from funext (rawW_eval S F),nrm_smul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  apply (mul_le_mul_of_nonneg_left ((nrm_sum_le coreLaw univ a).trans (sum_le_sum (fun i _ => A i))) (by norm_num)).trans
  simp only [sum_const,card_fin,nsmul_eq_mul]
  change _ ≤ _*nrm (π.product π) F
  nlinarith only [mul_nonneg (rad_pos (p:=p)).le (nrm_nonneg (π.product π) F)]

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion
