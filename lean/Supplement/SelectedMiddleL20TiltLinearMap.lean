module

public import Supplement.SelectedMiddleL20TiltPairMeans
public import Sarkozy.Cuts.ConstantGram

/-! The normalized raw character-pair transform has operator norm at most
one, including its constant mode. Its diagonal and off-diagonal Gram entries
are the exact ordered-pair sums of the root moment calculation. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.PairTransform
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Recentering Sarkozy.PositiveRoots
open Sarkozy.SpectralC.TwoLabel

variable {p : ℕ} [Fact p.Prime] [Nonempty (PairT (ZMod p))]

noncomputable def kernel (b : PairT (ZMod p)) := psiP b.val

theorem averagePairs (k : ZMod p×ZMod p→ℝ) : pairLaw.expect (fun b => k b.val)=
    (∑ b∈distinctPairs (ZMod p),k b)/((p:ℝ)*(p-1)) := by
  rw [pairLaw,FiniteLaw.expect_uniform,pairLaw_sum,card_pairT,ZMod.card]

noncomputable def diagonal (p : ℕ) := ((p:ℝ)-2)/p
noncomputable def off (p : ℕ) := -((p:ℝ)-3)/((p:ℝ)*(p-1))

theorem gram_diagonal (z : ZMod p) : gramKer pairLaw kernel kernel z z=diagonal p := by
  change pairLaw.expect (fun b => psiP b.val z*psiP b.val z)=_
  simp only [←sq]
  rw [averagePairs (fun b => psiP b z^2),sum_psiP_sq,ZMod.card]
  have h : (1:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h1 : (p:ℝ)-1≠0 := by linarith
  unfold diagonal; field_simp

theorem gram_off (hp : p≠2) (v z : ZMod p) (hv : v≠z) : gramKer pairLaw kernel kernel v z=off p := by
  change pairLaw.expect (fun b => psiP b.val v*psiP b.val z)=_
  rw [averagePairs (fun b => psiP b v*psiP b z),sum_psiP_mul (by rwa [ZMod.ringChar_zmod_n]) hv,ZMod.card,off]

theorem action (hp : p≠2) (F : ZMod p→ℝ) (v : ZMod p) :
    recOp (fieldLaw p) (gramKer pairLaw kernel kernel) F v=off p*(fieldLaw p).expect F+
      ((diagonal p-off p)/(p:ℝ))*F v := by
  have E (z : ZMod p) : gramKer pairLaw kernel kernel v z*F z=off p*F z+
      (if v=z then (diagonal p-off p)*F z else 0) := by
    by_cases e : v=z
    · subst z; rw [gram_diagonal,ite_eq_left rfl]; ring
    · rw [gram_off hp _ _ e,ite_eq_right e,add_zero]
  unfold recOp
  simp only [E,FiniteLaw.expect_add,FiniteLaw.expect_const_mul,fieldLaw,uniform_diagonal_expect,ZMod.card]
  ring

theorem kernel_map (hp : 3≤p) (F : ZMod p→ℝ) :
    pairLaw.expect (fun b => ip (fieldLaw p) (kernel b) F^2) ≤ (p:ℝ)⁻¹*nrm (fieldLaw p) F^2 := by
  have h3 : (3:ℝ)≤p := by exact_mod_cast hp
  have h0 : (0:ℝ)<p := by linarith
  have h1 : (0:ℝ)<p-1 := by linarith
  have he : off p≤0 := by unfold off; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hd : (diagonal p-off p)/(p:ℝ)≤(p:ℝ)⁻¹ := by
    unfold diagonal off
    field_simp
    nlinarith
  change pairLaw.expect (fun b => recOp (fieldLaw p) kernel F b^2) ≤ _
  rw [←nrm_sq_expect,nrm_sq_eq,ip_recOp_recOp]
  have h := action (p:=p) (by omega) F
  simp only [funext h,ip,mul_add,FiniteLaw.expect_add,FiniteLaw.expect_mul_const,
    show ∀ x,F x*(((diagonal p-off p)/(p:ℝ))*F x)=((diagonal p-off p)/(p:ℝ))*F x^2 by intro x; ring,
    FiniteLaw.expect_const_mul,←nrm_sq_expect]
  have e : (fieldLaw p).expect F*(off p*(fieldLaw p).expect F)≤0 := by
    exact (show (fieldLaw p).expect F*(off p*(fieldLaw p).expect F)=off p*((fieldLaw p).expect F)^2 by ring).le.trans
      (mul_nonpos_of_nonpos_of_nonneg he (sq_nonneg _))
  linarith only [e,mul_le_mul_of_nonneg_right hd (sq_nonneg (nrm (fieldLaw p) F))]

theorem core_map (hp : 3≤p) (h3 : p%4=3) [Nonempty (CoreT (ZMod p))] (side : Bool) (F : ZMod p→ℝ) :
    coreLaw.expect (fun C => ip (fieldLaw p) (kernel (CoreFibre.corePair side C)) F^2) ≤
      (p:ℝ)⁻¹*nrm (fieldLaw p) F^2 := by
  have hm := JointRows.PaleyGauss.chi_neg_one h3
  cases side
  · exact (core_marginal hm aPr (fun _ => aPr_affine) _ aPr_swap (fun b => ip (fieldLaw p) (kernel b) F^2)).le.trans (kernel_map hp F)
  · exact (core_marginal hm cPr (fun _ => cPr_affine) _ cPr_swap (fun b => ip (fieldLaw p) (kernel b) F^2)).le.trans (kernel_map hp F)

omit [Nonempty (PairT (ZMod p))] in
theorem score_ip (a b : PairT (ZMod p)) : pairScore a.val b.val = Real.sqrt p*ip (fieldLaw p) (kernel a) (kernel b) := by
  have hp : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hr := Real.sqrt_pos.mpr hp
  unfold pairScore ip fieldLaw kernel
  rw [FiniteLaw.expect_uniform,ZMod.card]
  field_simp
  linear_combination (∑ z,psiP a.val z*psiP b.val z)*((Real.sq_sqrt hp.le).symm)

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.PairTransform
