module

public import Supplement.SelectedMiddleL20TiltLinearMap

/-! Linear score prediction from two distinct draws with product weights.
The diagonal removed from the pair average is retained exactly. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.PairTransform
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.SpectralC.TwoLabel
variable {p : ℕ} [Fact p.Prime] [Nonempty (PairT (ZMod p))]

noncomputable def predict (M : PairT (ZMod p)→ℝ) (a : PairT (ZMod p)) :=
  pairLaw.expect (fun b => pairScore a.val b.val*M b)

theorem prediction_eq (M : PairT (ZMod p)→ℝ) (a : PairT (ZMod p)) :
    predict M a=Real.sqrt p*recOp (fieldLaw p) kernel (recAdj pairLaw kernel M) a := by
  unfold predict
  simp only [score_ip,ip]
  rw [show pairLaw.expect (fun b => Real.sqrt p*(fieldLaw p).expect (fun z => kernel a z*kernel b z)*M b)=
    Real.sqrt p*pairLaw.expect (fun b => (fieldLaw p).expect (fun z => kernel a z*kernel b z)*M b) by
      rw [←FiniteLaw.expect_const_mul]; apply pairLaw.expect_congr; intro b; ring]
  congr 1
  simp only [←FiniteLaw.expect_mul_const]
  rw [Cuts.expect_comm]
  apply (fieldLaw p).expect_congr; intro z
  simp only [recAdj,←FiniteLaw.expect_const_mul,mul_assoc]

theorem map_norm (hp : 3≤p) (F : ZMod p→ℝ) :
    nrm pairLaw (recOp (fieldLaw p) kernel F) ≤ (Real.sqrt p)⁻¹*nrm (fieldLaw p) F := by
  apply nrm_le_of_sq_le _ _ (by positivity)
  rw [nrm_sq_expect,inv_pow,Real.sq_sqrt (Nat.cast_nonneg p)]
  exact kernel_map hp F

theorem predict_features (hp : 3≤p) (M : PairT (ZMod p)→ℝ) :
    nrm pairLaw (predict M) ≤ nrm (fieldLaw p) (recAdj pairLaw kernel M) := by
  have hroot : 0<Real.sqrt (p:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)
  rw [funext (prediction_eq M),nrm_smul,abs_of_nonneg hroot.le]
  apply (mul_le_mul_of_nonneg_left (map_norm hp _) hroot.le).trans_eq
  field_simp

theorem predict_norm (hp : 3≤p) (M : PairT (ZMod p)→ℝ) :
    nrm pairLaw (predict M) ≤ (Real.sqrt p)⁻¹*nrm pairLaw M :=
  (predict_features hp M).trans (nrm_recAdj_le pairLaw (fieldLaw p) kernel (by positivity) (map_norm hp) M)

noncomputable def productWeight (w : ZMod p→ℝ) (a : PairT (ZMod p)) := w a.val.1*w a.val.2

noncomputable def firstMoment (w : ZMod p→ℝ) (z : ZMod p) :=
  (fieldLaw p).expect (fun u => w u*chi (z-u))

noncomputable def secondMoment (w : ZMod p→ℝ) (z : ZMod p) :=
  (fieldLaw p).expect (fun u => (w u*chi (z-u))^2)

noncomputable def feature (w : ZMod p→ℝ) (z : ZMod p) :=
  (firstMoment w z^2-(p:ℝ)⁻¹*secondMoment w z)/(1-(p:ℝ)⁻¹)

theorem product_feature (w : ZMod p→ℝ) (z : ZMod p) : recAdj pairLaw kernel (productWeight w) z=feature w z := by
  let v (u : ZMod p) := w u*chi (z-u)
  have e (b : PairT (ZMod p)) : kernel b z*productWeight w b=v b.val.1*v b.val.2 := by
    unfold kernel productWeight psiP v; ring
  simp only [recAdj,e]
  rw [pairLaw_expect (fun b => v b.1*v b.2)]
  simp only [← mul_sum,←sum_mul,←sq,ZMod.card]
  unfold feature firstMoment secondMoment fieldLaw
  simp only [FiniteLaw.expect_uniform,ZMod.card]
  change ((∑ u,v u)^2 - ∑ u,v u^2)/((p:ℝ)*(p-1)) =
    (((∑ u,v u)/p)^2-(p:ℝ)⁻¹*((∑ u,v u^2)/p))/(1-(p:ℝ)⁻¹)
  have p1 : (1:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have p0 : (p:ℝ)≠0 := by linarith
  have hp : (p:ℝ)-1≠0 := by linarith
  field_simp

theorem product_norm (hp : 3≤p) (w : ZMod p→ℝ) :
    nrm pairLaw (predict (productWeight w)) ≤ nrm (fieldLaw p) (feature w) := by
  simpa only [funext (product_feature w)] using predict_features hp (productWeight w)

omit [Nonempty (PairT (ZMod p))] in
theorem exceptional_bound (A : Finset (ZMod p)) (n : ℕ) (hA : A.card≤n) (f : ZMod p→ℝ)
    {b c : ℝ} (marked : ∀ z∈A, |f z|≤b) (other : ∀ z∉A,|f z|≤c) :
    nrm (fieldLaw p) f^2≤(n:ℝ)*(p:ℝ)⁻¹*b^2+c^2 := by
  rw [nrm_sq_expect,fieldLaw,FiniteLaw.expect_uniform,ZMod.card]
  have hp0 : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have e (z : ZMod p) : f z^2 ≤ (if z∈A then b^2 else 0)+c^2 := by
    by_cases hz : z∈A
    · simpa only [hz,ite_true] using ((sq_abs _).symm.le.trans
        (pow_le_pow_left₀ (abs_nonneg _) (marked z hz) 2)).trans (le_add_of_nonneg_right (sq_nonneg c))
    · simpa only [hz,ite_false,zero_add] using (sq_abs _).symm.le.trans
        (pow_le_pow_left₀ (abs_nonneg _) (other z hz) 2)
  have E := sum_le_sum (s:=univ) (fun z _ => e z)
  have hsum : (∑ z : ZMod p, if z∈A then b^2 else 0)=A.card*b^2 := by simp only [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  simp only [sum_add_distrib,hsum,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at E
  rw [div_le_iff₀ hp0]
  have hc : (A.card:ℝ)*b^2≤n*b^2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hA) (sq_nonneg b)
  apply E.trans ((add_le_add_left hc _).trans_eq _)
  field_simp

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.PairTransform
