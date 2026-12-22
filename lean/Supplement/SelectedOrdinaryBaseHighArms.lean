module

public import Supplement.SelectedOrdinaryCovarianceMoment
public import Supplement.SelectedOrdinaryBaseCharacters

/-! A covariance row has a bounded squared norm. In a product of at least
three coordinates this charges two factors to their squared rows and only
one to the off-diagonal pointwise estimate. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Base
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.JointRows.StarOps Sarkozy.Labellings
variable {p : ℕ} [Fact p.Prime]

theorem high_rows (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)
    (T : Finset I) (hT : 2<T.card) (t : ZMod p) :
    let ν := sites hp W hb
    ∑v,|∏k∈T,gam (ν k) t v|≤1+κ*(200*(√(p:ℝ))⁻¹) := by
  classical
  intro ν
  let δ := 200*(√(p:ℝ))⁻¹
  have h0 : 0≤δ := by dsimp [δ];positivity
  have h1 : δ≤1 := by dsimp only [δ];linarith only [rate hp]
  obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk⟩:=two_lt_card_iff.mp hT
  have jm : j∈T.erase i := mem_erase.mpr ⟨Ne.symm ij,hj⟩
  let R := (T.erase i).erase j
  have km : k∈R := mem_erase.mpr ⟨Ne.symm jk,mem_erase.mpr ⟨Ne.symm ik,hk⟩⟩
  let H (v : ZMod p) := ((gam (ν i) t v)^2+(gam (ν j) t v)^2)/2
  have nn (v) : 0≤H v := by dsimp only [H];positivity
  have bump (v : ZMod p) : |∏k∈T,gam (ν k) t v| ≤ (if v=t then 1 else 0)+δ*H v := by
    rw [abs_prod]
    by_cases eq : v=t
    · subst v
      simp only [↓reduceIte]
      apply le_trans _ (le_add_of_nonneg_right (mul_nonneg h0 (nn t)))
      apply le_trans (prod_le_prod₀ (fun _ _=>abs_nonneg _) (fun a (_ : a∈T)=>show |gam (ν a) t t|≤1 by
        rw [abs_of_nonneg (gam_self_nonneg _ _)];exact gam_self_le_one _ _)) (le_of_eq prod_const_one)
    · simp only [eq,↓reduceIte,zero_add]
      have tail : (∏a∈R,|gam (ν a) t v|)≤δ := by
        apply (prod_le_prod₀ (fun _ _=>abs_nonneg _) (fun a (_ : a∈R)=>cov_decay hp h3 W hb a t v (Ne.symm eq))).trans
        rw [prod_const]
        simpa only [pow_one] using (pow_le_pow_of_le_one h0 h1 (show 1≤R.card from card_pos.mpr ⟨k,km⟩))
      have mid : |gam (ν i) t v| *|gam (ν j) t v|≤H v := by
        dsimp only [H];nlinarith only [sq_nonneg (|gam (ν i) t v| - |gam (ν j) t v|),sq_abs (gam (ν i) t v),sq_abs (gam (ν j) t v)]
      rw [←prod_erase_mul T _ hi,←prod_erase_mul (T.erase i) _ jm]
      calc
        _=(∏a∈R,|gam (ν a) t v|)*(|gam (ν i) t v| *|gam (ν j) t v|) := by ring
        _≤δ*H v := mul_le_mul tail mid (mul_nonneg (abs_nonneg _) (abs_nonneg _)) h0
  have sh : ∑v,H v≤κ := by
    simp only [H,←sum_div,sum_add_distrib]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    exact (add_le_add (squared_row h3 (ν i) (density hp W hb i) t) (squared_row h3 (ν j) (density hp W hb j) t)).trans_eq (by ring)
  apply (sum_le_sum fun v _=>bump v).trans
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte,←mul_sum]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left sh h0).trans_eq (mul_comm ..))

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Base
