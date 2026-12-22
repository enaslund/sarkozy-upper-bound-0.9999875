module

public import Supplement.SelectedMiddleL21Extension
public import Supplement.SelectedMiddleL21GramScalars

/-! The six physical L21 Gram rows, including overlap and pivot-density
errors from all of their neighbours. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L21.Phase
open Finset Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.SpectralD.Cx Sarkozy.MiddlePrimeInputs

private noncomputable def modelCost (a b : ℕ) (k l : Half) : ℕ :=
  if k=l then a else 2^(D.Nset k ∩ D.Nset l).card*b

theorem nset_card : ∀ k : Half,(D.Nset k).card=2 := by decide +kernel
private theorem union_card : ∀ k l : Half,(D.Nset k ∪ D.Nset l).card≤4 := by decide +kernel
private theorem model_costs : ∀ k, (∑ l,modelCost 5 21 k l)=152 ∧ (∑ l,modelCost 4 116 k l)=816 := by decide +kernel

variable {p : ℕ} [Fact p.Prime]

private theorem entries (hp : 2^24 ≤ p) (k l : Half) :
    let r := rp p
    let A := Rprime p D 12 order k
    let B := Rprime p D 12 order l
    let e := err p 2
    let u := err p (D.Nset k ∪ D.Nset l).card
    0≤devConst A e ∧ devConst A e ≤ 58*r ∧ 4*e/(1-e) ≤ 5*r ∧
      max ((1+u)/((1-e)*(1-e))-1) (1-(1-u)/((1+e)*(1+e))) ≤ 21*r ∧
      4*(A-1)^2/(1-e) ≤ 4*r ∧ (1+u)/((1-e)*(1-e))*((A-1)+(B-1)+(A-1)*(B-1)) ≤ 116*r :=
  entry_prices (radius hp).1.le (radius hp).2.1 (errors hp).1 (errors hp).2.1
    ((errors hp).2.2 _ (union_card k l)).1 ((errors hp).2.2 _ (union_card k l)).2
    (pivot_price hp k).1 (pivot_price hp k).2 (pivot_price hp l).1 (pivot_price hp l).2

theorem beta_rows (hp : 2^24 ≤ p) (k : Half) :
    ∑ l, betaG D.Nset (sgnZ (p:=p) D) (err p) k l ≤ 152*rp p := by
  calc _ ≤ ∑ l,(modelCost 5 21 k l:ℝ)*rp p := by
          refine sum_le_sum fun l _ => ?_
          have h := entries hp k l
          unfold betaG modelCost
          rw [nset_card,nset_card]
          split_ifs with he hc
          · norm_num only [Nat.cast_ofNat,show (2:ℝ)^2=4 by norm_num]; exact h.2.2.1
          · push_cast
            exact (mul_le_mul_of_nonneg_left h.2.2.2.1 (show (0:ℝ) ≤ 2^_ by positivity)).trans_eq (by ring)
          · have hr := (radius hp).1.le
            positivity
       _ = _ := by rw [← sum_mul,← Nat.cast_sum,(model_costs k).1]; norm_num

theorem x_rows (hp : 2^24 ≤ p) (k : Half) :
    ∑ l,bX D.Nset (sgnZ (p:=p) D) (err p) (Rprime p D 12 order) k l ≤ 816*rp p := by
  calc _ ≤ ∑ l,(modelCost 4 116 k l:ℝ)*rp p := by
          refine sum_le_sum fun l _ => ?_
          have h := entries hp k l
          unfold bX modelCost
          rw [nset_card,nset_card]
          split_ifs with he hc
          · norm_num only [Nat.cast_ofNat,show (2:ℝ)^2=4 by norm_num]; exact h.2.2.2.2.1
          · push_cast
            calc _ = (2:ℝ)^(D.Nset k ∩ D.Nset l).card * _ := by ring
                 _ ≤ (2:ℝ)^(D.Nset k ∩ D.Nset l).card * (116*rp p) :=
                   mul_le_mul_of_nonneg_left h.2.2.2.2.2 (by positivity)
                 _ = _ := by ring
          · have hr := (radius hp).1.le
            positivity
       _ = _ := by rw [← sum_mul,← Nat.cast_sum,(model_costs k).2]; norm_num

theorem gamma (hp : 2^24 ≤ p) :
    ∑ k, ((2:ℝ)^(D.Nset k).card*(1+err p (D.Nset k).card) *
      devConst (Rprime p D 12 order k) (err p (D.Nset k).card)^2 +
      (Fintype.card Half:ℝ)*4^(D.Nset k).card/p) ≤ (300*rp p)^2 := by
  let r := rp p
  have hr := (radius hp).1.le
  have he := (errors hp).2.1
  have hsmall : 1+err p 2 ≤ 1001/1000 := by linarith only [he,(radius hp).2.1]
  have hc : Fintype.card Half=6 := by decide +kernel
  calc _ ≤ ∑ _ : Half,(4*(1001/1000)*(58*r)^2+96*r^2) := by
          refine sum_le_sum fun k _ => ?_
          rw [nset_card,hc]
          norm_num only [Nat.cast_ofNat,show (2:ℝ)^2=4 by norm_num,show (4:ℝ)^2=16 by norm_num]
          have h := entries hp k k
          have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hsmall (show 0≤(4:ℝ) by norm_num))
            (pow_le_pow_left₀ h.1 h.2.1 2) (sq_nonneg _) (by norm_num)
          norm_num at h1
          exact add_le_add h1 (le_of_eq (by dsimp only [r]; rw [(radius hp).2.2.1]; ring))
       _ = 6*(4*(1001/1000)*(58*r)^2+96*r^2) := by rw [sum_const,card_univ,hc,nsmul_eq_mul,Nat.cast_ofNat]
       _ ≤ _ := by dsimp only [r]; nlinarith only [sq_nonneg (rp p)]

end Sarkozy.RecordInduction.MiddleRoot.L21.Phase
