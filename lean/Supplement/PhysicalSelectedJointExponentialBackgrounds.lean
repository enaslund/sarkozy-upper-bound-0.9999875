module

public import Supplement.PhysicalSelectedJointMarkedPrices

/-! Evaluation of the invariant and generic outside sums at their actual
two scalar totals. The quadratic polarization uses their shared E-add reserve. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Sarkozy.Allocation Sarkozy.ClassData Sarkozy.MeanCredit Sarkozy.MeanCredit2

noncomputable def outsideMonomial (V G : ℝ) (p : ℕ × ℕ) :=
  V^p.1/(p.1.factorial:ℝ)*(G^p.2/(p.2.factorial:ℝ))

private theorem hasSum_outside (V G : ℝ) : HasSum (outsideMonomial V G) (Real.exp (V+G)) := by
  unfold outsideMonomial
  have h := hasSum_bg (fun _ => 1) 1 0 V G
  simpa only [bg,ite_self,one_mul,sub_self,zero_mul,sum_const_zero,add_zero] using h

private theorem eta_bg (n g : ℕ) : (etaMeanQ (decide (g=0)) (n+2):ℝ)=bg aEta (eta0:ℝ) 8 n g := by
  have e : n+2≤10 ↔ n≤8 := by omega
  simp only [etaMeanQ,bg,aEta,decide_eq_true_eq,e]
  split_ifs <;> rfl

private theorem zeta_bg (n g : ℕ) : (zetaMeanQ (decide (g=0)) (n+1):ℝ)=bg aZeta (zeta0:ℝ) 8 n g := by
  have e : n+1≤9 ↔ n≤8 := by omega
  simp only [zetaMeanQ,bg,aZeta,decide_eq_true_eq,e]
  split_ifs <;> rfl

private theorem rho_bg (n g : ℕ) : (rhoMeanQ (decide (g=0)) n:ℝ)=bg aRho 1 10 n g := by
  simp only [rhoMeanQ,bg,aRho,decide_eq_true_eq]
  split_ifs <;> push_cast <;> rfl

noncomputable def pairOutsideValue (V G : ℝ) :=
  63*(((wQ 12:ℝ)+(wQ 13:ℝ))/2)*Real.exp (V+G)-bgVal aEta (eta0:ℝ) 8 (V+G) V

noncomputable def oddOutsideValue (k : ℕ) (V G : ℝ) :=
  (63/4:ℝ)*Real.exp (V+G)-(sigmaQ:ℝ)^k*bgVal aZeta (zeta0:ℝ) 8 (V+G) V

noncomputable def polarOutsideValue (u : ℝ) :=
  8/(hStar:ℝ)^2*((Real.exp u-1-u)/u^2)

noncomputable def evenOutsideValue (k : ℕ) (V G : ℝ) :=
  63*(pureFoldCostQ k:ℝ)*Real.exp (V+G)-(sigmaQ:ℝ)^k*bgVal aRho 1 10 (V+G) V-
    (if k=2 then polarOutsideValue (rH*(V+G)) else 0)

theorem pair_outside_sum (V G : ℝ) :
    HasSum (fun p : ℕ × ℕ => pairDegreeRate (p.1+2) p.2*outsideMonomial V G p) (pairOutsideValue V G) := by
  unfold pairOutsideValue bgVal
  have h := ((hasSum_outside V G).mul_left (63*(((wQ 12:ℝ)+(wQ 13:ℝ))/2))).sub (hasSum_bg aEta (eta0:ℝ) 8 V G)
  convert h using 1
  funext p
  simp only [pairDegreeRate,eta_bg,outsideMonomial]
  ring

theorem odd_outside_sum (k : ℕ) (V G : ℝ) :
    HasSum (fun p : ℕ × ℕ => oddDegreeRate k (p.1+1) p.2*outsideMonomial V G p) (oddOutsideValue k V G) := by
  unfold oddOutsideValue bgVal
  have h := ((hasSum_outside V G).mul_left (63/4:ℝ)).sub ((hasSum_bg aZeta (zeta0:ℝ) 8 V G).mul_left ((sigmaQ:ℝ)^k))
  convert h using 1
  funext p
  simp only [oddDegreeRate,Rat.cast_mul,Rat.cast_pow,zeta_bg,outsideMonomial]
  ring

private theorem polar_outside_sum (V G : ℝ) (hV : 0≤V) (hG : 0≤G) (hu : rH*(V+G)≠0) :
    HasSum (fun p : ℕ × ℕ => (4/(hStar:ℝ)^2*rH^(p.1+p.2)/((2+p.1+p.2).choose 2:ℝ))*outsideMonomial V G p)
       (polarOutsideValue (rH*(V+G))) := by
  let A (n : ℕ) := 4/(hStar:ℝ)^2*rH^n/((n+2).choose 2:ℝ)
  have posA (n) : 0 ≤ A n := div_nonneg (mul_nonneg (div_nonneg (by norm_num) (sq_nonneg _)) (pow_nonneg outsideShare_bounds.1 _)) (Nat.cast_nonneg _)
  have h := (hasSum_familyI (hStar:ℝ) 1 (rH*(V+G)) (by norm_num [hStar]) hu).mul_left 2
  have h₁ : HasSum (fun n => A n*((V+G)^n/n.factorial)) (polarOutsideValue (rH*(V+G))) := by
    convert h using 1
    · funext n
      simp only [A,mul_pow,div_eq_mul_inv,mul_inv_rev,one_pow]
      ring
    · unfold polarOutsideValue
      ring
  have h₂ := hasSum_antidiag A posA V G hV hG _ h₁
  convert h₂ using 1
  funext p
  rw [show 2+p.1+p.2=p.1+p.2+2 by omega]
  rfl

theorem even_outside_sum (k : ℕ) (V G : ℝ) (hV : 0≤V) (hG : 0≤G) (hu : rH*(V+G)≠0) :
    HasSum (fun p : ℕ × ℕ => evenDegreeRate k p.1 p.2*outsideMonomial V G p) (evenOutsideValue k V G) := by
  have h := ((hasSum_outside V G).mul_left (63*(pureFoldCostQ k:ℝ))).sub ((hasSum_bg aRho 1 10 V G).mul_left ((sigmaQ:ℝ)^k))
  by_cases hk : k=2
  · subst k
    simp only [evenOutsideValue,ite_true,bgVal]
    have hs := h.sub (polar_outside_sum V G hV hG hu)
    convert hs using 1
    funext p
    simp only [evenDegreeRate,Rat.cast_mul,Rat.cast_pow,rho_bg,outsideMonomial,ite_true]
    ring
  · unfold evenOutsideValue bgVal
    rw [ite_eq_right hk,sub_zero]
    convert h using 1
    funext p
    simp only [evenDegreeRate,hk,ite_false,sub_zero,Rat.cast_mul,Rat.cast_pow,rho_bg,outsideMonomial]
    ring

/-- With zero invariant and generic charges, only the constant coefficient survives.
The closed expression then books zero polarization credit, which is conservative. -/
theorem even_outside_bounded_sum (k : ℕ) (V G : ℝ) (hV : 0 ≤ V) (hG : 0 ≤ G) :
    ∃ total ≤ evenOutsideValue k V G,
      HasSum (fun p : ℕ × ℕ => evenDegreeRate k p.1 p.2 * outsideMonomial V G p) total := by
  by_cases hu : rH * (V + G) = 0
  · have hr : rH ≠ 0 := by norm_num [rH, rhoHq]
    have hs := (mul_eq_zero.mp hu).resolve_left hr
    obtain rfl : V = 0 := by linarith
    obtain rfl : G = 0 := by linarith
    have outside (k' : ℕ × ℕ) (hne : k' ≠ (0, 0)) : outsideMonomial 0 0 k' = 0 := by
      obtain ⟨n,g⟩ := k'
      by_cases hn : n = 0
      · have hg : g ≠ 0 := fun h => hne (Prod.ext hn h)
        simp [outsideMonomial,hg]
      · simp [outsideMonomial,hn]
    have hbg : bgVal aRho 1 10 0 0 = 1 := by
      unfold bgVal
      rw [sum_eq_zero (fun j _ => ?_)]
      · simp
      · by_cases hj : j = 0 <;> simp [hj,aRho]
    refine ⟨_, ?_, hasSum_single (0,0) (fun q hq => by rw [outside q hq,mul_zero])⟩
    simp only [evenOutsideValue,evenDegreeRate,outsideMonomial,hbg,polarOutsideValue,
      rhoMeanQ,Nat.zero_le,decide_true,add_zero,mul_zero,Real.exp_zero,
      zero_pow (by decide : 2 ≠ 0),div_zero,ite_self,sub_zero,pow_zero,
      Nat.factorial_zero,Nat.cast_one,div_one,mul_one,Rat.cast_pow]
    split_ifs <;> norm_num
    positivity
  · exact ⟨_, le_rfl, even_outside_sum k V G hV hG hu⟩

end Sarkozy.RecordInduction.Selected.Repair
