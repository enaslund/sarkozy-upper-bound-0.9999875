module

public import Supplement.PhysicalSelectedFiniteUpperPacketDegrees
public import Supplement.PhysicalSelectedJointExponentialSeries
import all Supplement.PhysicalSelectedJointExponentialBackgrounds
import all Supplement.PhysicalSelectedJointExponentialSeries

/-! Complete the matching and generic background at each fold degree.
When the upper and fold parities differ, one matching site is marked,
so the coefficient is evaluated at the successor matching degree. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
open Finset Filter Sarkozy.Allocation Sarkozy.ClassData Sarkozy.MeanCredit Sarkozy.MeanCredit2

noncomputable def upperMeanBackground (marked : Bool) (V G : ℝ) :=
  if marked then bgVal aZeta (zeta0:ℝ) 8 (V+G) V else bgVal aRho 1 10 (V+G) V

noncomputable def upperOutsideValue (sk k : ℕ) (V G : ℝ) :=
  63*Real.exp (V+G)-(sigmaQ:ℝ)^k*upperMeanBackground (decide (¬Even (sk+k))) V G

private theorem rho_rate (sk k n g : ℕ) (h : Even (sk+k)) :
    upperDegreeRate sk (k,n,g)=63-(sigmaQ:ℝ)^k*bg aRho 1 10 n g := by
  rw [←rho_bg]
  simp only [upperDegreeRate,ite_eq_left h,rhoMeanQ,decide_eq_true_eq]
  split_ifs <;> push_cast <;> rfl

private theorem zeta_rate (sk k n g : ℕ) (h : ¬Even (sk+k)) :
    upperDegreeRate sk (k,n+1,g)=63-(sigmaQ:ℝ)^k*bg aZeta (zeta0:ℝ) 8 n g := by
  rw [←zeta_bg]
  simp only [upperDegreeRate,ite_eq_right h,zetaMeanQ,decide_eq_true_eq]
  simp only [show 1≤n+1 by omega,true_and]
  split_ifs <;> rfl

private theorem subtract_bg (a : ℕ → ℝ) (base : ℝ) (cap : ℕ) (s V G : ℝ) :
    HasSum (fun p : ℕ × ℕ => (63-s*bg a base cap p.1 p.2)*outsideMonomial V G p)
      (63*Real.exp (V+G)-s*bgVal a base cap (V+G) V) := by
  have sum := ((hasSum_outside V G).mul_left 63).sub ((hasSum_bg a base cap V G).mul_left s)
  unfold bgVal
  convert sum using 1
  funext p
  unfold outsideMonomial
  ring

def upperMark (sk k : ℕ) := if Even (sk+k) then 0 else 1

theorem upperOutside_sum (sk k : ℕ) (V G : ℝ) :
    HasSum (fun p : ℕ × ℕ => upperDegreeRate sk (k,p.1+upperMark sk k,p.2)*outsideMonomial V G p)
      (upperOutsideValue sk k V G) := by
  by_cases e : Even (sk+k)
  · have hm : upperMark sk k=0 := ite_eq_left e
    have val : upperOutsideValue sk k V G=63*Real.exp (V+G)-(sigmaQ:ℝ)^k*bgVal aRho 1 10 (V+G) V := by
      simp [upperOutsideValue,upperMeanBackground,e]
    rw [val]
    convert subtract_bg aRho 1 10 ((sigmaQ:ℝ)^k) V G using 1
    funext p
    rw [hm,Nat.add_zero,rho_rate sk k p.1 p.2 e]
  · have hm : upperMark sk k=1 := ite_eq_right e
    have val : upperOutsideValue sk k V G=63*Real.exp (V+G)-(sigmaQ:ℝ)^k*bgVal aZeta (zeta0:ℝ) 8 (V+G) V := by
      simp [upperOutsideValue,upperMeanBackground,e]
    rw [val]
    convert subtract_bg aZeta (zeta0:ℝ) 8 ((sigmaQ:ℝ)^k) V G using 1
    funext p
    rw [hm,zeta_rate sk k p.1 p.2 e]

private theorem background_nonneg (sk k : ℕ) (V G : ℝ) (v : 0≤V) (g : 0≤G) (p : ℕ × ℕ) :
    0≤upperDegreeRate sk (k,p.1+upperMark sk k,p.2)*outsideMonomial V G p :=
  mul_nonneg (upperDegreeRate_nonneg _ _) (by unfold outsideMonomial;positivity)

theorem upperOutside_nonneg (sk k : ℕ) (V G : ℝ) (v : 0≤V) (g : 0≤G) : 0≤upperOutsideValue sk k V G :=
  (upperOutside_sum sk k V G).nonneg (background_nonneg sk k V G v g)

noncomputable def upperFoldMonomial (sk k : ℕ) (X : ℝ) := X^(upperMark sk k)*(X^k/(k.factorial:ℝ))

private theorem at_slice (sk k : ℕ) (X V G : ℝ) (d : BlockDegrees) (hd : d.1=k) :
    completedUpperTerm sk X V G d = degreeSlice k (upperMark sk k) (upperFoldMonomial sk k X)
      (fun p => upperDegreeRate sk (k,p.1+upperMark sk k,p.2)*outsideMonomial V G p) d := by
  obtain ⟨k',n,g⟩ := d
  change k'=k at hd
  subst k'
  by_cases h : Even (sk+k)
  · simp [completedUpperTerm,degreeSlice,upperFoldMonomial,upperMark,h,completedPattern,outsideMonomial]
    ring
  · cases n with
    | zero => simp [completedUpperTerm,degreeSlice,upperMark,h]
    | succ n =>
      simp [completedUpperTerm,degreeSlice,upperFoldMonomial,upperMark,h,completedPattern,outsideMonomial]
      ring

/-- Sum the physical matching and generic sites at every fixed fold degree,
with their degree-dependent rebate still paired with the positive cost. -/
theorem completedUpper_le_folds (sk : ℕ) (S : Finset BlockDegrees) (X V G : ℝ)
    (hx : 0≤X) (hv : 0≤V) (hg : 0≤G) :
    (∑ d∈S,completedUpperTerm sk X V G d)≤
      ∑ k∈S.image Prod.fst,upperFoldMonomial sk k X*upperOutsideValue sk k V G := by
  classical
  rw [←sum_fiberwise_of_maps_to (s:=S) (t:=S.image Prod.fst) (g:=Prod.fst) (fun d hd => mem_image_of_mem _ hd)]
  apply sum_le_sum
  intro k _
  let F (p : ℕ × ℕ) := upperDegreeRate sk (k,p.1+upperMark sk k,p.2)*outsideMonomial V G p
  let W := S.filter (fun d => d.1=k)
  have eqn (d) (hd : d∈W) := at_slice sk k X V G d (mem_filter.mp hd).2
  rw [sum_congr rfl eqn]
  exact partial_slice W k (upperMark sk k) _ (by unfold upperFoldMonomial; positivity) F
    (background_nonneg sk k V G hv hg) (upperOutside_sum sk k V G)

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
