module

public import Supplement.PhysicalSelectedJointDegreeSeries
public import Supplement.PhysicalSelectedJointExponentialBackgrounds

/-! Closed-form completion of the entire middle residual in the actual
three scalar totals, including the four retained mean corrections. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Sarkozy.Allocation Sarkozy.ClassData Sarkozy.MeanCredit Sarkozy.MeanCredit2

private noncomputable def degreeSlice (k r : ℕ) (a : ℝ) (F : ℕ × ℕ → ℝ) (d : BlockDegrees) :=
  if d.1=k ∧ r≤d.2.1 then a*F (d.2.1-r,d.2.2) else 0

private theorem partial_slice (S : Finset BlockDegrees) (k r : ℕ) (a : ℝ) (ha : 0≤a)
    (F : ℕ × ℕ → ℝ) (hF : ∀ p,0≤F p) {total : ℝ} (hs : HasSum F total) :
    (∑ d∈S,degreeSlice k r a F d)≤a*total := by
  classical
  let W := S.filter fun d => d.1=k ∧ r≤d.2.1
  let p := fun d : BlockDegrees => (d.2.1-r,d.2.2)
  have hinj : Set.InjOn p (W : Set BlockDegrees) := by
    rintro ⟨f,n,g⟩ hu ⟨f',n',g'⟩ hv he
    obtain ⟨hf,hn⟩ := (mem_filter.mp hu).2
    obtain ⟨hf',hn'⟩ := (mem_filter.mp hv).2
    have he₁ := congrArg (fun u : ℕ × ℕ => u.1) he
    have he₂ := congrArg (fun u : ℕ × ℕ => u.2) he
    change n-r=n'-r at he₁
    change g=g' at he₂
    change r≤n at hn
    change r≤n' at hn'
    have eqn : n=n' := by omega
    exact Prod.ext (hf.trans hf'.symm) (Prod.ext eqn he₂)
  have eq : (∑ d∈S,degreeSlice k r a F d)=a*∑ q∈W.image p,F q := by
    rw [sum_image hinj,mul_sum]
    exact (sum_filter ..).symm
  rw [eq]
  exact mul_le_mul_of_nonneg_left (sum_le_hasSum _ (fun q _ => hF q) hs) ha

private noncomputable def pairSlice (X V G : ℝ) := degreeSlice 0 2 (X^2/2)
  (fun p => pairDegreeRate (p.1+2) p.2*outsideMonomial V G p)
private noncomputable def oddSlice (k : ℕ) (X V G : ℝ) := degreeSlice k 1 (X^(k+1)/(k.factorial:ℝ))
  (fun p => oddDegreeRate k (p.1+1) p.2*outsideMonomial V G p)
private noncomputable def evenSlice (k : ℕ) (X V G : ℝ) := degreeSlice k 0 (X^k/(k.factorial:ℝ))
  (fun p => evenDegreeRate k p.1 p.2*outsideMonomial V G p)

private theorem slices_eq (X V G : ℝ) (d : BlockDegrees) :
    completedMiddleTerm X V G d=pairSlice X V G d+
    oddSlice 1 X V G d+oddSlice 3 X V G d+oddSlice 5 X V G d+
    evenSlice 2 X V G d+evenSlice 4 X V G d+evenSlice 6 X V G d := by
  classical
  obtain ⟨k,n,g⟩ := d
  unfold completedMiddleTerm completedMarkedTerm pairSlice oddSlice evenSlice degreeSlice completedPattern outsideMonomial
  dsimp only
  by_cases h : k≤6
  · interval_cases k <;> simp only [OddFoldDegree,EvenFoldDegree,Nat.sub_zero,Nat.zero_le, and_true] <;>
      norm_num [Nat.factorial] <;> (try split_ifs) <;>
      first | (simp only [Nat.sub_add_cancel (show 2≤n by omega)] <;> ring) |
        (simp only [Nat.sub_add_cancel (show 1≤n by omega)] <;> ring) | ring
  · have h₀ : k≠0 := by omega
    have h₁ : k≠1 := by omega
    have h₂ : k≠2 := by omega
    have h₃ : k≠3 := by omega
    have h₄ : k≠4 := by omega
    have h₅ : k≠5 := by omega
    have h₆ : k≠6 := by omega
    simp [OddFoldDegree,EvenFoldDegree,h₀,h₁,h₂,h₃,h₄,h₅,h₆]

noncomputable def middleExponentialPrice (X V G : ℝ) :=
  X^2/2*pairOutsideValue V G+
    X^2*oddOutsideValue 1 V G+X^4/6*oddOutsideValue 3 V G+X^6/120*oddOutsideValue 5 V G+
    X^2/2*evenOutsideValue 2 V G+X^4/24*evenOutsideValue 4 V G+X^6/720*evenOutsideValue 6 V G

theorem degreeSeries_le_exponential (S : Finset BlockDegrees) (X V G : ℝ) (hX : 0≤X) (hV : 0≤V) (hG : 0≤G) :
    (∑ d∈S,completedMiddleTerm X V G d) ≤ middleExponentialPrice X V G := by
  classical
  have hBG (p) : 0≤outsideMonomial V G p := by unfold outsideMonomial;positivity
  have hp : (∑ d∈S,pairSlice X V G d)≤X^2/2*pairOutsideValue V G :=
    partial_slice S 0 2 _ (by positivity) _ (fun p => mul_nonneg (pairDegreeRate_nonneg (by omega) p.2) (hBG p)) (pair_outside_sum V G)
  have ho (k : ℕ) (hk : OddFoldDegree k) : (∑ d∈S,oddSlice k X V G d)≤X^(k+1)/(k.factorial:ℝ)*oddOutsideValue k V G :=
    partial_slice S k 1 _ (by positivity) _ (fun p => mul_nonneg (oddDegreeRate_nonneg hk (by omega) p.2) (hBG p)) (odd_outside_sum k V G)
  have he (k : ℕ) (hk : EvenFoldDegree k) : (∑ d∈S,evenSlice k X V G d)≤X^k/(k.factorial:ℝ)*evenOutsideValue k V G :=
    by
      obtain ⟨total, htotal, hsum⟩ := even_outside_bounded_sum k V G hV hG
      exact (partial_slice S k 0 _ (by positivity) _ (fun p => mul_nonneg (evenDegreeRate_nonneg hk p.1 p.2) (hBG p)) hsum).trans
        (mul_le_mul_of_nonneg_left htotal (by positivity))
  have h := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hp (ho 1 (by norm_num [OddFoldDegree]))) (ho 3 (by norm_num [OddFoldDegree])))
    (ho 5 (by norm_num [OddFoldDegree]))) (he 2 (by norm_num [EvenFoldDegree]))) (he 4 (by norm_num [EvenFoldDegree]))) (he 6 (by norm_num [EvenFoldDegree]))
  simp_rw [slices_eq,sum_add_distrib]
  simpa only [middleExponentialPrice,show (1+1:ℕ)=2 by decide,show (3+1:ℕ)=4 by decide,show (5+1:ℕ)=6 by decide,
    show (1:ℕ).factorial=1 by decide,show (2:ℕ).factorial=2 by decide,show (3:ℕ).factorial=6 by decide,
    show (4:ℕ).factorial=24 by decide,show (5:ℕ).factorial=120 by decide,show (6:ℕ).factorial=720 by decide,
    Nat.cast_one,Nat.cast_ofNat,div_one] using h

/-- Closed price in the manuscript's four middle mean quantities and the
conservative physical gross caps. -/
theorem middleExponentialPrice_eq (X V G : ℝ) :
    middleExponentialPrice X V G=63*Real.exp (V+G)*(
      (((wQ 12:ℝ)+(wQ 13:ℝ))/2)*X^2/2+(X^2+X^4/6+X^6/120)/4+
      (pureFoldCostQ 2:ℝ)*X^2/2+(pureFoldCostQ 4:ℝ)*X^4/24+(pureFoldCostQ 6:ℝ)*X^6/720)-
      meanValue X (rH*(V+G)) ((sigmaQ:ℝ)*X) (V+G) V := by
  simp only [middleExponentialPrice,pairOutsideValue,oddOutsideValue,evenOutsideValue,polarOutsideValue,meanValue]
  norm_num only [show (4:ℕ)≠2 by decide,show (6:ℕ)≠2 by decide,ite_false,ite_true,sub_zero]
  ring

set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
attribute [local irreducible] physicalArmCharge physicalInvariantCharge physicalGenericCharge fixedMiddlePatterns

theorem physicalMiddleTotals_nonneg (w : Target.Weil) :
    0≤(physicalMiddleTotals w).1 ∧ 0≤(physicalMiddleTotals w).2.1 ∧ 0≤(physicalMiddleTotals w).2.2 := by
  classical
  dsimp only [physicalMiddleTotals]
  exact ⟨sum_nonneg fun b _ => (charge_positive w b).1,
    sum_nonneg fun b _ => (charge_positive w b).2.1,sum_nonneg fun b _ => (charge_positive w b).2.2⟩

/-- The fixed actual middle residual is paid at a single explicit
exponential price in its three total site charges. -/
theorem fixedPhysicalSeries_le_exponential (w : Target.Weil) : let X := physicalMiddleTotals w
    fixedPhysicalSeries w ≤ middleExponentialPrice X.1 X.2.1 X.2.2 := by
  classical
  let T := physicalMiddleTotals w
  obtain ⟨hx,hv,hg⟩ := physicalMiddleTotals_nonneg w
  exact (fixedPhysicalSeries_le_completed w).trans (degreeSeries_le_exponential _ T.1 T.2.1 T.2.2 hx hv hg)

end Sarkozy.RecordInduction.Selected.Repair
