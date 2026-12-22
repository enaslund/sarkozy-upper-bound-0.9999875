module

public import Supplement.SelectedUpperRowLayerMiddleNonlinear
public import Supplement.SelectedUpperRowLayerMiddleSingleton

/-! Product means of the six columns. All but six unordered signed
singleton contributions cancel by skew-symmetry of the quadratic character. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Middle
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.ExtractionK Sarkozy.JointRows
open Sarkozy.JointRows.StarOps Sarkozy.JointRows.PaleyGauss
open LayerCycles (Y)
open Marginal (sites column diff)
variable {p : ℕ} [Fact p.Prime]

def skew (i j : Fin 6) : ℤ := (sign i j-matchSign i j)-(sign j i-matchSign j i)
private theorem skew_count : (∑i,∑j,|skew i j|:ℤ)=12 := by decide +kernel

private theorem transpose (h3 : p%4=3) (ν : Marginal.Sites p) (i j : Fin 6) :
    single ν j i= -single ν i j := by
  unfold single
  rw [Cuts.expect_comm]
  have eq (x y : ZMod p) : chiR p (x-y)= -chiR p (y-x) := by
    unfold chiR; exact_mod_cast ReservedFold.chi_rev h3 y x
  simp only [FiniteLaw.expect,←sum_neg_distrib,←mul_neg]
  apply sum_congr rfl
  intro t _
  congr 1
  apply sum_congr rfl
  intro y _
  rw [eq y t]

private theorem signed_singletons (h3 : p%4=3) (ν : Marginal.Sites p) {c : ℝ} (bound : ∀i j,|single ν i j|≤c) :
    |∑j,∑i,((sign i j:ℝ)-(matchSign i j:ℝ))*single ν i j|≤6*c := by
  let a := fun i j=>(sign i j:ℝ)-(matchSign i j:ℝ)
  let S := ∑j,∑i,a i j*single ν i j
  have swap : ∑j,∑i,a j i*single ν i j= -S := by
    rw [sum_comm]
    unfold S
    simp only [←sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    rw [transpose h3 ν i j,mul_neg]
  have eq : ∑j,∑i,(skew i j:ℝ)*single ν i j=2*S := by
    have aeq (i j : Fin 6) : (skew i j:ℝ)=a i j-a j i := by simp only [skew,a,Int.cast_sub]
    simp only [aeq,sub_mul,sum_sub_distrib]
    change S-(∑j,∑i,a j i*single ν i j)=_
    rw [swap];ring
  have C : (∑j,∑i,|(skew i j:ℝ)|)=12 := by rw [sum_comm];exact_mod_cast skew_count
  have H : |∑j,∑i,(skew i j:ℝ)*single ν i j|≤(∑j,∑i,|(skew i j:ℝ)|)*c := by
    rw [sum_mul]
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro j _
    rw [sum_mul]
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro i _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (bound i j) (abs_nonneg _)
  rw [eq,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),C] at H
  change |S|≤_
  linarith only [H]

private theorem avg_column (ν : Marginal.Sites p) (s : Exterior.Sign) (j : Fin 6) :
    (blockLaw ν).expect (fun x=>column ν s x j)=
      (ν j).expect (fun t=>∏i∈pinNY s j, (1+(s i j:ℝ)*mchi (ν i) t)) := by
  unfold column
  rw [Cuts.expect_comm]
  apply FiniteLaw.expect_congr
  intro t
  rw [show (blockLaw ν).expect (fun x=>∏i,(1+(s i j:ℝ)*chiR p (t-x i)))=_
    from expect_prod_mem ν univ (fun i a=>1+(s i j:ℝ)*chiR p (t-a)),pinNY,prod_filter]
  apply prod_congr rfl
  intro i _
  rw [FiniteLaw.expect_add,FiniteLaw.expect_const,FiniteLaw.expect_const_mul]
  by_cases z : s i j=0 <;> simp [z,mchi]

variable (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p)
    (hb : Function.Injective (unc b))

private theorem nonlinear_column (s : Exterior.Sign) (hs : ∀i j,s i j=0 ∨ s i j=1 ∨ s i j= -1)
    (j : Fin 6) {k : ℕ} (hk : k=2 ∨ k=3) (deg : (pinNY s j).card=k) :
    let ν := sites hp h3 W b hb
    let budget : ℝ := if k=2 then 100 else 301
    |(blockLaw ν).expect (fun x=>column ν s x j)-1-∑i,(s i j:ℝ)*single ν i j| ≤ budget/(p:ℝ) := by
  intro ν budget
  let r := (√(p:ℝ))⁻¹
  have r0 : 0≤r := by positivity
  have r1 : r≤1/10000000 := RowFoldE.inv_sqrt_le hp
  let f := fun i t=>1+(s i j:ℝ)*mchi (ν i) t
  let L := pinNY s j
  let g := fun t=>(∏i∈L,f i t)-1-∑i∈L,(f i t-1)
  have point (t : ZMod p) (nz : (ν j).weight t≠0) : |g t|≤budget/(p:ℝ) := by
    have M (i : Fin 6) : |mchi (ν i) t|≤10*r :=
      coord_mean hp h3 W b hb (order.symm j).1 (order.symm i).1 (order.symm j).2 (order.symm i).2 t nz
    have H := product_error (fun i=>f i t) (show 0≤10*r by positivity) (fun i=>by
      unfold f
      rcases hs i j with z|z|z <;> simp [z] <;> first | exact M i | positivity) L
    change |g t|≤_ at H
    rw [show L.card=k from deg] at H
    have inv : (p:ℝ)⁻¹=r^2 := by rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg p)]
    apply H.trans
    rw [div_eq_mul_inv,inv]
    rcases hk with rfl|rfl
    · norm_num [budget];ring_nf;exact le_rfl
    · norm_num [budget]
      nlinarith only [mul_le_mul_of_nonneg_right r1 (sq_nonneg r),sq_nonneg r]
  have pos : 0≤budget/(p:ℝ) := by unfold budget;split <;> positivity
  have avg := (Cuts.abs_expect_le_nrm (ν j) g).trans (nrm_le_of_abs_le (ν j) g pos point)
  have id : (ν j).expect g=(blockLaw ν).expect (fun x=>column ν s x j)-1-∑i,(s i j:ℝ)*single ν i j := by
    rw [avg_column]
    unfold g
    rw [FiniteLaw.expect_sub,FiniteLaw.expect_sub,FiniteLaw.expect_const,StarOps.expect_finset_sum]
    congr 1
    unfold L pinNY
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases z : s i j=0
    · simp [z]
    rw [ite_eq_left z]
    unfold f
    simp only [add_sub_cancel_left,FiniteLaw.expect_const_mul]
    rfl
  rw [id] at avg
  exact avg

theorem product_mean (TV : Target.TwoVariable) :
    let ν := sites hp h3 W b hb
    |(blockLaw ν).expect (diff ν)|≤3800/(p:ℝ) := by
  intro ν
  let E := fun s j=>(blockLaw ν).expect (fun x=>column ν s x j)
  let T := fun (s : Exterior.Sign) (j : Fin 6)=>∑i,(s i j:ℝ)*single ν i j
  have lin := signed_singletons h3 ν (singleton hp h3 W b hb TV)
  have err (j : Fin 6) : |(E sign j-1-T sign j)-(E matchSign j-1-T matchSign j)| ≤
      401/(p:ℝ) := by
    have f := nonlinear_column hp h3 W b hb sign (by decide +kernel) j (k:=3) (by decide) ((by decide +kernel : ∀j,(pinNY sign j).card=3) j)
    have e := nonlinear_column hp h3 W b hb matchSign (by decide +kernel) j (k:=2) (by decide) ((by decide +kernel : ∀j,(pinNY matchSign j).card=2) j)
    apply (abs_sub ..).trans
    apply (add_le_add f e).trans
    norm_num
    ring_nf
    exact le_rfl
  have S : |∑j,((E sign j-1-T sign j)-(E matchSign j-1-T matchSign j))| ≤ 6*(401/(p:ℝ)) :=
    (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun j _=>err j).trans_eq (by simp))
  have eq : (blockLaw ν).expect (diff ν)=
      (∑j,((E sign j-1-T sign j)-(E matchSign j-1-T matchSign j)))+
      (∑j,∑i,((sign i j:ℝ)-(matchSign i j:ℝ))*single ν i j) := by
    unfold diff
    rw [StarOps.expect_finset_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [FiniteLaw.expect_sub]
    simp only [sub_mul,sum_sub_distrib]
    change E sign j-E matchSign j=_+(T sign j-T matchSign j)
    ring
  rw [eq]
  apply (abs_add_le ..).trans
  apply (add_le_add S lin).trans
  simp only [div_eq_mul_inv]
  linarith only [inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) p)]

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Middle
