module

public import Supplement.SelectedUpperRowLayerMarginalExpansion

/-! Orthogonality over the nonempty leaf supports gives a 42/√p bound
for the centered sum of the six folded-minus-matching column integrals. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Marginal
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.UpperRecords
  Sarkozy.JointRows Sarkozy.JointRows.StarOps Sarkozy.JointRows.PaleyGauss Sarkozy.Labellings
open LayerCycles (Y)
open Exterior (Sign)
variable {p : ℕ} [Fact p.Prime]

private theorem coefficients (s : Sign) (hs : ∀ i j,s i j=0 ∨ s i j=1 ∨ s i j= -1)
    (T : Finset (Fin 6)) (j : Fin 6) : |(principal s T j:ℝ)|≤1 := by
  rw [principal,Int.cast_prod,Finset.abs_prod]
  calc
    _ ≤ ∏ _i∈T,(1:ℝ) := prod_le_prod₀ (fun _ _=>abs_nonneg _) (fun i _=>by rcases hs i j with h|h|h <;> norm_num [h])
    _ = _ := by simp

private theorem complement_error (ν : Sites p) (s : Sign) (hs : ∀ i j,s i j=0 ∨ s i j=1 ∨ s i j= -1)
    (T : Finset (Fin 6)) (j : Fin 6) (t : ZMod p) (hm : ∀ i,|mchi (ν i) t|≤1/1000000) :
    |complement ν s T j t - 1| ≤ 1/100000 := by
  apply (Star.abs_prod_one_add_sub_one_le (univ \ T) (fun i=>(s i j:ℝ)*mchi (ν i) t)
    (β:=1/1000000) (fun i _=>by
      rcases hs i j with h|h|h <;> simp [h] <;> simpa only [one_div] using hm i)).trans
  have h := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤1+1/1000000)
    (show (univ \ T).card≤6 from card_le_univ _ |>.trans_eq (by decide))
  linarith only [h]

theorem point_contribution (ν : Sites p) (T : Finset (Fin 6)) (j : Fin 6) (t : ZMod p)
    (hm : ∀ i,|mchi (ν i) t|≤1/1000000) :
    |(principal sign T j:ℝ)*complement ν sign T j t -
      (principal matchSign T j:ℝ)*complement ν matchSign T j t| ≤ (allowance T j:ℝ) := by
  let a : ℝ := principal sign T j
  let d : ℝ := principal matchSign T j
  let f := complement ν sign T j t
  let e := complement ν matchSign T j t
  have fs : ∀ i j,sign i j=0 ∨ sign i j=1 ∨ sign i j= -1 := by decide +kernel
  have es : ∀ i j,matchSign i j=0 ∨ matchSign i j=1 ∨ matchSign i j= -1 := by decide +kernel
  have split : a*f-d*e=(a-d)+a*(f-1)-d*(e-1) := by ring
  change |a*f-d*e|≤_
  rw [split]
  apply ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
  rw [abs_mul,abs_mul]
  have x := mul_le_mul (coefficients sign fs T j) (complement_error ν sign fs T j t hm) (abs_nonneg _) zero_le_one
  have y := mul_le_mul (coefficients matchSign es T j) (complement_error ν matchSign es T j t hm) (abs_nonneg _) zero_le_one
  unfold allowance
  push_cast
  dsimp only [a,d,f,e]
  linarith only [x,y]

theorem orthogonal_sum (ν : Sites p) (A : Finset (Finset (Fin 6))) (g : Finset (Fin 6)→ZMod p→ℝ) :
    ip (blockLaw ν) (fun x=>∑ T∈A,wOp ν T (g T) x) (fun x=>∑ T∈A,wOp ν T (g T) x) =
      ∑ T∈A, ip (blockLaw ν) (wOp ν T (g T)) (wOp ν T (g T)) := by
  unfold ip
  simp only [sum_mul,mul_sum]
  rw [StarOps.expect_finset_sum]
  apply sum_congr rfl
  intro T hT
  rw [StarOps.expect_finset_sum]
  apply sum_eq_single T
  · intro U _ diff
    exact Star.hoeffding_orthogonal ν diff (wOp_exactSupport ..) (wOp_exactSupport ..)
  · exact fun h=>False.elim (h hT)

variable (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p)
    (hb : Function.Injective (unc b))

noncomputable def budget (T : Finset (Fin 6)) := ∑ j,(allowance T j:ℝ)

private theorem amp_norm (T : Finset (Fin 6)) :
    let ν := sites hp h3 W b hb
    let u := FiniteLaw.uniform (ZMod p)
    ip u (amp ν T) (amp ν T) ≤ (4001/1000)*(budget T)^2 := by
  intro ν u
  let B := budget T
  let κ : ℝ := 4001/1000
  let mag (t : ZMod p) := ∑ j,((p:ℝ)*(ν j).weight t)*(allowance T j:ℝ)
  have a0 (i : Fin 6) : 0≤(allowance T i:ℝ) := by unfold allowance;push_cast;positivity
  have b0 : 0≤B := sum_nonneg fun j _=>a0 j
  have bound (t : ZMod p) : |amp ν T t| ≤ mag t := by
    unfold amp
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro j _
    have μ := (ν j).nonneg t
    rw [abs_mul,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) μ)]
    by_cases nz : (ν j).weight t=0
    · rw [nz,mul_zero,zero_mul,zero_mul]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) μ)
    apply point_contribution
    intro i
    have m := coord_mean hp h3 W b hb (order.symm j).1 (order.symm i).1 (order.symm j).2 (order.symm i).2 t nz
    exact m.trans (by linarith only [RowFoldE.inv_sqrt_le hp])
  have top (t : ZMod p) : mag t ≤ κ*B := by
    unfold mag B budget
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_right _ (a0 i)
    have H := LayerCycles.coord_density hp h3 W b hb (order.symm i).1 (order.symm i).2 t
    have p0 : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
    change (ν i).weight t≤κ/p at H
    simpa only [mul_comm] using (le_div_iff₀ p0).mp H
  have avg : u.expect mag = B := by
    unfold mag
    rw [StarOps.expect_finset_sum]
    apply sum_congr rfl
    intro j _
    rw [change_measure]
    exact (ν j).expect_const _
  have sq (t : ZMod p) : amp ν T t*amp ν T t ≤ (κ*B)*mag t := by
    calc
      _ = |amp ν T t| * |amp ν T t| := by rw [←sq,←sq,sq_abs]
      _ ≤ (κ*B)*mag t := mul_le_mul ((bound t).trans (top t)) (bound t) (abs_nonneg _) (mul_nonneg (by norm_num [κ]) b0)
  have H := u.expect_mono sq
  rw [FiniteLaw.expect_const_mul,avg] at H
  exact H.trans_eq (by unfold κ B;ring)

theorem product_bound :
    let ν := sites hp h3 W b hb
    ∃ c : ℝ, nrm (blockLaw ν) (fun x=>diff ν x-c) ≤ 42*(√(p:ℝ))⁻¹ := by
  intro ν
  let u := FiniteLaw.uniform (ZMod p)
  let c := u.expect (amp ν ∅)
  refine ⟨c,?_⟩
  have eq (x : Flat p) : diff ν x-c=∑ T∈active,wOp ν T (amp ν T) x := by
    rw [expansion]
    have h := sum_erase_add (s:=(univ:Finset (Finset (Fin 6)))) (fun T=>wOp ν T (amp ν T) x) (mem_univ ∅)
    have zero : wOp ν ∅ (amp ν ∅) x=c := by simp [wOp,c,u]
    rw [zero] at h
    exact sub_eq_of_eq_add h.symm
  simp_rw [eq]
  let m := fun x=>∑ T∈active,wOp ν T (amp ν T) x
  have form := orthogonal_sum ν active (amp ν)
  have sq (T : Finset (Fin 6)) (hT : T∈active) : ip (blockLaw ν) (wOp ν T (amp ν T)) (wOp ν T (amp ν T)) ≤
      (4001/1000)*(p:ℝ)⁻¹*((4001/1000)*(budget T)^2) := by
    have nonempty : T.Nonempty := nonempty_iff_ne_empty.mpr (ne_of_mem_erase hT)
    have z := wOp_norm_le_odd (by omega : p≠2) ν T nonempty (κ:=4001/1000)
      (fun i _ t=>LayerCycles.coord_density hp h3 W b hb (order.symm i).1 (order.symm i).2 t) (amp ν T)
    exact z.trans (mul_le_mul_of_nonneg_left (amp_norm hp h3 W b hb T) (by positivity))
  have B : ∑ T∈active,(budget T)^2≤110 := by unfold budget; exact_mod_cast support_budget
  have h := sum_le_sum sq
  simp_rw [←mul_assoc] at h
  rw [←mul_sum] at h
  have F := h.trans (mul_le_mul_of_nonneg_left B (by positivity))
  change nrm (blockLaw ν) m≤_
  rw [nrm]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,inv_pow,Real.sq_sqrt (Nat.cast_nonneg p)]
  have N : 0 ≤ (p:ℝ)⁻¹ := by positivity
  linarith only [form,F,N]

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Marginal
