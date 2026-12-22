module

public import Supplement.PhysicalUpperSoftNineMean
public import Sarkozy.PartVLaws.TailSchur

/-! Absolute and centered prices of the stars under the physical graph law.
The quadratic contribution affects the normalizing mass but drops out of
both centered marginal estimates. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
open Finset Sarkozy.SpectralD Sarkozy.SpectralD.StarMatrix Sarkozy.SpectralC Sarkozy.PartV Sarkozy.Labellings
open Sarkozy.Recentering
open scoped BigOperators
variable {p : ℕ} [Fact p.Prime] {k : Fin 3}
variable (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty)

noncomputable def rowPrice (D : I → I → ℝ) (cost : ℕ → ℝ) : ℝ :=
  ∑ i,∑ S ∈ supports I, |∏ j ∈ S,D i j| * cost S.card

private theorem row_abs (D : I → I → ℝ) (f : Finset I → ℝ) (cost : ℕ → ℝ)
    (bound : ∀ S ∈ supports I, |f S|≤cost S.card) : |rowTrace D f|≤rowPrice D cost := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro S hS
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (bound S hS) (abs_nonneg _)

theorem col_eq_row (D : I → I → ℝ) (f : Finset I → ℝ) :
    colTrace D f=rowTrace (fun i j => D j i) f := sum_comm

private theorem nonempty_of_support {S : Finset I} (hs : S∈supports I) : S.Nonempty := by
  have := (mem_filter.mp hs).2
  exact card_pos.mp (by omega)

theorem mass_price (hp3 : p%4=3) (w : WeilBound (ZMod p)) (D : I → I → ℝ) :
    |(halfLaw hn).expect (fun x => (halfLaw hn).expect (fun y => softStarPart D x y))| ≤
      rowPrice D (aConst p) + rowPrice (fun i j => D j i) (aConst p) := by
  have hp2 : p≠2 := by omega
  rw [star_mass hn hp3,col_eq_row]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · apply row_abs
    intro S hs
    change |(halfLaw hn).expect (fun x => (-1:ℝ)^S.card*starMean S x)|≤_
    simpa only [FiniteLaw.expect_const_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] using
      (trace_bound hn hp2 w (nonempty_of_support hs))
  · exact row_abs _ _ _ fun _ hs => trace_bound hn hp2 w (nonempty_of_support hs)

private noncomputable def pairValue (p d : ℕ) : ℝ := if d=2 then -(p:ℝ)⁻¹ else 0

noncomputable def higherCost (p d : ℕ) : ℝ := if d=2 then 0 else aConst p d

private theorem star_deviation (hp2 : p≠2) (w : WeilBound (ZMod p)) (x : I → ZMod p)
    (hx : (halfLaw hn).weight x≠0) {S : Finset I} (hs : S∈supports I) :
    |starMean S x-pairValue p S.card| ≤ higherCost p S.card := by
  by_cases hd : S.card=2
  · simp only [higherCost,pairValue,hd,ite_true,degree_two_on_support hn hp2 S hd x hx,sub_self,abs_zero,le_refl]
  · simp only [higherCost,pairValue,hd,ite_false,sub_zero]
    obtain ⟨_,_,_,inj⟩ := graphWeight_hyps (halfGraph k) (chart_nonempty hn)
    exact abs_starMean_le_aConst hp2 w (nonempty_of_support hs) x (fun i _ j _ he => by
      by_contra hij
      exact inj x i j hx hij he)

omit [Fact p.Prime] in
private theorem higher_nonneg (D : I → I → ℝ) : 0≤rowPrice D (higherCost p) := by
  apply sum_nonneg
  intro i _
  apply sum_nonneg
  intro S hs
  apply mul_nonneg (abs_nonneg _)
  have h2 : 2≤S.card := (mem_filter.mp hs).2
  unfold higherCost aConst
  have h : (2:ℝ)≤S.card := by exact_mod_cast h2
  have hr : 0≤rp p := by unfold rp; positivity
  split_ifs <;> first | positivity | exact mul_nonneg (by linarith) hr

private theorem row_sub (D : I → I → ℝ) (f g : Finset I → ℝ) :
    rowTrace D f-rowTrace D g = rowTrace D (fun S => f S-g S) := by
  simp only [rowTrace,mul_sub,sum_sub_distrib]

private theorem centered_price {X : Type*} [Fintype X] (μ : FiniteLaw X) (f : X → ℝ)
    (base price : ℝ) (h0 : 0≤price) (h : ∀ x,μ.weight x≠0 → |f x-base|≤price) :
    nrm μ (center μ f)≤price := by
  have eq : center μ f = center μ (fun x => f x-base) := by
    funext x
    simp only [center,FiniteLaw.expect_sub,FiniteLaw.expect_const]
    ring
  rw [eq]
  exact (nrm_center_le _ _).trans (PartVLaws.nrm_le_of_abs_le _ _ h0 h)

theorem left_marginal_price (hp3 : p%4=3) (w : WeilBound (ZMod p)) (D : I → I → ℝ) :
    nrm (halfLaw hn) (center (halfLaw hn) (fun x => (halfLaw hn).expect (fun y => softStarPart D x y))) ≤
      rowPrice (fun i j => D j i) (higherCost p) := by
  let E := fun i j => D j i
  let b := rowTrace D (fun S => (halfLaw hn).expect (reversedMean S))
  apply centered_price _ _ (b+rowTrace E (fun S => pairValue p S.card)) _ (higher_nonneg E)
  intro x hx
  rw [marginal_left hn hp3,col_eq_row]
  change |(b+rowTrace E _)-(b+rowTrace E _)|≤_
  rw [add_sub_add_left_eq_sub,row_sub]
  exact row_abs _ _ _ (fun _ hs => star_deviation hn (by omega) w x hx hs)

theorem right_marginal_price (hp3 : p%4=3) (w : WeilBound (ZMod p)) (D : I → I → ℝ) :
    nrm (halfLaw hn) (center (halfLaw hn) (fun y => (halfLaw hn).expect (fun x => softStarPart D x y))) ≤
      rowPrice D (higherCost p) := by
  let b := colTrace D (fun S => (halfLaw hn).expect (starMean S))
  apply centered_price _ _ (rowTrace D (fun S => (-1:ℝ)^S.card*pairValue p S.card)+b) _ (higher_nonneg D)
  intro y hy
  rw [marginal_right hn hp3]
  change |(rowTrace D _+b)-(rowTrace D _+b)|≤_
  rw [add_sub_add_right_eq_sub,row_sub]
  apply row_abs
  intro S hs
  change |(-1:ℝ)^S.card * starMean S y-(-1:ℝ)^S.card*pairValue p S.card| ≤ _
  rw [←mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact star_deviation hn (by omega) w y hy hs

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
