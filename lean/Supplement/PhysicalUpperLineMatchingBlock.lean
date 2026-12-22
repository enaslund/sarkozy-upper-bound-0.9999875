module

public import Supplement.PhysicalUpperLineMatchingPrimePrices

/-! The published CL signed prices on the tensor product of all observed
prime pairs. Non-singleton sectors cost at most five times the square of the
largest prime scale. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.ConstantLine
open Finset Matrix Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.Recentering Sarkozy.Cuts Sarkozy.SpectralC
open Sarkozy.F7Repair Sarkozy.Extraction Sarkozy.SignedGram Sarkozy.IndexSupport Nine.Soft.Stars.Insertion
open Sarkozy.NormBoundsPaper2 (chg chg1 change_le)
variable {ι : Type} [Fintype ι] [DecidableEq ι] (pr : ι → ℕ) [∀ i,Fact (pr i).Prime]
variable (hn : ∀ i,(injLabellings (ZMod (pr i)) G).Nonempty)
variable (he : ∀ i,(injLabellings (ZMod (pr i)) LineConstant.G).Nonempty)
variable (hp : ∀ i,2^47≤pr i) (h3 : ∀ i,pr i%4=3) (w : Target.Weil) (four : ∀ i,FourCycleBound (pr i))
theorem fieldWeil {q : ℕ} [Fact q.Prime] (W : Target.Weil) (hq : 2^47≤q) : WeilBound (ZMod q) :=
  weilBound_of_target W q (by omega)
include he hp w four in
theorem tensor_price (r : ℝ) (r0 : 0≤r) (hr : ∀ i,rp (pr i)≤r) (small : r≤1/1000)
    (skew : Bool) (f g : (∀ i,Y (pr i)) → ℝ) :
    let P := fun i => Nine.Strict.matrixOf (repl (hn i) (hp i) (h3 i) (fieldWeil w (hp i)))
    let O := fun i => Nine.Strict.matrixOf (orig (hn i))
    let m := fun i => (marginal (hn i)).weight
    |chg P O (1/2) (if skew then -(1/2) else 1/2) (if skew then 0 else 1) f g| ≤
      (price skew:ℝ)*r*√(NormBoundsPaper2.ip m f f)*√(NormBoundsPaper2.ip m g g) := by
  intro P O m
  let M i := marginal (hn i)
  let α : ℝ := if skew then -(1/2) else 1/2
  let β : ℝ := if skew then 0 else 1
  let c : ℝ := price skew
  have c0 : 1/2≤c := by cases skew <;> norm_num [c,price]
  have hN i := Nine.Strict.weights_of_marginals _ _ (new_both (hn i) (hp i) (h3 i) (fieldWeil w (hp i)))
  have hO i := Nine.Strict.weights_of_marginals _ _ (old_both (hn i) (he i))
  have cp : IsCoupling m P := ⟨fun i a => (hN i a).1,fun i a => (hN i a).2⟩
  have co : IsCoupling m O := ⟨fun i a => (hO i a).1,fun i a => (hO i a).2⟩
  have tr i {a b : ℝ} (aa : 0≤a) (ab : a≤b) (u v : Y (pr i) → ℝ) :
      a*rp (pr i)*nrm (M i) u*nrm (M i) v ≤ b*r*nrm (M i) u*nrm (M i) v :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul ab (hr i)
      (inv_nonneg.mpr (Real.sqrt_nonneg _)) (aa.trans ab)) (nrm_nonneg ..)) (nrm_nonneg ..)
  have both i : CentredNorm (m i) (P i) (2*r) ∧ CentredNorm (m i) (O i) r := by
    constructor
    · exact matrix_bound _ _ (hN i) (by positivity) (fun u v hu hv =>
        (new_norm (hn i) (hp i) (h3 i) (fieldWeil w (hp i)) u v hu hv).trans (tr i (by norm_num) le_rfl u v))
    · apply matrix_bound _ _ (hO i) r0
      intro u v hu hv
      have H := (old_centered (hn i) (he i) (hp i) (h3 i) (weilBound_of_target w _ (by have := hp i;omega)) (four i) u v hu hv).trans
        (tr i (by norm_num) (by norm_num : (2/25:ℝ)≤1) u v)
      simpa only [one_mul] using H
  have multi : (abs (1/2:ℝ)+abs α)*(2*r)^2+abs β*r^2 ≤ c*r := by
    have v := mul_le_mul_of_nonneg_right small r0
    have u := mul_le_mul_of_nonneg_right c0 r0
    cases skew <;> norm_num [α,β] <;> nlinarith only [v,u,r0]
  have one i (u v : Y (pr i) → ℝ) (hu : ∑ a,m i a*u a=0) (hv : ∑ a,m i a*v a=0) :
      |chg1 (P i) (O i) (1/2) α β u v|≤c*r*√(∑ a,m i a*u a^2)*√(∑ a,m i a*v a^2) := by
    dsimp only [P,O,m]
    rw [chg1,Nine.Strict.matrix_form,Nine.Strict.matrix_form,Nine.Strict.matrix_form,Nine.Strict.nrm_sum,Nine.Strict.nrm_sum]
    exact (change_prime (hn i) (hp i) (h3 i) (fieldWeil w (hp i)) (he i) (four i) u v hu hv skew).trans
      (tr i (by linarith : 0≤c) le_rfl u v)
  exact change_le (m:=m) (fun i => (M i).nonneg) (fun i => (M i).total) cp co
    (fun i a b => (repl (hn i) (hp i) (h3 i) (fieldWeil w (hp i))).nonneg (a,b)) (fun i a b => (orig (hn i)).nonneg (a,b))
    (by cases skew <;> norm_num [α,β] : 1/2+α=β) (by positivity : 0≤2*r) (by linarith : 2*r≤1) r0
    (by linarith : r≤1) (fun i => (both i).1) (fun i => (both i).2)
    (mul_nonneg (by linarith : 0≤c) r0) multi one (fun _ _ => 0) f g

end Sarkozy.RecordInduction.UpperRepair.ConstantLine
