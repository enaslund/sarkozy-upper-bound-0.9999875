module

public import Supplement.SelectedOrdinaryMarginalMoments
public import Sarkozy.SecondOrder.OrderedOrthogonality

public import Supplement.SelectedOrdinaryMarginalPrime

/-! The late-pivot decomposition recovers the square root of the sum of all twelve exact variances. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Marginal
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.Labellings
variable {p : ℕ} [Fact p.Prime]

private theorem q_nonneg (i : I) : 0≤(1000071/1000000)*(squarePrice i:ℝ) :=
  mul_nonneg (by norm_num) (by rw [←square_mass];exact sum_nonneg fun _ _=>sq_nonneg _)

private theorem q_total : (∑i:I,((1000071/1000000)*(squarePrice i:ℝ)))=(1000071/1000000)*26712 := by
  rw [←mul_sum,←Int.cast_sum,total_pivots]
  norm_num

private theorem cross_price {r : ℝ} (_r0 : 0≤r) (r1 : r≤1/10^12) :
    2*(12*(5000000*r^2*(12*(164*r))))≤(1/4)*r^2 := by
  have a := mul_le_mul_of_nonneg_right r1 (sq_nonneg r)
  nlinarith only [a]

theorem ordered (hp : floor≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (hW : Target.Weil)
    (hM : Target.MovingRoot) {b : Flat p} (hb : Function.Injective b) :
    nrm (Base.law (floor_low hp) W hb) (fun x=>∑i,strand b x i) ≤ (163445/1000)*(√(p:ℝ))⁻¹ := by
  let μ := Base.law (floor_low hp) W hb
  let r := (√(p:ℝ))⁻¹
  let q := fun i : I=>(1000071/1000000)*(squarePrice i:ℝ)
  let α := fun i : I=>r*√(q i)
  let β := fun _ : I=>5000000*r^2
  have r0 : 0≤r := by positivity
  have r1 : r≤1/10^12 := floor_rate hp
  have a0 (i : I) : 0≤α i := mul_nonneg r0 (Real.sqrt_nonneg _)
  have b0 (i : I) : 0≤β i := by dsimp only [β]; positivity
  have asq (i : I) : α i^2=r^2*q i := by dsimp only [α];rw [mul_pow,Real.sq_sqrt (q_nonneg i)]
  have H := Sarkozy.SecondOrder.ordered_orthogonality μ.weight μ.nonneg μ.total
    (fun i x=>strand b x i) (strand_dep b) α β a0 b0 (fun i x=>by
      rw [asq];simpa only [μ,r,q,β,one_div] using (weighted_fibre_moments hp h3 W hW hM hb x i).1)
    (fun i x=>by simpa only [μ,r,q,β,one_div] using (weighted_fibre_moments hp h3 W hW hM hb x i).2)
  have a1 (i : I) : α i≤164*r := by
    have b : (squarePrice i:ℝ)≤(26712:ℝ) := (Int.cast_le (R:=ℝ)).mpr (square_le i)
    have s : √(q i)≤164 := (Real.sqrt_le_left (by norm_num)).mpr (by dsimp only [q];linarith only [b])
    exact (mul_le_mul_of_nonneg_left s r0).trans_eq (mul_comm ..)
  have before (i : I) : (∑j∈univ.filter (· < i),α j)≤12*(164*r) := by
    apply (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun j _ _=>a0 j)).trans
    calc (∑j,α j) ≤ ∑_j:I,164*r := sum_le_sum fun j _=>a1 j
         _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  have e : (∑i, β i * ∑j∈univ.filter (· < i),α j)≤12*(5000000*r^2*(12*(164*r))) := by
    calc _ ≤ ∑i:I,β i*(12*(164*r)) := sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (before i) (b0 i)
         _ = _ := by simp only [β,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  have sumA : (∑i,α i^2)=r^2*((1000071/1000000)*26712) := by simp_rw [asq]; rw [←mul_sum];exact congrArg (r^2*·) q_total
  rw [sumA] at H
  have C := (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ)≤2)).trans (cross_price r0 r1)
  have eq : nrm μ (fun x=>∑i,strand b x i)^2=∑x,μ.weight x*(∑i,strand b x i)^2 := by
    rw [←ip_self_eq];simp only [ip,FiniteLaw.expect];ring_nf
  apply (sq_le_sq₀ (FiveType.nrm_nonneg μ _) (mul_nonneg (by norm_num) r0)).mp
  rw [eq]
  nlinarith only [H,C,sq_nonneg r]

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Marginal
