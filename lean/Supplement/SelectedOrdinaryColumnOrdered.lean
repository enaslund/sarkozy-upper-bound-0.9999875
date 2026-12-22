module

public import Supplement.SelectedOrdinaryColumnMoments

/-! The twelve last-coordinate strands of one physical column have joint norm at most 48 times the inverse square root of the prime. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Column
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.Labellings
variable {p : ℕ} [Fact p.Prime]

private theorem cross_price {r : ℝ} (r1 : r≤1/10^7) :
    2*(1300*r^2*(12*(33*r))*1024)≤110*r^2 := by
  have e:=mul_le_mul_of_nonneg_right r1 (sq_nonneg r)
  nlinarith only [e,sq_nonneg r]

theorem ordered (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (hW : Target.Weil)
    (hM : Target.MovingRoot) {b : Flat p} (hb : Function.Injective b) (d : Bool×I) :
    nrm (Base.law hp W hb) (fun x=>∑i,strand d b x i) ≤ 48*(√(p:ℝ))⁻¹ := by
  let μ := Base.law hp W hb
  let r := (√(p:ℝ))⁻¹
  let α := fun i : I=>r*√((21/10)*L d i)
  let β := fun i : I=>1300*(L d i)*r^2
  have r0 : 0≤r := by positivity
  have r1 : r≤1/10^7 := Base.rate hp
  have a0 (i : I) : 0≤α i := mul_nonneg r0 (Real.sqrt_nonneg _)
  have b0 (i : I) : 0≤β i := mul_nonneg (mul_nonneg (by norm_num) (L_nonneg d i)) (sq_nonneg r)
  have asq (i : I) : α i^2=r^2*((21/10)*L d i) := by dsimp only [α];rw [mul_pow,Real.sq_sqrt (mul_nonneg (by norm_num) (L_nonneg d i))]
  have H := Sarkozy.SecondOrder.ordered_orthogonality μ.weight μ.nonneg μ.total (fun i x=>strand d b x i)
    (depends d b) α β a0 b0 (fun i x=>by
      rw [asq];simpa only [μ,r,one_div] using (weighted_fibre_moments hp h3 W hW hM hb d x i).1)
    (fun i x=>by simpa only [μ,r,β,one_div] using (weighted_fibre_moments hp h3 W hW hM hb d x i).2)
  have a1 (i : I) : α i≤33*r := by
    have rt : √((21/10)*L d i)≤33 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith only [site d i])
    exact (mul_le_mul_of_nonneg_left rt r0).trans_eq (mul_comm ..)
  have before (i : I) : (∑j∈univ.filter (· < i),α j)≤12*(33*r) := by
    apply (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun j _ _=>a0 j)).trans
    calc (∑j,α j) ≤ ∑_j:I,33*r := sum_le_sum fun j _=>a1 j
         _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  have e : (∑i,β i * ∑j∈univ.filter (· < i),α j)≤1300*r^2*(12*(33*r))*1024 := by
    calc _ ≤ ∑i:I,β i*(12*(33*r)) := sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (before i) (b0 i)
         _ = 1300*r^2*(12*(33*r))*(∑i,L d i) := by
             rw [mul_sum]
             exact sum_congr rfl fun i _=>by dsimp only [β];ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (total_L d) (by positivity)
  have sumA : (∑i,α i^2)≤r^2*((21/10)*1024) := by
    simp_rw [asq,←mul_sum]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (total_L d) (by norm_num)) (sq_nonneg r)
  have C := (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ)≤2)).trans (cross_price r1)
  have eq : nrm μ (fun x=>∑i,strand d b x i)^2=∑x,μ.weight x*(∑i,strand d b x i)^2 := by
    rw [←ip_self_eq];simp only [ip,FiniteLaw.expect];ring_nf
  apply (sq_le_sq₀ (FiveType.nrm_nonneg μ _) (mul_nonneg (by norm_num) r0)).mp
  rw [eq]
  nlinarith only [H,sumA,C,sq_nonneg r]

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Column
