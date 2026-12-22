module

public import Supplement.SelectedUpperRowLayerJointBessel
public import Supplement.SelectedUpperRowLayerJointFrameCoordinates

/-! A single scalar covariance test on distinct field labels suffices for the
weighted uncentered Hoeffding arm energies. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.JointRows.StarOps
open scoped BigOperators
variable {p : ℕ} [Fact p.Prime]

open Classical in
noncomputable def armCoordinate (ν : I→FiniteLaw (ZMod p)) (f : (I→ZMod p)→ℝ) (S : J) (t : ZMod p) : ℝ :=
  if t∈cellUnion ν then (Real.sqrt densityCap*(√(p:ℝ))⁻¹)⁻¹/setWeight S*wStar ν S f t else 0

theorem scaled_ip {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω) (a b : ℝ) (f g : Ω→ℝ) :
    ip μ (fun x=>a*f x) (fun x=>b*g x)=(a*b)*ip μ f g := by
  unfold ip
  rw [←FiniteLaw.expect_const_mul]
  exact μ.expect_congr fun x=>by ring

theorem energy_one (hp : 10^24≤p) (ν : I→FiniteLaw (ZMod p)) (hd : ∀ i t,(ν i).weight t≤densityCap/p)
    (covariance : CovarianceBound ν (30*(√(p:ℝ))⁻¹)) (f : (I→ZMod p)→ℝ) (hf : (blockLaw ν).expect f=0) :
    let μ := FiniteLaw.uniform (ZMod p)
    let u := featU ν densityCap f
    let a := armCoordinate ν f
    (∑i,ip μ (u i) (u i))+(∑s : J,ip μ (a s) (a s)) ≤ ip (blockLaw ν) f f := by
  classical
  intro μ u a
  let r := (√(p:ℝ))⁻¹
  let cu := (Real.sqrt densityCap)⁻¹
  let c := (Real.sqrt densityCap*r)⁻¹
  let cw := fun s : J=>c/setWeight s
  let FU := fun (i : I) (x : I→ZMod p)=>cu*uOp ν i (u i) x
  let FA := fun (s : J) (x : I→ZMod p)=>cw s*wOp ν s (a s) x
  let sect : I ⊕ J→Finset I := Sum.elim (fun i=>{i}) Subtype.val
  have ns (i : I) (s : J) : ({i}:Finset I)≠s.val := by
    intro e
    have h := mem_sets2.mp s.property
    rw [←e,card_singleton] at h
    omega
  have inject : Function.Injective sect := by
    rintro (i|s) (j|t) h
    · exact congrArg Sum.inl (singleton_inj.mp h)
    · exact (ns i t h).elim
    · exact (ns j s h.symm).elim
    · exact congrArg Sum.inr (Subtype.ext h)
  have ex (i : I⊕J) : Star.ExactSupport ν (sect i) (Sum.elim FU FA i) := by
    rcases i with i|s
    · exact exactSupport_const_mul ν (uOp_exactSupport ν i (u i)) _
    · exact exactSupport_const_mul ν (wOp_exactSupport ν s (a s)) _
  have orth (i j : I⊕J) (n : i≠j) := Star.hoeffding_orthogonal ν (fun e=>n (inject e)) (ex i) (ex j)
  let e : I⊕J→ℝ := Sum.elim (fun i=>ip μ (u i) (u i)) (fun s=>ip μ (a s) (a s))
  have sq : Real.sqrt densityCap ^2=densityCap := Real.sq_sqrt (by norm_num [densityCap])
  have pos : 0<Real.sqrt densityCap := Real.sqrt_pos.mpr (by norm_num [densityCap])
  have r0 : 0<r := by dsimp only [r];positivity
  have ws (s : J) : 0<setWeight s := weight_pos (.inl s)
  have ca : cu*cu*densityCap=1 := by dsimp only [cu];field_simp [pos.ne'];rw [sq];norm_num [densityCap]
  have cb (s : J) : cw s*cw s*(densityCap*r^2*setWeight s^2)=1 := by
    dsimp only [cw,c];field_simp [(ws s).ne',r0.ne',pos.ne'];rw [sq];norm_num [densityCap]
  have z (s : J) (v : ZMod p) (h : v∉cellUnion ν) : a s v=0 := by simp [a,armCoordinate,h]
  have norm (i : I⊕J) : ip (blockLaw ν) (Sum.elim FU FA i) (Sum.elim FU FA i)≤e i := by
    rcases i with i|s
    · change ip _ (fun x=>cu*uOp ν i (u i) x) (fun x=>cu*uOp ν i (u i) x)≤_
      rw [scaled_ip]
      have v := mul_le_mul_of_nonneg_left (ip_uOp_self_le ν i (hd i) (u i)) (mul_self_nonneg cu)
      change _ ≤ ip μ (u i) (u i)
      simpa only [←mul_assoc,ca,one_mul] using v
    · change ip _ (fun x=>cw s*wOp ν s (a s) x) (fun x=>cw s*wOp ν s (a s) x)≤_
      rw [scaled_ip]
      have v := mul_le_mul_of_nonneg_left (raw_arm_bound hp ν hd covariance s (a s) (z s)) (mul_self_nonneg (cw s))
      change _ ≤ ip μ (a s) (a s)
      change _≤(cw s*cw s)*(densityCap*r^2*setWeight s^2*ip μ (a s) (a s)) at v
      simpa only [←mul_assoc,cb,one_mul] using v
  have adj (i : I⊕J) : ip (blockLaw ν) (Sum.elim FU FA i) f=e i := by
    rcases i with i|s
    · change ip _ (fun x=>cu*uOp ν i (u i) x) f=ip μ (u i) (u i)
      have h := scaled_ip (blockLaw ν) cu 1 (uOp ν i (u i)) f
      simp only [one_mul,mul_one] at h
      rw [h,ip_uOp_adj ν i _ hf]
      unfold ip
      rw [←FiniteLaw.expect_const_mul]
      exact μ.expect_congr fun t=>by change cu*(u i t*uStar ν i f t)=u i t*(cu*uStar ν i f t);ring
    · change ip _ (fun x=>cw s*wOp ν s (a s) x) f=ip μ (a s) (a s)
      have h := scaled_ip (blockLaw ν) (cw s) 1 (wOp ν s (a s)) f
      simp only [one_mul,mul_one] at h
      rw [h,ip_wOp]
      unfold ip
      rw [←FiniteLaw.expect_const_mul]
      apply μ.expect_congr
      intro t
      by_cases yes : t∈cellUnion ν
      · have t0 : a s t=cw s*wStar ν s f t := ite_eq_left yes
        rw [t0];ring
      · rw [z s t yes];ring
  have ans := bessel (blockLaw ν) (Sum.elim FU FA) f e orth adj norm
  simpa only [Fintype.sum_sum_type,e,Sum.elim_inl,Sum.elim_inr] using ans

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate
