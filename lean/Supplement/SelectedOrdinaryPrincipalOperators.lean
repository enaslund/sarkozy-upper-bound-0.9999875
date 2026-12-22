module

public import Supplement.SelectedOrdinaryPrincipalData

/-! Orthogonality of the centered exact supports, with the three-coordinate
Schur price kept as an explicit function of the prime. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Principal
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.Labellings Sarkozy.JointRows Sarkozy.JointRows.StarOps
variable {p : ℕ} [Fact p.Prime]

theorem orthogonal (ν : I→FiniteLaw (ZMod p)) (D : Finset (Finset I)) (g : Finset I→ZMod p→ℝ) :
    nrm (blockLaw ν) (fun x=>∑T∈D,wOp ν T (g T) x)^2=∑T∈D,nrm (blockLaw ν) (wOp ν T (g T))^2 := by
  simp_rw [←ip_self_eq]
  rw [ip_sum_sum]
  apply sum_sum_diag
  exact fun T _ U _ ne=>Star.hoeffding_orthogonal ν ne (wOp_exactSupport ..) (wOp_exactSupport ..)

theorem high (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)
    {T : Finset I} (high : 2<T.card) (h : ZMod p→ℝ) :
    let ν := Base.sites hp W hb
    let r := (√(p:ℝ))⁻¹
    nrm (blockLaw ν) (wOp ν T h)^2≤(1+κ*(200*r))*r^2*nrm (FiniteLaw.uniform (ZMod p)) h^2 := by
  classical
  intro ν r
  let G (t v : ZMod p) := ∏k∈T,gam (ν k) t v
  let N (t v : ZMod p) := |G t v|
  let c := 1+κ*(200*r)
  have c0 : 0≤c := by dsimp [c,r,κ,OrdinaryLayer.c];positivity
  have nn (t v) : 0≤N t v := abs_nonneg _
  have row (t : ZMod p) : ∑v,N t v≤c := Base.high_rows hp h3 W hb T high t
  have sym (t v : ZMod p) : N t v=N v t := by dsimp only [G,N];simp only [gam_comm _ t v]
  have col (v : ZMod p) : ∑t,N t v≤c := (sum_congr rfl (fun t _=>sym t v)).trans_le (row v)
  let z := fun t v=>h t*h v*G t v
  have point (t v : ZMod p) : |z t v|≤N t v * |h t| * |h v| := by
    simp only [z,N,abs_mul];exact le_of_eq (by ring)
  have q := Star.matrix_norms_schur (R:=univ) (C:=univ) z N (fun t=>|h t|) (fun t=>|h t|) nn point
    c0 c0 (fun t _=>row t) (fun v _=>col v)
  rw [Real.sqrt_mul_self c0] at q
  simp only [Influence.vnorm,sq_abs] at q
  rw [mul_assoc,Real.mul_self_sqrt (sum_nonneg (fun t _=>sq_nonneg (h t)))] at q
  have raw : (∑t,∑v,z t v)≤c*(∑t,h t^2) := (le_abs_self _).trans q
  have pp : (0:ℝ)<p := by exact_mod_cast (Fact.out:p.Prime).pos
  have out := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right raw pp.le) pp.le
  simp_rw [←ip_self_eq]
  rw [wOp_gram]
  simp only [FiniteLaw.expect_uniform,ZMod.card,ip,←pow_two,←Finset.sum_div]
  have r2 : r^2=(p:ℝ)⁻¹ := by dsimp only [r];rw [inv_pow,Real.sq_sqrt pp.le]
  rw [r2]
  exact out.trans_eq (by dsimp only [c];ring)

noncomputable def uncentered (T : Finset I) (h : ZMod p→ℝ) (x : Flat p) : ℝ :=
  (FiniteLaw.uniform (ZMod p)).expect (fun t=>h t*∏i∈T,PaleyGauss.chiR p (t-x i))

theorem absent_ip (ν : I→FiniteLaw (ZMod p)) {T : Finset I} (i : I) (hi : i∈T) (h : Flat p→ℝ)
    (hex : Star.ExactSupport ν T h) (g : Flat p→ℝ) (skip : ∀x t,g (Function.update x i t)=g x) :
    ip (blockLaw ν) h g=0 := by
  unfold ip
  rw [←Star.expect_condMean ν i]
  have eq (x : Flat p) : Star.condMean ν i (fun x=>h x*g x) x=0 := by
    unfold Star.condMean
    simp_rw [skip,←mul_assoc,←sum_mul]
    exact (congrArg (·*g x) (hex.centred i hi x)).trans (zero_mul _)
  rw [show Star.condMean ν i (fun x=>h x*g x)=(fun _=>0) from funext eq,FiniteLaw.expect_const]

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Principal
