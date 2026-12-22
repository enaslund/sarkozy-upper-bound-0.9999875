module

public import Supplement.SelectedOrdinaryPrincipalOperators

/-! The comparison between the strict law and its independent site laws
tends to one with the prime. This preserves the sharp leading constant. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Principal
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.ExtractionK Sarkozy.JointRows
  Sarkozy.JointRows.StarOps Sarkozy.Labellings Sarkozy.Peyre
variable {p : ℕ} [Fact p.Prime]

theorem strict_norm (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b) (g : Flat p→ℝ) :
    let r := (√(p:ℝ))⁻¹
    nrm (Base.law hp W hb) g≤(1+r)*nrm (blockLaw (Base.sites hp W hb)) g := by
  intro r
  let μ := Base.law hp W hb
  let ν := blockLaw (Base.sites hp W hb)
  let q := prob ν Function.Injective
  have r0 : 0≤r := by positivity
  have r1 : r≤1/10^7 := Base.rate hp
  have r2 : (p:ℝ)⁻¹=r^2 := by dsimp only [r];rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg p)]
  have mass := Cuts.prob_injective_ge (Base.sites hp W hb) (κ:=κ) (fun i t=>by rw [ZMod.card];exact Base.density hp W hb i t)
  rw [show (Fintype.card I).choose 2=66 by decide,ZMod.card] at mass
  norm_num only [Nat.cast_ofNat] at mass
  rw [div_eq_mul_inv,r2] at mass
  change 1-66*((1002001/62500)*r^2)≤q at mass
  have prod := mul_le_mul_of_nonneg_right r1 r0
  have lo : 1-r/2≤q := by nlinarith only [mass,prod,r0]
  have q0 : 0<q := by linarith only [lo,r1]
  have q1 : 1≤(1+r)*q := by
    have m := mul_le_mul_of_nonneg_left lo (show 0≤1+r by positivity)
    nlinarith only [m,prod,r0]
  have eq : μ=Peyre.condLaw ν Function.Injective q0 := by
    apply FiniteLaw.ext;intro x
    rw [show (Peyre.condLaw ν Function.Injective q0).weight x=_ from Coll.strict_product_weight (A b) (Base.positive hp W hb) q0 x]
    change (if x∈S b then ((S b).card:ℝ)⁻¹ else 0)=_
    rw [show S b=Coll.strictSet (A b) from strict ..]
  have wt (x : Flat p) : μ.weight x≤(1+r)*ν.weight x := by
    rw [eq];change ind Function.Injective x*ν.weight x/q≤_
    apply (div_le_iff₀ q0).mpr
    exact (mul_le_mul_of_nonneg_right ((ind_le_one Function.Injective x).trans q1) (ν.nonneg x)).trans_eq (by ring)
  have E := sum_le_sum (s:=univ) fun x _=>mul_le_mul_of_nonneg_right (wt x) (mul_self_nonneg (g x))
  simp only [mul_assoc] at E;rw [←mul_sum] at E
  change ip μ g g ≤ (1+r)*ip ν g g at E
  rw [ip_self_eq,ip_self_eq] at E
  apply (sq_le_sq₀ (FiveType.nrm_nonneg ..) (mul_nonneg (by positivity : 0≤1+r) (FiveType.nrm_nonneg ..))).mp
  have k : 1+r≤(1+r)^2 := by nlinarith only [sq_nonneg r,r0]
  exact (E.trans (mul_le_mul_of_nonneg_right k (sq_nonneg (nrm ν g)))).trans_eq (mul_pow ..).symm

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Principal
