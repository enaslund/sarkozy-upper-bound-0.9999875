module

public import Supplement.SelectedOrdinaryMarginalRatios

public import Supplement.SelectedOrdinaryMarginalPrime

/-! The product of the twelve hard column counts and the conditioned exterior law
differ from their common linearized chart by a uniform second-order remainder. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Marginal
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.UpperRecords
  Sarkozy.JointRows Sarkozy.JointRows.StarOps Sarkozy.JointRows.PaleyGauss Sarkozy.Labellings Sarkozy.ExtractionK
variable {p : ℕ} [Fact p.Prime]

private theorem product_dev (u : I→ℝ) {z : ℝ} (z0 : 0≤z) (z1 : z≤1/1000)
    (h : ∀i,|u i-1|≤z) (L : Finset (I)) : |∏i∈L,u i - 1|≤24*z := by
  have H := Star.abs_prod_one_add_sub_one_le L (fun i=>u i-1) (β:=z) (fun i _=>h i)
  simp only [add_sub_cancel] at H
  have d := pow_le_pow_right₀ (by linarith : 1≤1+z) (show L.card≤12 from (card_le_univ _).trans_eq (by decide))
  have t := one_add_pow_le z0 12 (by push_cast;linarith only [z1])
  push_cast at t
  linarith only [H,d,t]

private theorem product_short (u : I→ℝ) {z : ℝ} (z0 : 0≤z) (z1 : z≤1/2000)
    (h : ∀i,|u i-1|≤z) (L : Finset I) : |(∏i∈L,u i)-1| ≤ L.card*((51/50)*z) := by
  induction L using Finset.induction_on with
  | empty => simp
  | @insert j L hj ih =>
    rw [prod_insert hj,card_insert_of_notMem hj,Nat.cast_add_one]
    let P := ∏i∈L,u i
    have rough : |P-1|≤24*z := product_dev u z0 (by linarith only [z1]) h L
    have up : |P|≤51/50 := by
      have e := abs_add_le (P-1) 1
      rw [sub_add_cancel,abs_one] at e
      linarith only [e,rough,z1]
    change |u j*P-1|≤_
    rw [show u j*P-1=(u j-1)*P+(P-1) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul]
    have a := mul_le_mul (h j) up (abs_nonneg _) z0
    change |P-1|≤_ at ih
    linarith only [ih,a]

private theorem linearise (u : I→ℝ) {z : ℝ} (z0 : 0≤z) (z1 : z≤1/2000)
    (h : ∀i,|u i-1|≤z) (L : Finset I) :
    |(∏i∈L,u i)-1-∑i∈L,(u i-1)| ≤ (51/100)*(L.card:ℝ)^2*z^2 := by
  induction L using Finset.induction_on with
  | empty => simp
  | @insert j L hj ih =>
    rw [prod_insert hj,sum_insert hj,card_insert_of_notMem hj,Nat.cast_add_one]
    let P := ∏ i∈L,u i
    let T := ∑ i∈L,(u i-1)
    have eq : u j*P-1-((u j-1)+T)=(P-1-T)+(u j-1)*(P-1) := by ring
    change |u j*P-1-((u j-1)+T)|≤_
    rw [eq]
    apply (abs_add_le ..).trans
    rw [abs_mul]
    have a := mul_le_mul (h j) (product_short u z0 z1 h L) (abs_nonneg _) z0
    change |P-1-T|≤_ at ih
    change _ * |P-1|≤_ at a
    nlinarith only [ih,a,sq_nonneg z]

theorem raw_linear (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b x : Flat p} (hb : Function.Injective b)
    (good : x∈S b) (d : Bool) :
    |kone (Base.law hp W hb) (Coll.rawKer (matrix d)) x-1-∑j,(ratio b x (matrix d) j-1)| ≤ 12*(10:ℝ)^8/p := by
  let A := kone (Base.law hp W hb) (Coll.rawKer (matrix d)) x
  let u := ratio b x (matrix d)
  let r := (√(p:ℝ))⁻¹
  have r0 : 0≤r := by positivity
  have rr : r^2=(p:ℝ)⁻¹ := by rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have r1 : r≤1/10^7 := Base.rate hp
  have pp : 0≤(p:ℝ)⁻¹ := by positivity
  have h : |A-∏j,u j|≤100000/(p:ℝ) := Base.hard_of_degrees hp W hb good (matrix d) (signs d) (degree_cap d) (by cases d <;> decide +kernel)
  have l := linearise u (show 0≤4000*r by positivity) (by linarith only [r1])
    (fun j=>(Base.column_counts_of_degrees hp W hb good (matrix d) (signs d) (degree_cap d) j).2) univ
  rw [card_univ,Fintype.card_fin,Nat.cast_ofNat] at l
  change |A-1-∑j,(u j-1)|≤_
  rw [show A-1-∑j,(u j-1)=(A-∏j,u j)+((∏j,u j)-1-∑j,(u j-1)) by ring]
  apply (abs_add_le ..).trans
  rw [div_eq_mul_inv] at h ⊢
  nlinarith only [h,l,rr,pp]

theorem row_remainder (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b x : Flat p} (hb : Function.Injective b)
    (good : x∈S b) :
    let R := fun d=>kone (Base.law hp W hb) (Coll.rawKer (matrix d)) x
    |R true-R false-delta b x|≤25*(10:ℝ)^8/p := by
  intro R
  let t := fun d j=>ratio b x (matrix d) j-1
  let s := fun d j=>soft b x d j
  let n := fun j=>normalizer b j-1
  have pp : 0≤(p:ℝ)⁻¹ := by positivity
  have e (d : Bool) := raw_linear hp W hb good d
  change ∀d,|R d-1-∑j,t d j|≤12*10^8/(p:ℝ) at e
  have v (j : I) : |(t true j-t false j)-(s true j-s false j)|≤400000/(p:ℝ) := by
    have f := ratio_soft hp W hb good true j
    have g := ratio_soft hp W hb good false j
    have z := abs_sub (ratio b x (matrix true) j-s true j-n j) (ratio b x (matrix false) j-s false j-n j)
    rw [show (ratio b x (matrix true) j-s true j-n j)-(ratio b x (matrix false) j-s false j-n j)=
        (t true j-t false j)-(s true j-s false j) by dsimp only [t];ring] at z
    change |ratio b x (matrix true) j-s true j-n j|≤_ at f
    change |ratio b x (matrix false) j-s false j-n j|≤_ at g
    rw [div_eq_mul_inv] at f g ⊢
    linarith only [z,f,g]
  have vtot : |(∑j,t true j)-(∑j,t false j)-delta b x|≤12*(400000/(p:ℝ)) := by
    change |(∑j,t true j)-(∑j,t false j)-∑j,(s true j-s false j)|≤_
    rw [←sum_sub_distrib,←sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    apply (sum_le_sum (fun j _=>v j)).trans_eq
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  have q := abs_sub (R true-1-∑j,t true j) (R false-1-∑j,t false j)
  have h := abs_add_le ((R true-1-∑j,t true j)-(R false-1-∑j,t false j))
    ((∑j,t true j)-(∑j,t false j)-delta b x)
  rw [show (R true-1-∑j,t true j)-(R false-1-∑j,t false j)+
    ((∑j,t true j)-(∑j,t false j)-delta b x)=R true-R false-delta b x by ring] at h
  have ef := e true
  have ee := e false
  rw [div_eq_mul_inv] at ef ee vtot ⊢
  linarith only [h,q,ef,ee,vtot,pp]

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Marginal
