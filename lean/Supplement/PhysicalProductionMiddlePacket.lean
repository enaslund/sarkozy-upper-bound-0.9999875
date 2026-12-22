module

public import Supplement.PhysicalProductionMiddleDiagonals
public import Supplement.PhysicalProductionTailPacket

/-! The selected exact typed-mixture estimate on the physical 72 slots. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Production

open Finset Sarkozy.PartV Sarkozy.TheoremC Sarkozy.DensityMoments Sarkozy.DensityUpgrade

private theorem middle_exact_cost {Q : ℕ} (hQ : 2 ≤ Q) (hL : Real.log Q ≤ 570) :
    exactCoeff blockGateTheta blockGateKappa Q ≤ 4200 := by
  have hQ' : (1:ℝ) < Q := by exact_mod_cast hQ
  have he : (Q:ℝ) ≤ Real.exp 570 := (Real.exp_log (by linarith : 0 < (Q:ℝ))) ▸
    Real.exp_le_exp.mpr hL
  have hk : Real.exp (-(570*(1-blockGateKappa))) < blockGateKappa := by
    rw [Real.exp_neg,← one_div,div_lt_iff₀ (Real.exp_pos _)]
    have h := Real.add_one_le_exp (570*(1-blockGateKappa))
    norm_num [blockGateKappa] at h ⊢
    linarith
  have h := blockGate_ratio_le_exp blockGate_one_lt_theta blockGate_kappa_pos
    blockGate_kappa_lt_one hQ' he hk
  unfold exactCoeff
  apply max_le
  · rw [← mixtureBound_eq] at h
    exact h.trans nonroot_mixture_bound.1.le
  · norm_num [blockGateTheta,blockGateKappa]

/-- Any 72-slot packet with unit mixed 66-moment on all ordinary records and uniform
marginals on the constant records attains the selected density exponent at the physical
block log-size 570 and constant fraction 205 / 10⁶. -/
theorem middle_record_packet {X J : Type} [Fintype X] [Nonempty X] [Fintype J] [DecidableEq J]
    (hQ : 2 ≤ Fintype.card X) (hL : Real.log (Fintype.card X) ≤ 570)
    (bad : Finset J) (c : J → ℝ) (hc : ∀ j, 0 ≤ c j) (htot : 0 < ∑ j, c j)
    (μ : J → FiniteLaw (Slot → X)) (hu : ∀ j ∈ bad, HasUniformMarginals (μ j))
    (hm : ∀ j ∉ bad, MixedLpBound (μ j) 66 1)
    (hfrac : (∑ j ∈ bad, c j)/(∑ j, c j) ≤ 205/1000000) :
    MixedLpBound (weightedCompletion c hc htot μ) (72/blockGateTheta) 1 := by
  let R := 72/blockGateTheta
  let s := blockGateKappa*R
  let cost := exactCoeff blockGateTheta blockGateKappa (Fintype.card X)
  let w := normWeights c hc htot
  let q (j : J) : ℝ := if j ∈ bad then 72 else s
  have hR : s < R := by norm_num [s,R,blockGateKappa,blockGateTheta]
  have h72 : R < 72 := by norm_num [R,blockGateTheta]
  have hs : 66 ≤ s := by norm_num [s,R,blockGateKappa,blockGateTheta]
  have hs0 : 0 < s := by linarith
  have his (j : J) : 0 < q j := by unfold q; split_ifs <;> linarith
  have hlocal (j : J) : MixedLpBound (μ j) (q j) 1 := by
    unfold q
    split_ifs with hj
    · simpa only [card_slot,Nat.cast_ofNat] using mixedLpBound_of_uniform_marginals _ (hu j hj)
    · exact (hm j hj).mono_exponent (by norm_num) (by norm_num) hs
  apply mixedLpBound_typed_mixture w μ q (fun _ => cost) hs0 hR his hlocal
  · have hbad : univ.filter (fun j => R < q j) = bad := by
      ext j
      by_cases hj : j ∈ bad <;> simp [q,hj,h72,not_lt.mpr hR.le]
    have hgood : univ.filter (fun j => q j ≤ s) = badᶜ := by
      ext j
      by_cases hj : j ∈ bad <;> simp [q,hj,not_le.mpr (hR.trans h72)]
    rw [hbad,hgood,← sum_mul]
    have hweight : (∑ j ∈ bad, w.weight j) ≤ 205/1000000 := by
      simpa only [w,normWeights,← sum_div] using hfrac
    have hweight0 : 0 ≤ ∑ j ∈ bad, w.weight j := sum_nonneg fun j _ => w.nonneg j
    have htotal := bad.sum_add_sum_compl w.weight
    rw [w.total] at htotal
    have hcost := mul_le_mul_of_nonneg_left (middle_exact_cost hQ hL) hweight0
    change (∑ j ∈ bad, w.weight j)*cost ≤ _ at hcost
    linarith
  · intro f _ hn j hj
    have hj' : j ∈ bad := by contrapose! hj; simp only [q,ite_eq_right hj]; exact hR.le
    rw [show q j = 72 from ite_eq_left hj',card_slot]
    have he := exact_deficit (d := 72) hs0 hR (by exact h72) (by exact_mod_cast hQ : (1:ℝ) < Fintype.card X) hn
    have he₁ : ((72:ℕ):ℝ)/R = blockGateTheta := by norm_num [R,blockGateTheta]
    have he₂ : s/R = blockGateKappa := by norm_num [s,R,blockGateKappa,blockGateTheta]
    rw [he₁,he₂] at he
    exact he

end Sarkozy.RecordInduction.Production
