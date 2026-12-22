module

public import Supplement.PhysicalProductionMiddleGate
public import Supplement.PhysicalMatchingNorms

/-! The combined weight of the constant diagonals in the selected middle comparison.
The denominator retains the actual six skew merge prices and all eight symmetric
nonconstant deletions. Any further nonconstant records may be included at their true mass. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Production

open Finset Sarkozy.BlockFrame Sarkozy.PartV Sarkozy.PartVRecords Sarkozy.RecordExpansion
  Sarkozy.TheoremC Sarkozy.MiddleComparison Sarkozy.MiddleRecords Sarkozy.DensityMoments
  Sarkozy.FirstStagePaper Sarkozy.Labellings Sarkozy.CancellationSteps

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    {D : FrameData X} {acc : X → X → Prop} {E : Type} {Q : Queries E}

/-- The actual combined price of both changed constants and both deleted constants. -/
noncomputable def middleBadMass (R : Replacements D acc Q) : ℝ :=
  ∑ k : PType.Pat .C, (R.piT (.inl (.inr (.inr (.inr k)))) .sym +
    R.piT (.inl (.inr (.inr (.inr k)))) .skew + R.piT (.inr (.inr (.inl k))) .sym)

/-- A common nonconstant part of the CP4 and both CP6 packets. -/
noncomputable def middleBaseMass (R : Replacements D acc Q) : ℝ :=
  (∑ j : PType.Pat .R, (R.piT (.inl (.inr (.inr (.inl j)))) .skew + R.piT (.inr (.inl j)) .sym)) +
    ∑ j : Fin 2, R.piT (.inr (.inr (.inr j))) .sym

private theorem merge_skew_lower {b : ℝ} (hb : 4 ≤ b) :
    1/Real.sqrt b ≤ aG b ∧ 1/Real.sqrt b ≤ gammaG b := by
  have h0 : 0 < b := by linarith
  have hs := Real.sqrt_pos.2 h0
  have hr : 0 ≤ 1/Real.sqrt b := by positivity
  have h2 : 0 < 1-2/b := by rw [sub_pos,div_lt_one h0]; linarith
  have h3 : 0 < 1-3/b := by rw [sub_pos,div_lt_one h0]; linarith
  have hden : (1-2/b)*(1-3/b) ≤ 1 := by
    apply (mul_le_mul (show 1-2/b ≤ 1 by linarith [show 0 ≤ 2/b by positivity])
      (show 1-3/b ≤ 1 by linarith [show 0 ≤ 3/b by positivity]) h3.le zero_le_one).trans_eq
    ring
  constructor
  · rw [aG,le_div_iff₀ (mul_pos h2 h3)]
    apply le_trans (mul_le_mul_of_nonneg_left hden hr)
    apply mul_le_mul_of_nonneg_left _ hr
    have h6 : 6 / b ≤ 4 := (div_le_iff₀ h0).2 (by linarith)
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) hr) (by linarith))
  · rw [gammaG,div_le_div_iff₀ hs (by linarith)]
    nlinarith [Real.sq_sqrt h0.le]

private theorem middle_bad_le (R : Replacements D acc Q) {b : ℝ} (hb : 4 ≤ b)
    (hr : D.r = 1/Real.sqrt b)
    (hs : ∀ k, R.N (.inr (.inr (.inr k))) .sym ≤ D.r^2/(1-1/b)^2)
    (ha : ∀ k, R.N (.inr (.inr (.inr k))) .skew ≤ D.r/(1-1/b)) :
    middleBadMass R ≤ D.P⁻¹*D.r^3 *
      (2*D.W.v .C*D.r + 2*D.W.w .C*(D.r/(1-D.r^2))^2 + 2*D.W.w .C*(D.r/(1-D.r^2))) := by
  have hr2 : D.r^2 = 1/b := by rw [hr,div_pow,one_pow,Real.sq_sqrt (by linarith)]
  have hpi := Replacements.P_inv_nonneg (D := D)
  have hc : 0 ≤ D.P⁻¹ * (D.W.w .C * D.r^3) :=
    mul_nonneg hpi (mul_nonneg (D.W.w_nonneg _) (pow_nonneg D.r_nonneg _))
  have hd : 0 ≤ D.P⁻¹ * (D.W.v .C * D.r^4) :=
    mul_nonneg hpi (mul_nonneg (D.W.v_nonneg _) (pow_nonneg D.r_nonneg _))
  unfold middleBadMass
  simp only [Replacements.piT,chgCoef,chgPat,delCoef,midCoeff,PType.deg,abs_of_nonneg hd]
  calc _ ≤ ∑ _ : PType.Pat .C, (D.P⁻¹ * (D.W.w .C * D.r^3)*(D.r^2/(1-1/b)^2) +
          D.P⁻¹ * (D.W.w .C * D.r^3)*(D.r/(1-1/b)) + D.P⁻¹ * (D.W.v .C * D.r^4)) := by
            apply sum_le_sum
            intro k _
            exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hs k) hc)
              (mul_le_mul_of_nonneg_left (ha k) hc)) le_rfl
    _ = _ := by
      rw [sum_const,card_univ,PType.card_pat,nsmul_eq_mul]
      norm_num only [PType.mult,Nat.cast_ofNat]
      rw [← hr2,div_pow]
      ring

private theorem middle_base_le (R : Replacements D acc Q)
    (hf : 0 ≤ D.I.f₁+D.I.h₁) (hm : ∀ j, D.r ≤ R.N (.inr (.inr (.inl j))) .skew) :
    D.P⁻¹*D.r^3*(6*D.W.v .R + 2*D.W.v .D*(D.I.f₁+D.I.h₁) + 6*D.W.w .R) ≤
      middleBaseMass R := by
  have hpi := Replacements.P_inv_nonneg (D := D)
  have hc : 0 ≤ D.P⁻¹*(D.W.w .R*D.r^2) :=
    mul_nonneg hpi (mul_nonneg (D.W.w_nonneg _) (pow_nonneg D.r_nonneg _))
  have hd : 0 ≤ D.P⁻¹*(D.W.v .R*D.r^3) :=
    mul_nonneg hpi (mul_nonneg (D.W.v_nonneg _) (pow_nonneg D.r_nonneg _))
  have hG : 0 ≤ D.P⁻¹*((D.I.f₁+D.I.h₁)*D.r*(D.W.v .D*D.r^2)) :=
    mul_nonneg hpi (mul_nonneg (mul_nonneg hf D.r_nonneg) (mul_nonneg (D.W.v_nonneg _) (pow_nonneg D.r_nonneg _)))
  have hcard : (Fintype.card (PType.Pat .R) : ℝ) = 6 := by rw [PType.card_pat]; norm_num [PType.mult]
  unfold middleBaseMass
  simp only [Replacements.piT,chgCoef,chgPat,delCoef,midCoeff,PType.deg,abs_of_nonneg hd,abs_of_nonneg hG]
  calc _ = (∑ _ : PType.Pat .R, (D.P⁻¹*(D.W.w .R*D.r^2)*D.r + D.P⁻¹*(D.W.v .R*D.r^3))) +
      ∑ _ : Fin 2, D.P⁻¹*((D.I.f₁+D.I.h₁)*D.r*(D.W.v .D*D.r^2)) := by
        simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,Nat.cast_ofNat,hcard]
        ring
    _ ≤ _ := by
        exact add_le_add (sum_le_sum fun j _ => add_le_add (mul_le_mul_of_nonneg_left (hm j) hc) le_rfl) le_rfl

/-- The rational gate and completion table encode exactly the same weights and the same
lower endpoint on all physical pieces. -/
private theorem packet_weights : ∀ i : Fin 33,
    let P := packetPiece i
    let R := CompletionData.record i
    P.X = pieceStart i ∧ P.wR = R.wR ∧ P.wC = R.wC ∧ P.vD = R.vD ∧
      P.vR = R.vR ∧ P.vC = R.vC ∧ P.f = R.f₁ ∧ P.h = R.h₁ := by
  decide +kernel

open Sarkozy.RecordInduction.Selected Sarkozy.RecordInduction.Selected.Repair Sarkozy.SignedComponents Sarkozy.BlockSpecPaper
  Sarkozy.PartVLaws Sarkozy.MainAnchor

/-- For the selected replacement prices on every physical middle piece, constant diagonals
have combined fraction at most 205 parts per million. The free nonnegative summand permits
the other nonconstant records of either envelope to be included at their actual prices. -/
theorem physical_middle_bad_fraction {b : Blk} (i : Fin 33) (hb : pieceStart i ≤ blockLeast b)
    (hne : MiddleNonempty (primes b)) (root : FiniteLaw (ZMod 6 × Fin 2 → PartV.BlockLabel (primes b)))
    (C : FoldComponents (primes b) hne) {extra : ℝ} (hx : 0 ≤ extra) :
    let r := 1/Real.sqrt (blockLeast b:ℝ)
    let κ := ChosenMiddle.prices i
    let R := (ofFoldM (primes b) (classThree_blockPrimes b) hne root (pieceWeights i) (pieceInputs i)
      (by positivity : 0 ≤ r) (firstInputs.bmin b) C MainFinal2.tPaper MainFinal2.tPaper_nonneg
      MainFinal2.tPaper_le_one (firstInputs.bmin b) κ.sF κ.aF κ.ℓ κ.sE κ.aE).toReplacements
    middleBadMass R / (middleBaseMass R + extra + middleBadMass R) ≤ 205/1000000 := by
  intro r κ R
  let bl := (blockLeast b:ℝ)
  let F := middleFrame (primes b) hne root (pieceWeights i) (pieceInputs i)
    (by positivity : 0 ≤ r) (firstInputs.bmin b) (classThree_blockPrimes b)
  let scale := F.P⁻¹*r^3
  obtain ⟨hX,hwR,hwC,hvD,hvR,hvC,hf,hh⟩ := packet_weights i
  have h4 : (4:ℝ) ≤ bl := by
    change (4:ℝ) ≤ (blockLeast b:ℝ)
    exact Nat.cast_le.mpr (le_trans (by decide : 4 ≤ 2^24) (two_pow_24_le_blockLeast b))
  have hb0 : 0 < bl := by linarith
  have hr0 : 0 < r := one_div_pos.mpr (Real.sqrt_pos.2 hb0)
  have hs : 0 < scale := mul_pos (inv_pos.mpr F.P_pos) (pow_pos hr0 _)
  have hN := ChosenMiddle.selected_nonfold i hb hne root (pieceWeights i) (pieceInputs i)
    hr0.le rfl C
  have hbad := middle_bad_le R h4 rfl hN.2.2.2.1 hN.2.2.2.2
  have hmerge := merge_skew_lower h4
  have hbase := middle_base_le R (add_nonneg (pieceInputs_nonneg i).2.2.1 (pieceInputs_nonneg i).2.2.2.2.1)
    (fun j => by
      have hpay : boundN r bl κ.sF κ.aF κ.ℓ κ.sE κ.aE (.inr (.inr (.inl j))) .skew ≤
          R.N (.inr (.inr (.inl j))) .skew := le_max_right _ _
      apply le_trans _ hpay
      simp only [boundN]
      split_ifs <;> first | exact hmerge.2 | exact hmerge.1)
  have hbc : (middleCombinedBad (packetPiece i) r) =
      2*(pieceWeights i).v .C*r + 2*(pieceWeights i).w .C*(r/(1-r^2))^2 +
        2*(pieceWeights i).w .C*(r/(1-r^2)) := by
    simp only [middleCombinedBad,PieceData.A,Rat.cast_mul,Rat.cast_ofNat,hwC,hvC]
    rfl
  have hgc : (middleCombinedGood (packetPiece i):ℝ) =
      6*(pieceWeights i).v .R + 2*(pieceWeights i).v .D*((pieceInputs i).f₁+(pieceInputs i).h₁) +
        6*(pieceWeights i).w .R := by
    simp only [middleCombinedGood,PieceData.c,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,hwR,hvD,hvR,hf,hh]
    rfl
  have hbad₀ : 0 ≤ middleBadMass R := sum_nonneg fun k _ =>
    add_nonneg (add_nonneg (R.piT_nonneg _ _) (R.piT_nonneg _ _)) (R.piT_nonneg _ _)
  have hg : (middleCombinedGood (packetPiece i):ℝ) ≤ (middleBaseMass R + extra)/scale := by
    rw [le_div_iff₀ hs,hgc,mul_comm]
    exact hbase.trans (le_add_of_nonneg_right hx)
  have hbad' : middleBadMass R / scale ≤ middleCombinedBad (packetPiece i) r := by
    rw [div_le_iff₀ hs,hbc,mul_comm]
    exact hbad
  have hp : ((packetPiece i).X:ℝ) ≤ bl := by rw [hX]; exact Nat.cast_le.mpr hb
  have h := middle_combined_fraction i hp (div_nonneg hbad₀ hs.le) hg hbad'
  rwa [← add_div,div_div_div_cancel_right₀ hs.ne'] at h

end Sarkozy.RecordInduction.Production
