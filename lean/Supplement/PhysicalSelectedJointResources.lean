module

public import Supplement.PhysicalSelectedJointCompanions
public import Supplement.PhysicalMatchingNorms

/-! Matching and fold coefficients on the joint-allocation interval, §24a. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle

open Finset Sarkozy.SignedComponents Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings
  Sarkozy.BlockSpecPaper Sarkozy.FirstStagePaper Sarkozy.PaperNumbers Sarkozy.ClassData
  Sarkozy.MiddleComparison Sarkozy.MiddleRecords Sarkozy.MiddleRecords.CompletionData
  Sarkozy.CancellationSteps Sarkozy.MainAnchor Sarkozy.PartVRecords Sarkozy.MiddleRefinement

private theorem scale_ratio (i : Fin 33) {b : ℕ} (hXb : pieceStart i ≤ b) :
    let r := 1/√(b:ℝ)
    6 / (r*((b:ℝ)-3)) ≤ 6/(((pieceStart i).sqrt:ℝ)*(1-3/(pieceStart i:ℝ))) := by
  intro r
  let X := pieceStart i
  let s := (X.sqrt:ℝ)
  have hX : (36:ℝ) < (X:ℝ) := BlockAdapter.pieceStart_gt_36 i
  have hb : (X:ℝ) ≤ (b:ℝ) := by exact_mod_cast hXb
  have hX0 : 0 < (X:ℝ) := by linarith
  have hb0 : 0 < (b:ℝ) := by linarith
  have hs0 : 0 < s := Nat.cast_pos.mpr (Nat.sqrt_pos.mpr (by exact_mod_cast (show 0 < (X:ℝ) by linarith)))
  have hs : s ≤ √(b:ℝ) := (Real.le_sqrt hs0.le hb0.le).mpr
    (by dsimp only [s]; exact_mod_cast (Nat.sqrt_le' X).trans hXb)
  have hd : 0 < 1-3/(X:ℝ) := by rw [sub_pos,div_lt_one hX0]; linarith
  have hmon := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤3) hX0 hb
  have he : r*((b:ℝ)-3) = √(b:ℝ)*(1-3/(b:ℝ)) := by
    dsimp only [r]
    field_simp
    nlinarith only [Real.sq_sqrt hb0.le]
  rw [he]
  exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hs0 hd) (mul_le_mul hs
    (sub_le_sub_left hmon _) hd.le (Real.sqrt_nonneg _))

/-- The scale price of the H correction, uniformly from the first middle prime. -/
theorem jointCorrectionScale {b : Blk} {i : Fin 33} (hs : blockSite b = .inl i) :
    6 / ((1/√(blockLeast b:ℝ))*((blockLeast b:ℝ)-3)) ≤ 2*(Sarkozy.MeanCredit2.rhoHq:ℝ) := by
  have hx := siteStart_le_blockLeast b
  rw [hs] at hx
  have hQ : pieceStart 0 ≤ blockLeast b := (pieceStart_ge_Q3 i).trans hx
  refine (scale_ratio 0 hQ).trans_eq ?_
  rw [show pieceStart 0 = 19951586 by decide,show Nat.sqrt 19951586 = 4466 by norm_num]
  norm_num [Sarkozy.MeanCredit2.rhoHq]

/-- The actual β and α. Their common normalizing factor and the exact H correction
are retained. The last bound is the interval used by the multiaffine allocation. -/
theorem jointMatchingRatio {b : Blk} {i : Fin 33} (hs : blockSite b = .inl i) (hne : MiddleNonempty (primes b))
    (root : FiniteLaw (ZMod 6 × Fin 2 → BlockLabel (primes b))) :
    let r := 1/√(blockLeast b:ℝ)
    let D := middleFrame (primes b) hne root (pieceWeights i) (pieceInputs i)
      (by positivity : 0 ≤ r) (firstInputs.bmin b) (classThree_blockPrimes b)
    let α := D.P⁻¹*(D.W.w .D*r^2)
    let β := D.P⁻¹*(D.W.v .D*r^2+D.hCoef)
    0 < α ∧ 0 < β ∧ 2 ≤ β/α ∧ β/α ≤ (ratioR:ℝ) ∧ 1/(ratioR:ℝ) ≤ α/β ∧ α/β ≤ 1/2 := by
  intro r D α β
  have hstart := siteStart_le_blockLeast b
  rw [hs] at hstart
  have hXb : pieceStart i ≤ blockLeast b := hstart
  let bl := (blockLeast b:ℝ)
  have hb : (36:ℝ) < bl := lt_of_lt_of_le (BlockAdapter.pieceStart_gt_36 i) (Nat.cast_le.mpr hXb)
  have hr : 0 < r := one_div_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hp := inv_pos.mpr D.P_pos
  have hw : 0 < D.W.w .D := by
    change 0 < ((record i).wD:ℝ); exact_mod_cast (pieceResourceGates i).1
  have hws : D.W.w .S = D.W.w .D := rfl
  have hden : 0 < r*(bl-3) := mul_pos hr (by linarith)
  have hal : 0 < α := mul_pos hp (mul_pos hw (pow_pos hr _))
  have hβ : β/α = D.W.v .D/D.W.w .D + 6/(r*(bl-3)) := by
    dsimp only [α,β,FrameData.hCoef]
    change D.P⁻¹*(D.W.v .D*r^2+2*D.W.w .S*r*(3/(bl-3)))/
      (D.P⁻¹*(D.W.w .D*r^2)) = _
    rw [hws,mul_div_mul_left _ _ hp.ne']
    field_simp [hr.ne',hw.ne',(show bl-3≠0 by linarith)]
    ring
  have hlo : 2 ≤ D.W.v .D/D.W.w .D := by
    have h := (Rat.cast_le (K:=ℝ)).mpr (pieceResourceGates i).2.1
    push_cast at h; exact h
  have hhi : D.W.v .D/D.W.w .D + 6/(((pieceStart i).sqrt:ℝ)*(1-3/(pieceStart i:ℝ))) ≤ (ratioR:ℝ) := by
    have h := (Rat.cast_le (K:=ℝ)).mpr (pieceResourceGates i).2.2.1
    push_cast at h; exact h
  have hlow : 2 ≤ β/α := hβ ▸ hlo.trans (le_add_of_nonneg_right (div_nonneg (by norm_num) hden.le))
  have hupp : β/α ≤ (ratioR:ℝ) := hβ ▸ (add_le_add_right (scale_ratio i hXb) _).trans hhi
  have hpos : 0 < β := by have := (le_div_iff₀ hal).mp hlow; linarith
  refine ⟨hal,hpos,hlow,hupp,?_,?_⟩
  · rw [one_div,←inv_div]
    exact inv_anti₀ (div_pos hpos hal) hupp
  · rw [one_div,←inv_div]
    exact inv_anti₀ (by norm_num) hlow

/-- Each matching change at its actual symmetric-plus-skew price funds α. -/
theorem jointMatchingPrice {b : Blk} (i : Fin 33) (hne : MiddleNonempty (primes b))
    (root : FiniteLaw (ZMod 6 × Fin 2 → BlockLabel (primes b))) (C : FoldComponents (primes b) hne) (j : Fin 2) :
    let r := 1/√(blockLeast b:ℝ)
    let κ := prices i
    let D := middleFrame (primes b) hne root (pieceWeights i) (pieceInputs i)
      (by positivity : 0 ≤ r) (firstInputs.bmin b) (classThree_blockPrimes b)
    let R := (ofFoldM (primes b) (classThree_blockPrimes b) hne root (pieceWeights i) (pieceInputs i)
      (by positivity : 0 ≤ r) (firstInputs.bmin b) C MainFinal2.tPaper MainFinal2.tPaper_nonneg
      MainFinal2.tPaper_le_one (firstInputs.bmin b) κ.sF κ.aF κ.ℓ κ.sE κ.aE).toReplacements
    D.P⁻¹*(D.W.w .D*r^2) ≤ matchPrice D R j := by
  intro r κ D R
  have hws : D.W.w .S = D.W.w .D := rfl
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have ha : (1:ℝ) ≤ κ.aE := by
    have h := (Rat.cast_le (K:=ℝ)).mpr (pieceResourceGates i).2.2.2.2.2
    push_cast at h; exact h
  let t : Chg := .inr (.inl j)
  have hn : κ.aE*r ≤ R.N t .skew := le_max_right _ _
  have hs : r ≤ R.N t .skew := (one_mul r ▸ mul_le_mul_of_nonneg_right ha hr).trans hn
  have hpi : R.piT (.inl t) .skew = D.P⁻¹*(D.W.w .D*r)*R.N t .skew := by
    change D.P⁻¹*(D.W.w .S*r^1)*R.N t .skew = _
    rw [hws,pow_one]
  calc _ = D.P⁻¹*(D.W.w .D*r)*r := by ring
       _ ≤ R.piT (.inl t) .skew := hpi ▸ mul_le_mul_of_nonneg_left hs
         (mul_nonneg (inv_nonneg.mpr D.P_pos.le) (mul_nonneg (D.W.w_nonneg _) hr))
       _ ≤ _ := le_add_of_nonneg_left (R.piT_nonneg (.inl t) .sym)

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
