module

public import Supplement.PhysicalSelectedFiniteUpperMiddleExcessFraction
public import Supplement.PhysicalComparisonNorms
import all Supplement.PhysicalSelectedFiniteUpperMiddleExcessFraction

/-! The four physical middle skew arms account for at least seven eighths
of the complete skew comparison mass, uniformly in the root law. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper.MiddleExcess

open Finset Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production Sarkozy.Structured Sarkozy.Comparison
  Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.Variance
  Sarkozy.FirstStagePaper Sarkozy.TheoremCBlock Sarkozy.PartVRecords Sarkozy.Labellings Sarkozy.MiddleRecords
  Sarkozy.SignedComponents Sarkozy.MiddleComparison Sarkozy.MiddleRefinement ChosenMiddle
open Classical
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024
set_option maxRecDepth 16384
set_option maxHeartbeats 700000

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    {D : FrameData X} {acc : X → X → Prop} {E : Type} {Q : Queries E}

/-- The complete skew price includes every changed and deleted tag. -/
theorem sum_skew_le (R : Replacements D acc Q) (rmax : D.r ≤ 1/4000)
    (hS : D.W.w .S=D.W.w .D) (hR : D.W.w .R ≤ 5*D.W.w .D) (hC : D.W.w .C ≤ 20*D.W.w .D)
    (hF : ∀j,R.N (.inl j) .skew ≤ 1.276*D.r)
    (hE : ∀j,R.N (.inr (.inl j)) .skew ≤ 1.001*D.r)
    (hG : (∑j,R.N (.inr (.inr (.inl j))) .skew) ≤ 7*D.r)
    (hc : ∀k,R.N (.inr (.inr (.inr k))) .skew ≤ 2*D.r) :
    (∑t,R.piT t .skew) ≤ 32/7*armMass D := by
  let a := armMass D
  let z := D.P⁻¹*(D.W.w .D*D.r)
  have r0 := D.r_nonneg
  have zp : 0≤z := mul_nonneg (inv_nonneg.mpr D.P_pos.le) (mul_nonneg (D.W.w_nonneg _) r0)
  have ap : 0≤a := mul_nonneg (inv_nonneg.mpr D.P_pos.le) (mul_nonneg (D.W.w_nonneg _) (sq_nonneg _))
  have eq : z*D.r=a := by dsimp only [a,z,armMass];ring
  have f (j : Fin 2) : R.piT (.inl (.inl j)) .skew≤1.276*a := by
    change D.P⁻¹*(D.W.w .D*D.r^1)*R.N (.inl j) .skew≤_
    rw [pow_one,←eq]
    exact (mul_le_mul_of_nonneg_left (hF j) zp).trans_eq (by ring)
  have e (j : Fin 2) : R.piT (.inl (.inr (.inl j))) .skew≤1.001*a := by
    change D.P⁻¹*(D.W.w .S*D.r^1)*R.N (.inr (.inl j)) .skew≤_
    rw [hS,pow_one,←eq]
    exact (mul_le_mul_of_nonneg_left (hE j) zp).trans_eq (by ring)
  have gprice : D.P⁻¹*(D.W.w .R*D.r^2) ≤ 5*a :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hR (sq_nonneg _)) (inv_nonneg.mpr D.P_pos.le)).trans_eq (by dsimp only [a,armMass];ring)
  have g : (∑j : PType.Pat .R,R.piT (.inl (.inr (.inr (.inl j)))) .skew) ≤ 5*a*(7/4000) := by
    change (∑j,D.P⁻¹*(D.W.w .R*D.r^2)*R.N (.inr (.inr (.inl j))) .skew)≤_
    rw [←mul_sum]
    exact mul_le_mul gprice (hG.trans (by linarith only [rmax])) (sum_nonneg fun j _=>R.N_nonneg _ _) (by positivity)
  have cw := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC (sq_nonneg D.r)) (inv_nonneg.mpr D.P_pos.le)
  have cprice : D.P⁻¹*(D.W.w .C*D.r^3) ≤ 20*a*(1/4000) := by
    calc _ = (D.P⁻¹*(D.W.w .C*D.r^2))*D.r := by ring
         _ ≤ (20*a)*D.r := mul_le_mul_of_nonneg_right (cw.trans_eq (by dsimp only [a,armMass];ring)) r0
         _ ≤ _ := mul_le_mul_of_nonneg_left rmax (by positivity)
  have c (k : PType.Pat .C) : R.piT (.inl (.inr (.inr (.inr k)))) .skew ≤ 20*a*(1/4000)*(2/4000) := by
    change D.P⁻¹*(D.W.w .C*D.r^3)*R.N (.inr (.inr (.inr k))) .skew≤_
    exact mul_le_mul cprice ((hc k).trans (by linarith only [rmax])) (R.N_nonneg _ _) (by positivity)
  have f' := sum_le_sum (s:=univ) (fun j _=>f j)
  have e' := sum_le_sum (s:=univ) (fun j _=>e j)
  have c' := sum_le_sum (s:=univ) (fun k _=>c k)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at f' e' c'
  have deleted (t : Del) : R.piT (.inr t) .skew=0 := rfl
  simp only [Fintype.sum_sum_type,deleted,sum_const_zero,add_zero]
  linarith only [f',e',g,c',ap]

private theorem rational_gates : ∀i : Fin 33,
    let w := CompletionData.record i
    w.wR ≤ 5*w.wD ∧ w.wC ≤ 20*w.wD ∧
      value (ChosenMiddle.rows i).foldLead ≤ 1.274 ∧ value (ChosenMiddle.rows i).foldRem ≤ 5 ∧
      value (ChosenMiddle.rows i).matchSkew ≤ 1.001 := by decide +kernel

theorem frame_skew_cap {b : Blk} (i : Fin 33) (hs : blockSite b=.inl i)
    (hne : MiddleNonempty (primes b)) (ρ : FiniteLaw (ZMod 6 × Fin 2 → PartV.BlockLabel (primes b)))
    (W : MiddleWeights) (I : MiddleInputs) {r : ℝ} (hr : 0≤r)
    (hw : W=pieceWeights i) (hI : I=pieceInputs i) (hrb : r=1/√(blockLeast b:ℝ))
    (C : FoldComponents (primes b) hne) :
    let κ := prices i
    let R := (ofFoldM (primes b) (classThree_blockPrimes b) hne ρ W I hr (firstInputs.bmin b)
      C MainFinal2.tPaper MainFinal2.tPaper_nonneg MainFinal2.tPaper_le_one
      (firstInputs.bmin b) κ.sF κ.aF κ.ℓ κ.sE κ.aE).toReplacements
    FoldSizes R.N r κ → (∑t,R.piT t .skew) ≤ 32/7*(matchingResources b i hne).1 := by
  subst W I r
  intro κ R fold
  let r := 1/√(blockLeast b:ℝ)
  have floor : (4000:ℝ)^2 ≤ (blockLeast b:ℝ) := by
    exact_mod_cast (le_trans (by decide : 4000^2 ≤ 2^24) (two_pow_24_le_blockLeast b))
  obtain ⟨rp,rm,_,cc⟩ := constant_controls floor (rfl : r=1/√(blockLeast b:ℝ))
  have start := siteStart_le_blockLeast b
  rw [hs] at start
  have nonfold := selected_nonfold i start hne ρ (pieceWeights i) (pieceInputs i) rp.le rfl C
  obtain ⟨wR,wC,hL,hA,hM⟩ := rational_gates i
  have lead : κ.ℓ≤1.274 := by
    change (value (ChosenMiddle.rows i).foldLead:ℝ)≤1.274
    have h := (Rat.cast_le (K:=ℝ)).mpr hL
    norm_num at h ⊢
    exact h
  have rem : κ.aF≤5 := by
    change (value (ChosenMiddle.rows i).foldRem:ℝ)≤5
    exact_mod_cast hA
  have matchSkew : κ.aE≤1.001 := by
    change (value (ChosenMiddle.rows i).matchSkew:ℝ)≤1.001
    have h := (Rat.cast_le (K:=ℝ)).mpr hM
    norm_num at h ⊢
    exact h
  apply sum_skew_le R rm rfl
  · change ((CompletionData.record i).wR:ℝ)≤5*((CompletionData.record i).wD:ℝ)
    exact_mod_cast wR
  · change ((CompletionData.record i).wC:ℝ)≤20*((CompletionData.record i).wD:ℝ)
    exact_mod_cast wC
  · intro j
    apply (fold.2 j).trans
    change κ.ℓ*r+κ.aF*r^2≤1.276*r
    have l := mul_le_mul_of_nonneg_right lead rp.le
    have v := mul_le_mul_of_nonneg_right rem (sq_nonneg r)
    have v' := mul_le_mul_of_nonneg_right rm rp.le
    nlinarith only [l,v,v',rp.le]
  · intro j
    exact (nonfold.2.1 j).trans (mul_le_mul_of_nonneg_right matchSkew rp.le)
  · have bound := nonfold.2.2.1
    have m := sum_six (f:=fun j=>R.N (.inr (.inr (.inl j))) .skew) (m:=aG (blockLeast b:ℝ)) (c:=gammaG (blockLeast b:ℝ)) bound.skew_mirror bound.skew_first
    have coeff := merge_skew_coeff (by norm_num : (4:ℝ)≤4000^2) floor rm
    have gcap : gA (1/((4000:ℝ)^2)) (1/4000)≤7 := by norm_num [gA]
    exact m.trans (coeff.trans (mul_le_mul_of_nonneg_right gcap rp.le))
  · exact fun k=>(nonfold.2.2.2.2 k).trans cc

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper.MiddleExcess
