module

public import Supplement.PhysicalEnergies
public import Sarkozy.BracketEnergy.FixMean
public import Sarkozy.EnvelopeInputs.LabelBound

/-! Actual fibre densities integrated first against a mixed spectator law and then over the physical query indices. -/
@[expose] public section

namespace Sarkozy.RecordInduction.Production

open Finset Function Sarkozy.Structured Sarkozy.Functional Sarkozy.FourierArithmetic
  Sarkozy.BracketEnergy Sarkozy.EnvelopeInputs Sarkozy.PaperFrame Sarkozy.IndexSupport
  Sarkozy.CancellationSteps Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.BlockAnchor
  Sarkozy.RecordInduction.BlockClosing

variable {J : Type} [Fintype J] [DecidableEq J] (m : J → ℕ) [∀ j, NeZero (m j)]
  (Es : Finset J) (μ : FiniteLaw (Slot → ResidueSpace m))

/-- The conductor product and the joint fibre-density product before the selected labels are integrated. -/
noncomputable def fibrePrice (L : ℕ) (A : Finset ℤ) (d : Slot → SlotDatum) : ℝ :=
  (∏ v, (datumPrice m Es L (d v)) ^ (decay / 72)) *
    μ.expect (fun z => ∏ v, (fibreDensity m Es (z v) (d v).2.1 A (d v).2.2.2 (d v).2.2.1 /
        density (blockScale * L) A) ^ (params.densityExponent / 72))

/-- The square-step price after applying the mixed moment in the selected residue labels. -/
noncomputable def slotMeanPrice (L : ℕ) (A : Finset ℤ) (d : Slot → SlotDatum) : ℝ :=
  mainPrice (paperPrice m Es (fun v => (d v).1) (fun v => (d v).2.2.1) L)
        (paperMeanDensity (FiniteLaw.uniform Unit) A (fun v => (d v).1) (fun v => (d v).2.2.1)
          (fun _ v => (d v).2.2.2) (fun _ v => (d v).2.1)) (fun _ => True)
        decay params.densityExponent (density (blockScale*L) A)

private theorem fibrePrice_le (hm : MixedLpBound μ (72 / params.densityExponent) 1)
    (L : ℕ) (A : Finset ℤ) (d : Slot → SlotDatum) :
    fibrePrice m Es μ L A d ≤
      slotMeanPrice m Es L A d := by
  let α := density (blockScale*L) A
  let f (v : Slot) (x : ResidueSpace m) := fibreDensity m Es x (d v).2.1 A (d v).2.2.2 (d v).2.2.1 / α
  have hf (v x) : 0 ≤ f v x := by unfold f fibreDensity α; positivity [density_nonneg (blockScale*L) A]
  have hmean (v) : (FiniteLaw.uniform (ResidueSpace m)).expect (f v) =
      paperMeanDensity (FiniteLaw.uniform Unit) A (fun v => (d v).1) (fun v => (d v).2.2.1)
        (fun _ v => (d v).2.2.2) (fun _ v => (d v).2.1) v / α := by
    simp only [f,div_eq_mul_inv,FiniteLaw.expect_mul_const,paperMeanDensity,FiniteLaw.expect_const,
      uniform_fibreDensity]
  have hθ : 0 < params.densityExponent := by norm_num [params]
  have h := hm (fun v x => f v x ^ (params.densityExponent / 72))
  simp only [one_mul,lpNorm_rpow_div hθ _ (hf _),hmean] at h
  unfold fibrePrice slotMeanPrice mainPrice
  simp only [filter_true_of_mem fun _ _ => trivial]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans h)
    (prod_nonneg fun v _ => Real.rpow_nonneg (by unfold datumPrice; positivity) _)

local notation "PI" => FiniteLaw.uniform PhysicalQueryIndices
local notation "Depth" => Chamber → QueryDepth paperPr paperH

variable (hc : Pairwise (Nat.Coprime on fun q => paperPr q ^ paperH q))
  (u : Chamber → reservedCut.Half) (hu : Injective u) {L : ℕ} (hL : 1 ≤ L)
  (A : Finset ℤ) (hA : A ⊆ Icc 1 ((blockScale * L : ℕ) : ℤ)) (hα : 0 < density (blockScale*L) A)
  (hcop : ∀ (j : Depth) e, (revealedModulus blockScale paperPr paperH (j e)).Coprime (∏ i ∈ Es, m i))

include hu hL hA hα hcop

omit [Fintype J] [DecidableEq J] [∀ j, NeZero (m j)] in
theorem slotMeanPrice_uniform_depth (j : Depth) :
    (PI).expect (fun ω => slotMeanPrice m Es L A (envSlots hc u L j ω)) ≤
      ((stepR m Es 1 : ℕ) : ℝ) ^ decay * conductorPrice paperPr paperH (decay/36) j := by
  unfold slotMeanPrice
  simp_rw [envMainPrice_eq hc m hL u hu Es A hA hα decay params.densityExponent j _ (hcop j)]
  have hs := env_localDensity_mean_le hc hL A hA hα
    (by norm_num [params] : 0 ≤ 2*params.densityExponent/72)
    (by norm_num [params] : 2*params.densityExponent/72 ≤ 1) j
  rw [FiniteLaw.expect_const_mul,show 2*decay/72 = decay/36 by ring]
  exact mul_le_of_le_one_right (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (conductorPrice_nonneg ..)) hs

/-- Uniform intervals cost the actual six-query conductor moment at the selected density exponent. -/
theorem fibre_price_uniform (hm : MixedLpBound μ (72 / params.densityExponent) 1) :
    physicalQueryLaw.expect (fun j => (PI).expect (fun ω => fibrePrice m Es μ L A (envSlots hc u L j ω))) ≤
      ((stepR m Es 1 : ℕ) : ℝ)^decay * paperRIAt decay ^ Fintype.card Chamber := by
  have h := physicalQueryLaw.expect_mono (fun j => ((PI).expect_mono (fun ω =>
    fibrePrice_le m Es μ hm L A (envSlots hc u L j ω))).trans (slotMeanPrice_uniform_depth m Es hc u hu hL A hA hα hcop j))
  rwa [FiniteLaw.expect_const_mul,physicalUniformMoment] at h

omit [Fintype J] [DecidableEq J] [∀ j, NeZero (m j)] in
theorem slotMeanPrice_fixed_depth (S : Finset Chamber) (t : ZMod blockScale) (j : Depth) :
    (PI).expect (fun ω => slotMeanPrice m Es L A (fixSlots hc u L S t j ω)) ≤
      ((stepR m Es 1 : ℕ) : ℝ) ^ decay * fixedConductorPrice S j := by
  unfold slotMeanPrice
  simp_rw [fixMainPrice_eq hc m hL u hu Es A hA hα decay params.densityExponent S t j _ (hcop j)]
  have hs := fix_localDensity_mean_le hc hL A hα
    (by norm_num [params] : 0 ≤ 2*params.densityExponent/72)
    (by norm_num [params] : 2*params.densityExponent/72 ≤ 1) S t j
  rw [FiniteLaw.expect_const_mul,show 2*decay/72 = decay/36 by ring]
  rw [show 2*params.densityExponent/72 = params.densityExponent/36 by ring] at hs ⊢
  let q := fun e : Chamber => if e ∈ S then queryPrice paperPr paperH (decay/36) (j e) else 1
  let k := fun e : Chamber => if e ∈ S then (blockScale:ℝ)^(params.densityExponent/36) else 1
  have hq : 0 ≤ ∏ e, q e := prod_nonneg fun e _ => by
    dsimp only [q]; split_ifs <;> first | exact queryPrice_nonneg .. | exact zero_le_one
  have h := mul_le_mul_of_nonneg_left hs (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (stepR m Es 1)) decay) hq)
  suffices H : (∏ e, q e) * ∏ e, k e = fixedConductorPrice S j by
    simpa only [mul_assoc,H] using (show _ ≤ (((stepR m Es 1 : ℕ) : ℝ)^decay * ∏ e, q e) * ∏ e, k e from h)
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  dsimp only [q,k,fixedConductorPrice]
  split_ifs <;> simp [mul_comm]

/-- Fixed intervals incur one factor K^(2θ/72) for each enabled query after averaging over all depths and residues. -/
theorem fibre_price_fixed (hm : MixedLpBound μ (72 / params.densityExponent) 1)
    (S : Finset Chamber) (t : ZMod blockScale) :
    physicalQueryLaw.expect (fun j => (PI).expect (fun ω => fibrePrice m Es μ L A (fixSlots hc u L S t j ω))) ≤
      ((stepR m Es 1 : ℕ) : ℝ)^decay * ((blockScale:ℝ)^(params.densityExponent/36)*paperRIAt decay)^S.card := by
  have h := physicalQueryLaw.expect_mono (fun j => ((PI).expect_mono (fun ω =>
    fibrePrice_le m Es μ hm L A (fixSlots hc u L S t j ω))).trans (slotMeanPrice_fixed_depth m Es hc u hu hL A hA hα hcop S t j))
  rwa [FiniteLaw.expect_const_mul,physicalFixedMoment] at h

end Sarkozy.RecordInduction.Production
