module

public import Supplement.PhysicalProductionTermEnergy
public import Sarkozy.DensityChain2.Mixture

/-! The normalized positive correction of the reserved Gram bracket has unit mixed moment on
every physical atom. On a middle block its six summands use only two folded matching laws and
two folded merge laws. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Production

open Finset Sarkozy.BlockFrame Sarkozy.EnvelopeEnergiesPaper Sarkozy.EnvelopeInputs Sarkozy.CancellationSteps Sarkozy.DensityChain2
  Sarkozy.GramBracketPaper Sarkozy.FirstStagePaper Sarkozy.Labellings Sarkozy.BlockSpecPaper
  Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.PartVRecords Sarkozy.TheoremC Sarkozy.Structured

/-- Every reserved record on a middle block has the mixed moment at every density exponent
up to `12/11`. This includes both extra half-diagonals charged to the Gram correction. -/
theorem middle_reserved_moment {ι : Type} [Fintype ι] [DecidableEq ι]
    (pr : ι → ℕ) [∀ k, Fact (pr k).Prime] (h64 : ∀ k, (64:ℝ) ≤ pr k)
    (hne : MiddleNonempty pr) (root : FiniteLaw (ZMod 6 × Fin 2 → PartV.BlockLabel pr))
    (W : MiddleWeights) (I : MiddleInputs) {r : ℝ} (hr : 0 ≤ r) (bmin : ℝ)
    (h : ClassThreeBlock pr) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 12/11) (i : Fin 6) :
    RecordMoment ((middleFrame pr hne root W I hr bmin h).bracketRec i) θ := by
  let F := middleFrame pr hne root W I hr bmin h
  have hp2 (k) : pr k ≠ 2 := fun he => by have := h.mod4 k; omega
  have hE (s : Fin 2) (c : ℝ) : RecordMoment (c • F.diag .S s) θ :=
    recordMoment_smul_law _ (block_matching_one pr hp2 h64 _ hne.E1 s) hθ hθ' c
  have hG (sk : Fin 2 × Fin 3) (c : ℝ) : RecordMoment (c • F.diag .R sk) θ :=
    recordMoment_smul_law _ (block_merge_one pr hp2 h64 _ hne.E1 sk) hθ hθ' c
  fin_cases i
  · exact hE 0 _
  · exact hE 1 _
  · exact hG (0,0) _
  · exact hG (1,1) _
  · exact hE 0 _
  · exact hE 1 _

private theorem spec_reserved_moment {Bk : Type} [Fintype Bk] [DecidableEq Bk]
    {blockOf : PaperJ0 → Bk} (w : Target.Weil) (In : FirstStageInputs blockOf) {b : Bk}
    (S : PaperBlockSpec blockOf b) (hP : specProtects S)
    (hμ : reservedCut.Positive (signedIntegral (S.toAtom w).law.weight))
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 12/11) :
    ∀ i, RecordMoment ((specGram w In S hP hμ).κu i) θ := by
  have h64 := paper_blockPrimes_ge64 (blockOf := blockOf) b
  cases S with
  | upper U => exact fun i => Empty.elim i
  | middleUniform M | middleIndividual M | middleCoherent M =>
    exact middle_reserved_moment _ h64 _ _ _ _ _ _ _ hθ hθ'

private theorem variation_of_recordMoment {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    (K : SlotMeasure X) (hK : IsNonneg K) {θ : ℝ} (hm : RecordMoment K θ)
    (hv : 0 < totalVariation (lawDensity K)) : MixedLpBound (variationLaw _ hv) (72/θ) 1 := by
  have ht : totalVariation (lawDensity K) = mass K := sum_abs_lawDensity_eq_mass K hK
  obtain ⟨μ,hweight,h⟩ := hm (hv.trans_eq ht)
  have he : variationLaw _ hv = μ := by
    apply FiniteLaw.ext
    intro z
    change |lawDensity K z| / totalVariation (lawDensity K) = μ.weight z
    rw [abs_of_nonneg (lawDensity_nonneg_of_isNonneg hK z),ht,hweight]
  rwa [he]

end Sarkozy.RecordInduction.Production

namespace Sarkozy.RecordInduction.Selected.Repair

open Sarkozy.BlockFrame Sarkozy.BlockAnchor Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws
  Sarkozy.CancellationSteps Sarkozy.TheoremC Sarkozy.Structured Sarkozy.BracketEnergy Sarkozy.EnvelopeEnergiesPaper
  Sarkozy.RecordInduction.Production Sarkozy.RecordInduction.BlockClosing

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A} {G : Refinement I.toFamily} {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly G) d)

local notation "D" => productionData H

/-- Each positive reserved record of the actual fixed Gram family has the selected mixed moment. -/
theorem production_reserved_record (L : ℕ) (b : ScaleAtom L) :
    ∀ i, RecordMoment ((productionData H).GB.κu L b i) params.densityExponent := by
  rcases b with (k|b)|j
  · exact fun i => Empty.elim i
  · exact spec_reserved_moment hW firstInputs _ _ _ (by norm_num [params]) (by norm_num [params])
  · exact fun i => Empty.elim i

/-- The *whole* reserved correction on each physical atom has unit mixed moment after
normalization by its variation. -/
theorem production_reserved_moments (L : ℕ) (b : ScaleAtom L)
    (hv : 0 < totalVariation (lawDensity (recLaw D L b))) :
    MixedLpBound (variationLaw _ hv) (72/params.densityExponent) 1 :=
  DensityChain2.hmixR_of_records D L b (fun i => variation_of_recordMoment _ ((productionData H).GB.κu_pos L b i).1
    (production_reserved_record H L b i)) hv

end Sarkozy.RecordInduction.Selected.Repair
