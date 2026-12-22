module

public import Supplement.PhysicalSelectedFiniteUpperPacketSum

/-! On a nonempty upper support, sum the residual prices over both parities
and every middle pattern. The subtraction uses the physical mean on the
same word before any price is assigned to its upper support. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper

open Filter Finset Sarkozy.Allocation Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.TheoremC Sarkozy.BlockSpecPaper
  Sarkozy.FirstStagePaper Sarkozy.MainAnchor Sarkozy.BlockAnchor Sarkozy.CancellationSteps Sarkozy.MainTarget
  Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.BlockFrame Sarkozy.PartVRecords Sarkozy.Functional
  Sarkozy.TheoremCBlock Sarkozy.BracketEnergy Sarkozy.MiddleRefinement Sarkozy.DensityChain2 Sarkozy.DensityChain
  Sarkozy.IndexSupport Sarkozy.FourierArithmetic Sarkozy.EnvelopeInputs Sarkozy.RecordInduction.BlockClosing
  Sarkozy.RecordInduction.Production Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityFibre Sarkozy.Structured ChosenMiddle

set_option maxRecDepth 16384
set_option linter.constructorNameAsVariable false
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024

open Classical

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (g : FoldGrams hW A) {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
    (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) d)

local notation "D" => productionData H
local notation "blocks" => paperAtomMap blockMap
local notation "mods" => crtModuli paperM0 blocks paperTail

local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP

private theorem sum_words (L : ℕ) (P : ℕ → Prop)
    (F : Choice ((D).CL.T L) → ℝ) :
    (∑ κ∈parityOrientations L P,∑ ω∈univ.filter (fun ω : Choice ((D).CL.T L) => orientation ω=κ),F ω)=
      ∑ ω∈(words H L).filter (fun ω => P ω.skewCount),F ω := by
  rw [sum_fiberwise_eq_sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext ω
  simp only [words,parityOrientations,mem_orientationsOn,mem_filter,mem_univ,true_and,mem_erase,
    and_true,orientation_support,orientation_skews,Choice.support_nonempty_iff]
  tauto

private theorem parity_union {J : Type} (s : Finset J) (k : J → ℕ) (F : J → ℝ) :
    (∑ a∈s.filter (fun a => skewParity false (k a)),F a)+
    (∑ a∈s.filter (fun a => skewParity true (k a)),F a) = ∑ a∈s,F a := by
  have he (a : J) : skewParity false (k a) ↔ ¬skewParity true (k a) := Nat.not_odd_iff_even.symm
  simp_rw [he]
  rw [add_comm,sum_filter_add_sum_filter_not]

noncomputable def grossDiagonal (left : Bool) (L : ℕ) (B : Finset ℤ) :=
  ∑ ω∈words H L,∑ f∈masks (middleSites L),∑ σ∈compatibleMeanChoices f,
    unframedRate hW ω.skewCount f σ * ∑ j,mixedOrientedEnergy U g H left L B ω σ j

private theorem sum_fit {J : Type} [Fintype J] (P : J → Prop) (F : J → ℝ)
    (off : ∀ j,¬P j → F j=0) : (∑ j∈univ.filter P,F j)=∑ j,F j := by
  rw [sum_filter]
  exact sum_congr rfl fun j _ => by split <;> rename_i h <;> first | rfl | exact (off j h).symm

private theorem credit_fit (left : Bool) (L : ℕ) (B : Finset ℤ) (ω : Choice ((D).CL.T L))
    (f : ScaleAtom L → Bool) :
    (∑ σ∈compatibleMeanChoices f,parityFibre U g H left L B ω f σ)=∑ σ,parityFibre U g H left L B ω f σ := by
  exact sum_fit (MeanSupport.Fits f) _ (fun σ h => by rw [parityFibre,ite_eq_right h])

private theorem gross_minus_credit (left : Bool) (L : ℕ) (B : Finset ℤ) :
    63*grossDiagonal U g H left L B-parityCredit U g H left L B=
      ∑ f∈masks (middleSites L),∑ σ∈compatibleMeanChoices f,
        ((∑ κ∈parityOrientations L (skewParity false),packetResidual U g H left L B κ f σ)+
         (∑ κ∈parityOrientations L (skewParity true),packetResidual U g H left L B κ f σ)) := by
  simp only [packetResidual,sum_words,parity_union]
  unfold grossDiagonal parityCredit
  simp_rw [←credit_fit U g H left L B,mul_sum,←mul_assoc]
  rw [←sum_sub_distrib]
  simp_rw [←sum_sub_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  rw [sum_comm]

private theorem fit_guard (L : ℕ) (f : ScaleAtom L → Bool) :
    ∀ σ∈compatibleMeanChoices f,MeanSupport.Fits f σ := by
  simp only [compatibleMeanChoices,mem_filter,mem_univ,true_and]
  exact fun _ h => h

private theorem mask_guard (L : ℕ) :
    ∀ f∈masks (middleSites L),∀ a,f a=true → a∈middleSites L := by
  simp only [masks,mem_filter,mem_univ,true_and]
  exact fun _ h => h

private theorem sum_filtered_pairs {J K : Type} (S : Finset J) (Q : J → Finset K) (P : J → Prop)
    (R : J → K → Prop) (mask : ∀ f∈S,P f) (fit : ∀ f s,s∈Q f → R f s)
    (xa xb ya yb : J → K → ℝ) (z : ℝ)
    (ha : ∀ f s,P f → R f s → xa f s ≤ ya f s*z)
    (hb : ∀ f s,P f → R f s → xb f s ≤ yb f s*z) :
    (∑ f∈S,∑ s∈Q f,(xa f s+xb f s)) ≤ (∑ f∈S,∑ s∈Q f,(ya f s+yb f s))*z := by
  simp only [sum_mul,add_mul]
  exact sum_le_sum fun f hf => sum_le_sum fun s hs => add_le_add (ha f s (mask f hf) (fit f s hs)) (hb f s (mask f hf) (fit f s hs))

/-- The two physical upper parity caps multiply their respective middle
series. This finite inequality includes all middle supports, including
the empty one, and the original mean subtraction on the same side. -/
theorem gross_minus_credit_le (bmor : Target.BMOR) :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (D).Y (fun L B =>
      ∀ left : Bool,63*grossDiagonal U g H left L B-parityCredit U g H left L B ≤
        (∑ f∈masks (middleSites L),∑ σ∈compatibleMeanChoices f,
          (upperParityCap false*middlePacketPrice hW 0 f σ+upperParityCap true*middlePacketPrice hW 1 f σ)) *
          ((1+scaleU blockScale M₀ Qc stageTau L)*(D).Y L B+c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B)) := by
  obtain ⟨c,hc,ht⟩ := packet_parity_sum U g H bmor
  refine ⟨c,hc,?_⟩
  filter_upwards [ht] with L hL
  intro C hC hi B hB hY left
  rw [gross_minus_credit]
  apply sum_filtered_pairs (masks (middleSites L)) (fun f => compatibleMeanChoices f) _ _ (mask_guard L) (fit_guard L)
  · exact fun f σ hm fit => hL C hC hi B hB hY left false f σ hm fit
  · exact fun f σ hm fit => hL C hC hi B hB hY left true f σ hm fit

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
