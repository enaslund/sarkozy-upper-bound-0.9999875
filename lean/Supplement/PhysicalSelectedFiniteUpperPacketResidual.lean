module

public import Supplement.PhysicalSelectedFiniteUpperPacketEnergy

/-! Sum the finite-upper coefficients on the same physical energies before
applying the density induction. An orientation fixes the skew count but
retains every upper record label, including the exceptional upper labels. -/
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

noncomputable def packetResidualRate (w : Target.Weil) {L : ℕ} (κ : ScaleAtom L → Option ChangeType)
    (f : ScaleAtom L → Bool) (σ : ScaleAtom L → MeanSupport.Coarse) :=
  63*unframedRate w (skewSites κ).card f σ - parityCoefficient w (skewSites κ).card f σ*(∏ a,meanFoldFactor w σ a)

theorem packetResidualRate_nonneg (w : Target.Weil) {L : ℕ} (κ : ScaleAtom L → Option ChangeType)
    (f : ScaleAtom L → Bool) (σ : ScaleAtom L → MeanSupport.Coarse) :
    0≤packetResidualRate w κ f σ := sub_nonneg.mpr (parity_rate_le w _ f σ)

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (g : FoldGrams hW A) {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
    (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) d)

local notation "D" => productionData H
local notation "blocks" => paperAtomMap blockMap
local notation "mods" => crtModuli paperM0 blocks paperTail
local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP

private theorem mixed_energy_off (left : Bool) (L : ℕ) (B : Finset ℤ) (ω : Choice ((D).CL.T L))
    (σ : ScaleAtom L → MeanSupport.Coarse) (j : ScaleAtom L → Fin 2) (h : ¬MeanOrientationFits σ j) :
    mixedOrientedEnergy U g H left L B ω σ j=0 := by
  classical
  unfold MeanOrientationFits at h
  push Not at h
  obtain ⟨a,hc,hj⟩ := h
  have hz : mixedOrientedRecord U g H left L ω a (σ a) (j a)=0 := by
    rcases hc with he|he <;> simp only [he,mixedOrientedRecord,meanOrientedRecord,reduceCtorEq,ite_true,ite_false,ite_eq_right hj]
  unfold mixedOrientedEnergy
  rw [tensorLaw_eq_zero_of_factor _ a hz]
  rfl

/-- The unframed gross diagonal price for the specified middle pattern
on each concrete upper record word of this orientation, less the actual
mean credit retained on that very word. -/
noncomputable def packetResidual (left : Bool) (L : ℕ) (B : Finset ℤ) (κ : ScaleAtom L → Option ChangeType)
    (f : ScaleAtom L → Bool) (σ : ScaleAtom L → MeanSupport.Coarse) := open Classical in
  ∑ ω∈univ.filter (fun ω : Choice ((D).CL.T L) => orientation ω=κ),
    (63*unframedRate hW ω.skewCount f σ*(∑ j,mixedOrientedEnergy U g H left L B ω σ j) -
      parityFibre U g H left L B ω f σ)

open Classical

attribute [local irreducible] MeanOrientationFits mixedOrientedEnergy packetEnergy unframedRate packetResidualRate

private theorem sum_packet {X Y : Type} [Fintype X] [Fintype Y]
    (p : X → Prop) (v : Y → Prop) [DecidablePred p] [DecidablePred v]
    (x : X → ℝ) (y : X → Y → ℝ) (z : Y → ℝ) (r : ℝ)
    (word : ∀ a,p a → x a = r*∑ b,y a b)
    (off : ∀ a b,¬v b → y a b=0) (fibre : ∀ b,v b → z b=∑ a∈univ.filter p,y a b) :
    (∑ a∈univ.filter p,x a)=r*∑ b∈univ.filter v,z b := by
  rw [sum_congr rfl (fun a ha => word a (mem_filter.mp ha).2),←mul_sum,sum_comm]
  apply congrArg (r * ·)
  rw [sum_filter]
  apply sum_congr rfl
  intro b _
  by_cases h : v b
  · exact (fibre b h).symm.trans (ite_eq_left h).symm
  · rw [ite_eq_right h]
    exact sum_eq_zero (fun a _ => off a b h)

theorem packetResidual_eq (left : Bool) (L : ℕ) (B : Finset ℤ) (κ : ScaleAtom L → Option ChangeType)
    (hu : markedSites κ ⊆ sites L) (f : ScaleAtom L → Bool)
    (middle : ∀ a,f a=true → a∈middleSites L) (hm : MiddleSupport (activeMask f))
    (σ : ScaleAtom L → MeanSupport.Coarse) (fit : MeanSupport.Fits f σ) :
    packetResidual U g H left L B κ f σ =
      packetResidualRate hW κ f σ*∑ j∈univ.filter (MeanOrientationFits σ),packetEnergy U g H left L B κ σ j := by
  classical
  unfold packetResidual
  apply sum_packet (fun ω : Choice ((D).CL.T L) => orientation ω=κ) (MeanOrientationFits σ) _
    (fun ω j => mixedOrientedEnergy U g H left L B ω σ j) _ _
  · intro ω h
    have sk : ω.skewCount=(skewSites κ).card := (orientation_skews ω).symm.trans (congrArg (fun x => (skewSites x).card) h)
    rw [parityFibre,ite_eq_left fit,mixed_oriented_sum U g H left L B ω f hm σ fit,sk,packetResidualRate]
    ring
  · exact fun ω j => mixed_energy_off U g H left L B ω σ j
  · exact fun j h => packetEnergy_eq U g H left L B κ hu f middle σ fit j h

/-- On a fixed physical upper orientation and middle pattern the entire
residual is evaluated at the induction price after subtracting the parity
credit. There is one uniform error constant for every such choice. -/
theorem packet_residual_upper :
    ∃ c : ℝ,0≤c ∧ Param.AtCounterexamples params (D).Y (fun L B =>
      ∀ (left : Bool) (κ : ScaleAtom L → Option ChangeType) (f : ScaleAtom L → Bool)
        (σ : ScaleAtom L → MeanSupport.Coarse),
      (markedSites κ).Nonempty → markedSites κ ⊆ sites L → (∀ a,f a=true → a∈middleSites L) →
      MiddleSupport (activeMask f) → MeanSupport.Fits f σ →
      packetResidual U g H left L B κ f σ ≤
        packetResidualRate hW κ f σ * ((univ.filter (MeanOrientationFits σ)).card:ℝ) *
          (∏ a∈jointSites κ f,packetSiteMass U g H L κ σ a) *
          ((1+scaleU blockScale M₀ Qc stageTau L)*((stepR (mods L) (jointSites κ f) 1:ℕ):ℝ)^decay*(D).Y L B+
            c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B)) := by
  classical
  obtain ⟨c,hc,ht⟩ := packet_energy_upper U g H
  refine ⟨c,hc,?_⟩
  filter_upwards [ht] with L hL
  intro C hC hi B hB hY left κ f σ hn hu middle hm fit
  rw [packetResidual_eq U g H left L B κ hu f middle hm σ fit]
  have bound := sum_le_sum (s:=univ.filter (MeanOrientationFits σ)) fun j hj =>
    (le_abs_self _).trans (hL C hC hi B hB hY left κ f σ j hn hu hm fit (mem_filter.mp hj).2)
  rw [sum_const,nsmul_eq_mul] at bound
  exact (mul_le_mul_of_nonneg_left bound (packetResidualRate_nonneg hW κ f σ)).trans_eq (by ring)

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
