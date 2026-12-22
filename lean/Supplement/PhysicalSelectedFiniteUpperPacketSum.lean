module

public import Supplement.PhysicalSelectedFiniteUpperPacketFactors
import all Supplement.PhysicalSelectedFiniteUpperPacketFactors
import all Supplement.PhysicalSelectedFiniteUpperParityCredit

/-! Complete the sum of the priced physical upper diagonals, at a fixed
middle support and letter pattern, using that the residual coefficient
depends only on the parity of the number of upper skew sites. -/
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

noncomputable def parityRate (w : Target.Weil) {L : ℕ} (n : ℕ) (f : ScaleAtom L → Bool)
    (σ : ScaleAtom L → MeanSupport.Coarse) :=
  63*unframedRate w n f σ-parityCoefficient w n f σ*(∏ a,meanFoldFactor w σ a)

private theorem rate_eq {L : ℕ} (κ : ScaleAtom L → Option ChangeType) (n : ℕ)
    (same : (skewSites κ).card%2=n%2) (f : ScaleAtom L → Bool) (σ : ScaleAtom L → MeanSupport.Coarse) :
    packetResidualRate hW κ f σ=parityRate hW n f σ := by
  have eqn : Even ((skewSites κ).card+MeanSupport.coarseCount f σ .fold) ↔
      Even (n+MeanSupport.coarseCount f σ .fold) := by
    let k := MeanSupport.coarseCount f σ .fold
    change Even ((skewSites κ).card+k) ↔ Even (n+k)
    rw [Nat.even_iff,Nat.even_iff,Nat.add_mod (skewSites κ).card k,Nat.add_mod n k,same]
  unfold packetResidualRate parityRate unframedRate parityCoefficient
  simp only [eqn]

private theorem distribute_price {m q z A Y E : ℝ} (hz : m*q ≤ z) (hm : 0 ≤ m) (hq : 1 ≤ q)
    (ha : 0 ≤ A) (hy : 0 ≤ Y) (he : 0 ≤ E) : m*(A*q*Y+E) ≤ z*(A*Y+E) := by
  have h₀ : m ≤ z := (le_mul_of_one_le_right hm hq).trans hz
  calc
    _ = (m*q)*(A*Y)+m*E := by ring
    _ ≤ z*(A*Y)+z*E := add_le_add (mul_le_mul_of_nonneg_right hz (mul_nonneg ha hy)) (mul_le_mul_of_nonneg_right h₀ he)
    _ = _ := by ring

/-- The common middle price after summing its allowed orientations. -/
noncomputable def middlePacketPrice (w : Target.Weil) {L : ℕ} (n : ℕ) (f : ScaleAtom L → Bool)
    (σ : ScaleAtom L → MeanSupport.Coarse) :=
  parityRate w n f σ*(2:ℝ)^((foldMask σ).card+(matchingMask σ).card)*
    ∏ a∈activeMask f,scalarSiteFactor w σ a

private theorem middlePacketPrice_nonneg (w : Target.Weil) {L : ℕ} (n : ℕ) (f : ScaleAtom L → Bool)
    (σ : ScaleAtom L → MeanSupport.Coarse) : 0 ≤ middlePacketPrice w n f σ := by
  apply mul_nonneg (mul_nonneg (sub_nonneg.mpr (parity_rate_le w n f σ)) (by positivity))
  exact prod_nonneg (fun a _ => mul_nonneg (middle_mass_nonneg w σ a) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

private theorem price_assoc (r k u b z : ℝ) : r*k*(u*b*z)=u*(r*k*b)*z := by ring

/-- A single error constant works for every upper orientation, every
physical middle pattern, and both mean sides at a first failure. -/
theorem packet_residual_priced :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (D).Y (fun L B =>
      ∀ (left : Bool) (κ : ScaleAtom L → Option ChangeType) (n : ℕ) (f : ScaleAtom L → Bool)
        (σ : ScaleAtom L → MeanSupport.Coarse),
      (markedSites κ).Nonempty → markedSites κ ⊆ sites L → (skewSites κ).card%2=n%2 →
      (∀ a,f a=true → a∈middleSites L) → MeanSupport.Fits f σ →
      packetResidual U g H left L B κ f σ ≤ orientationPrice ((D).CL.π L) κ * middlePacketPrice hW n f σ *
        ((1+scaleU blockScale M₀ Qc stageTau L)*(D).Y L B+c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B)) := by
  obtain ⟨c,hc,ht⟩ := packet_residual_upper U g H
  refine ⟨c,hc,?_⟩
  filter_upwards [ht] with L hL
  intro C hC hi B hB hY left κ n f σ hn hu parity hm fit
  have h := hL C hC hi B hB hY left κ f σ hn hu hm (middle_mask hm) fit
  have cardn : ((univ.filter (MeanOrientationFits σ)).card:ℝ)=(2:ℝ)^((foldMask σ).card+(matchingMask σ).card) := by
    exact_mod_cast meanOrientations_card σ
  rw [cardn,rate_eq κ n parity f σ] at h
  have m (a : ScaleAtom L) : 0 ≤ packetSiteMass U g H L κ σ a := by
    cases he : κ a with
    | none => simpa only [packetSiteMass,he] using middle_mass_nonneg hW σ a
    | some e => simp only [packetSiteMass,he,packetMass]; exact sum_nonneg (fun t _ => (D).CL.πt_nonneg L a t e)
  have scale_nonneg : 0 ≤ 1+scaleU blockScale M₀ Qc stageTau L := by linarith only [scaleU_nonneg blockScale M₀ Qc stageTau L]
  have step : (1:ℝ) ≤ ((stepR (mods L) (jointSites κ f) 1:ℕ):ℝ)^decay :=
    Real.one_le_rpow (by exact_mod_cast (leastSquare_pos _)) (by norm_num [decay])
  have price := distribute_price (E := c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B) (packet_step_price U g H L κ f σ hu hm)
    (prod_nonneg fun a _ => m a) step scale_nonneg (Param.counterexample_pos params hC hY).le
    (mul_nonneg (mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (density_nonneg _ B))
  have rate : 0 ≤ parityRate hW n f σ := sub_nonneg.mpr (parity_rate_le hW n f σ)
  have applied := mul_le_mul_of_nonneg_left price (mul_nonneg rate (show (0:ℝ) ≤ 2^((foldMask σ).card+(matchingMask σ).card) by positivity))
  exact (h.trans_eq (mul_assoc _ _ _)).trans (applied.trans_eq (price_assoc _ _ _ _ _))

def skewParity : Bool → ℕ → Prop | false => Even | true => Odd

noncomputable def upperParityCap (odd : Bool) : ℝ :=
  if odd then Real.exp 0.008718625886*Real.sinh 0.002868387576
  else Real.exp 0.008718625886*Real.cosh 0.002868387576-1

private theorem parity_digit {n : ℕ} (odd : Bool) (h : skewParity odd n) : n%2=odd.toNat%2 := by
  cases odd
  · exact Nat.even_iff.mp h
  · exact Nat.odd_iff.mp h

private theorem sum_on_orientations {J : Type} [Fintype J] (s : Finset J) (P : ℕ → Prop)
    (x y : (J → Option ChangeType) → ℝ)
    (h : ∀ κ,(markedSites κ).Nonempty → markedSites κ ⊆ s → P (skewSites κ).card → x κ ≤ y κ) :
    (∑ κ∈orientationsOn s P,x κ) ≤ ∑ κ∈orientationsOn s P,y κ :=
  sum_le_sum fun κ hk => by
    have m := (mem_orientationsOn (s:=s) (κ:=κ) (P:=P)).mp hk
    exact h κ m.1 m.2.1 m.2.2

/-- Sum every record orientation with the specified parity before applying
its published exponential cap. The same bound and density error apply on
either physical mean side. -/
theorem packet_parity_sum (bmor : Target.BMOR) :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (D).Y (fun L B =>
      ∀ (left odd : Bool) (f : ScaleAtom L → Bool) (σ : ScaleAtom L → MeanSupport.Coarse),
      (∀ a,f a=true → a∈middleSites L) → MeanSupport.Fits f σ →
      (∑ κ∈parityOrientations L (skewParity odd),packetResidual U g H left L B κ f σ) ≤
        upperParityCap odd * middlePacketPrice hW odd.toNat f σ *
          ((1+scaleU blockScale M₀ Qc stageTau L)*(D).Y L B+c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B)) := by
  obtain ⟨c,hc,ht⟩ := packet_residual_priced U g H
  refine ⟨c,hc,?_⟩
  filter_upwards [ht] with L hL
  intro C hC hi B hB hY left odd f σ hm fit
  let z := (1+scaleU blockScale M₀ Qc stageTau L)*(D).Y L B+c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B
  have hz : 0 ≤ z := add_nonneg
    (mul_nonneg (add_nonneg zero_le_one (scaleU_nonneg _ _ _ _ _)) (Param.counterexample_pos params hC hY).le)
    (mul_nonneg (mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (density_nonneg _ _))
  have cap : (∑ κ∈parityOrientations L (skewParity odd),orientationPrice ((D).CL.π L) κ) ≤ upperParityCap odd := by
    have caps := priced_orientations H bmor L
    cases odd
    · exact caps.1
    · exact caps.2
  calc
    _ ≤ ∑ κ∈parityOrientations L (skewParity odd),orientationPrice ((D).CL.π L) κ*(middlePacketPrice hW odd.toNat f σ*z) := by
      apply sum_on_orientations (sites L) (skewParity odd)
      intro κ hn hu hp
      exact (hL C hC hi B hB hY left κ odd.toNat f σ hn hu (parity_digit odd hp) hm fit).trans_eq (mul_assoc _ _ _)
    _ = _ := (sum_mul _ _ _).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_right cap (mul_nonneg (middlePacketPrice_nonneg hW _ _ _) hz)).trans_eq (mul_assoc _ _ _).symm

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
