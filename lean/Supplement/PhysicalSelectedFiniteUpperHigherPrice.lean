module

public import Supplement.PhysicalSelectedFiniteUpperHigherPhysical
public import Supplement.PhysicalSelectedFiniteUpperHigherSlotSum
import all Supplement.PhysicalSelectedJointPublishedPrice
import all Supplement.PhysicalSelectedFiniteUpperPublishedPrice

/-! Price every raw word with two or more matching markings. The even
markings start at degree two, the odd markings at degree three. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper

open Filter Finset Function Sarkozy.BlockFrame Sarkozy.MainAnchor Sarkozy.BlockAnchor Sarkozy.MainTarget
  Sarkozy.CancellationSteps Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.TheoremC Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.Functional Sarkozy.Comparison Sarkozy.RecordExpansion
  Sarkozy.RecordInduction.Production Sarkozy.Variance Sarkozy.FirstStagePaper Sarkozy.MiddleRefinement
  Sarkozy.EnvelopeEnergiesPaper Sarkozy.EnvelopeInputs Sarkozy.TheoremCBlock
  Sarkozy.BracketEnergy Sarkozy.Structured Sarkozy.DensityChain2 Sarkozy.FourierArithmetic ChosenMiddle
open Sarkozy.MiddleComparison Sarkozy.DensityChain Sarkozy.PaperFrame Sarkozy.RecordExpansion.Choice Sarkozy.IndexSupport
open Classical

set_option synthInstance.maxSize 1024
set_option maxRecDepth 16384
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1000000

local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP

set_option linter.constructorNameAsVariable false

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (g : FoldGrams hW A)
  (H : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
    (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) LedgerInputs.publishedChannels)

local notation "D" => productionData H
local notation "blocks" => paperAtomMap blockMap
local notation "mods" => crtModuli paperM0 blocks paperTail

open PublishedMiddlePrice

private theorem middle_site_sum {L : ℕ} (p : ScaleAtom L → ℝ) (t : Blk → ℝ)
    (hn : ∀ b,0 ≤ t b) (eqn : ∀ b,p (blockEmbedding L b)=t b) :
    (∑a∈middleSites L,p a) ≤ ∑ b,t b := by
  let f := fun a => if a∈middleSites L then p a else 0
  have sub : middleSites L ⊆ blockSites L := sdiff_subset
  have same : (∑a∈middleSites L,p a)=∑a∈blockSites L,f a := by
    simp only [f,←sum_filter]
    exact congrArg (fun q => ∑a∈q,p a) (by ext a; simp only [mem_filter]; exact ⟨fun h => ⟨sub h,h⟩,And.right⟩)
  rw [same,blockSites,sum_map]
  apply sum_le_sum
  intro b _
  by_cases h : blockEmbedding L b∈middleSites L
  · simpa only [f,ite_eq_left h] using (eqn b).le
  · simpa only [f,ite_eq_right h] using hn b

private theorem assigned_resources (w : Target.Weil) (anchor : StagePrice.AnchorCharges) (L : ℕ) :
    (∑a∈middleSites L,armAt w a) ≤ (x:ℝ) ∧ (∑a∈middleSites L,invariantAt w a) ≤ (v:ℝ) ∧
      (∑a∈middleSites L,genericAt w a) ≤ (PublishedMiddlePrice.g:ℝ) := by
  obtain ⟨x₁,v₁,g₁⟩ := verified_charges w anchor
  simp only [physicalMiddleTotals] at x₁ v₁ g₁
  exact ⟨(middle_site_sum _ _ (fun b => (charge_positive w b).1) (fun _ => rfl)).trans x₁,
    (middle_site_sum _ _ (fun b => (charge_positive w b).2.1) (fun _ => rfl)).trans v₁,
    (middle_site_sum _ _ (fun b => (charge_positive w b).2.2) (fun _ => rfl)).trans g₁⟩

private theorem upper_degree_price (bmor : Target.BMOR) (L n : ℕ) :
    (∑κ∈orientationsOn (sites L) (fun k => Even (k+n)),orientationPrice ((D).CL.π L) κ) ≤
      if Even n then 0.00876145957973412 else 0.00289369013707264 := by
  have q := priced_orientations H bmor L
  by_cases he : Even n
  · simp only [Nat.even_add,he,iff_true,ite_true]
    exact q.1.trans ((parityCap_le_published false).trans capsUpper.1)
  · simp only [Nat.even_add,he,iff_false,Nat.not_even_iff_odd,ite_false]
    exact q.2.trans ((parityCap_le_published true).trans capsUpper.2)

private theorem marked_cap {b a c p q B A C P Q e o : ℝ}
    (bz : 0≤B) (az : 0≤a) (cz : 0≤c) (pz : 0≤p) (qz : 0≤q) (ez : 0≤e) (oz : 0≤o)
    (hb : b≤B) (ha : a≤A) (hc : c≤C) (hp : p≤P) (hq : q≤Q) :
    b*(a*(p*e+q*o)+c*(p*o+q*e)) ≤ B*(A*(P*e+Q*o)+C*(P*o+Q*e)) := by
  have mix {t u : ℝ} (ht : 0≤t) (hu : 0≤u) :
      p*t+q*u ≤ P*t+Q*u :=
    add_le_add (mul_le_mul_of_nonneg_right hp ht) (mul_le_mul_of_nonneg_right hq hu)
  have nonneg {t u : ℝ} (ht : 0≤t) (hu : 0≤u) : 0≤p*t+q*u :=
    add_nonneg (mul_nonneg pz ht) (mul_nonneg qz hu)
  exact mul_le_mul hb (add_le_add (mul_le_mul ha (mix ez oz) (nonneg ez oz) (az.trans ha))
    (mul_le_mul hc (mix oz ez) (nonneg oz ez) (cz.trans hc)))
    (add_nonneg (mul_nonneg az (nonneg ez oz)) (mul_nonneg cz (nonneg oz ez))) bz

/-- The full coefficient of the uncredited raw subseries, in comparison
units before the factor 63. All 310 upper bands enter both parity sums. -/
theorem higherRawPrice_le (bmor : Target.BMOR) (anchor : StagePrice.AnchorCharges) (L : ℕ) :
    higherRawPrice U g H L ≤ 0.002676380920 := by
  have hn := site_charges_nonneg hW (L:=L)
  obtain ⟨hx,hv,hg⟩ := assigned_resources hW anchor L
  have co := higher_slots_sum (sites L) (middleSites L) (armAt hW) (invariantAt hW) (genericAt hW)
    (orientationPrice ((D).CL.π L)) (fun a => (hn a).1) (fun a => (hn a).2.1) (fun a => (hn a).2.2) _ _
    (upper_degree_price U g H bmor L)
  have actual := (higherRawPrice_le_slots U g H L).trans co
  have pv := (Sarkozy.DensityChain.prod_one_add_le_exp (middleSites L) (invariantAt hW)
    (fun a _ => (hn a).2.1)).trans (Real.exp_le_exp.mpr hv)
  have pg := (Sarkozy.DensityChain.prod_one_add_le_exp (middleSites L) (genericAt hW)
    (fun a _ => (hn a).2.2)).trans (Real.exp_le_exp.mpr hg)
  have nonneg : 0 ≤ ∏a∈middleSites L,(1+genericAt hW a) :=
    prod_nonneg fun a _ => add_nonneg zero_le_one (hn a).2.2
  have bg := mul_le_mul pv pg nonneg (Real.exp_pos _).le
  rw [←Real.exp_add] at bg
  have cap : Real.exp ((v:ℝ)+(PublishedMiddlePrice.g:ℝ)) ≤ (upperExp:ℝ) := by simpa only [u,Rat.cast_add] using upper_exp
  obtain ⟨e,o,em,om⟩ := subset_parity_caps (middleSites L) (armAt hW) (fun a => (hn a).1) hx
  have ce := e.trans fixedHypUpper.1
  have so := o.trans fixedHypUpper.2
  have ec := em.trans (sub_le_sub_right fixedHypUpper.1 1)
  have oc := om.trans (sub_le_sub_right fixedHypUpper.2 (x:ℝ))
  have pos (odd) : 0 ≤ higherSubsetPrice (middleSites L) odd (armAt hW) :=
    sum_nonneg fun _ _ => prod_nonneg fun a _ => (hn a).1
  have ep (odd) : 0 ≤ armSubsetPrice (middleSites L) odd (armAt hW) :=
    sum_nonneg fun _ _ => prod_nonneg fun a _ => (hn a).1
  apply actual.trans
  unfold markedParityCost
  calc
    _ ≤ (upperExp:ℝ)*(1.094802154022619*((1.094802154022619-1)*0.00876145957973412+
              (0.445636350012616-(x:ℝ))*0.00289369013707264)+
            0.445636350012616*((1.094802154022619-1)*0.00289369013707264+
              (0.445636350012616-(x:ℝ))*0.00876145957973412)) := by
      exact marked_cap (by norm_num [upperExp]) (ep false) (ep true) (pos false) (pos true)
        (by norm_num) (by norm_num) (bg.trans cap) ce so ec oc
    _ ≤ _ := by norm_num [upperExp,x]

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
