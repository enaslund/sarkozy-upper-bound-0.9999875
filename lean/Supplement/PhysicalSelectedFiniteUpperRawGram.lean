module

public import Supplement.PhysicalSelectedFiniteUpperRawMoments
public import Supplement.PhysicalSelectedJointVarianceExterior

/-! Replace the first-stage background on precisely the finite raw CP4
diagonal sector. Its support count is independent of the moving tail. -/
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

local notation "blocks" => paperAtomMap blockMap
local notation "mods" => crtModuli paperM0 blocks paperTail
local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP
local notation "Fₗ" => blockLift paperM0 blocks paperTail

attribute [local irreducible] sites blockSites middleSites allowedRaw touchingEven rawCost rawPackedEnergy rawChange
set_option linter.constructorNameAsVariable false

theorem rawOrientations_card (L : ℕ) :
    ((touchingEven (sites L)).filter (allowedRaw L)).card ≤ 3^(Fintype.card Blk) := by
  let K := (touchingEven (sites L)).filter (allowedRaw L)
  let r := fun u : ScaleAtom L → Option ChangeType => fun b : Blk => u (blockEmbedding L b)
  have off {u : ScaleAtom L → Option ChangeType} (hu : u∈K) {a : ScaleAtom L} (ha : a∉blockSites L) : u a=none := by
    cases h : u a with
    | none => rfl
    | some e =>
      have prop : allowedRaw L u := (mem_filter.mp hu).2
      have H := (show ∀a e,u a=some e → a∈sites L ∨ (a∈middleSites L ∧ e=.skew) by simpa only [allowedRaw] using prop) a e h
      exact False.elim (ha (H.elim (fun h => sites_subset_blocks L h) (fun h=> Finset.sdiff_subset (show a∈blockSites L \ sites L by simpa only [middleSites] using h.1))))
  have inj : Set.InjOn r K := by
    intro u hu v hv h
    funext a
    by_cases ha : a∈blockSites L
    · obtain ⟨b,_,rfl⟩ := mem_map.mp (show a∈univ.map (blockEmbedding L) by simpa only [blockSites] using ha)
      exact congrFun h b
    · exact (off (u:=u) hu ha).trans (off (u:=v) hv ha).symm
  have card := card_le_card_of_injOn r (t:=univ) (fun _ _=>mem_univ _) inj
  have sz : Fintype.card (Option ChangeType)=3 := by decide
  simpa only [K,card_univ,Fintype.card_fun,sz] using card

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (g : FoldGrams hW A) {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
    (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) d)

local notation "D" => productionData H
local notation "AtomLaw" => TheoremCBlock.AtomMeasure paperM0 blocks paperTail

noncomputable def rawSpectator (L : ℕ) (κ : ScaleAtom L → Option ChangeType) (a : ScaleAtom L) : AtomLaw L a :=
  match κ a with | none => 0 | some e => rawChange H L a e

noncomputable def rawSpectatorPrice (L : ℕ) (κ : ScaleAtom L → Option ChangeType) (a : ScaleAtom L) :=
  mass (rawSpectator U g H L κ a)*((leastSquare (mods L a):ℕ):ℝ)^decay

noncomputable def rawGramPrice (L : ℕ) :=
  (D).GB.Rerr*∑κ∈(touchingEven (sites L)).filter (allowedRaw L),∏a∈markedSites κ,rawSpectatorPrice U g H L κ a

private theorem rawSpectator_data (L : ℕ) (κ : ScaleAtom L → Option ChangeType) (a : ScaleAtom L) :
    IsPositiveRecord (rawSpectator U g H L κ a) ∧ RecordMoment (rawSpectator U g H L κ a) params.densityExponent ∧
      mass (rawSpectator U g H L κ a) ≤ LargeSums.incPrice (D) L a := by
  cases he : κ a with
  | some e =>
    simpa only [rawSpectator,he] using And.intro (rawChange_data U g H L a e).1
      (And.intro (rawChange_data U g H L a e).2 (rawChange_mass_cap U g H L a e))
  | none =>
    have h := (TheoremCBlock.ComparisonData.mass_nonneg_of_nonneg (rawChange_data U g H L a .sym).1.1).trans (rawChange_mass_cap U g H L a .sym)
    simp only [rawSpectator,he]
    exact ⟨Sarkozy.DensityChain.isPositiveRecord_zero,(fun h => (lt_irrefl 0 h).elim),h⟩

theorem rawCost_gram_transfer :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (D).Y (fun L B =>
      |rawCost H L B ((D).GB.N L)-rawCost H L B ((D).GB.N₀ L)| ≤ ((1+scaleU blockScale M₀ Qc stageTau L)*(D).Y L B)*rawGramPrice U g H L+remainder c L B) := by
  obtain ⟨c,hc,ht⟩ := physical_selection_background H
  let n := 3^(Fintype.card Blk)
  refine ⟨(n:ℝ)*c,mul_nonneg (Nat.cast_nonneg _) hc,?_⟩
  filter_upwards [ht] with L hL
  intro C hC hi B hB hY
  let K := (touchingEven (sites L)).filter (allowedRaw L)
  let A := (1+scaleU blockScale M₀ Qc stageTau L)*(D).Y L B
  let P := fun κ => ∏a∈markedSites κ,rawSpectatorPrice U g H L κ a
  have one (κ : ScaleAtom L → Option ChangeType) :
      |rawPackedEnergy H L B ((D).GB.N L) κ-rawPackedEnergy H L B ((D).GB.N₀ L) κ| ≤ (A*(D).GB.Rerr)*P κ+remainder c L B := by
    have facts := rawSpectator_data U g H L κ
    have hp (a) : 0 ≤ rawSpectatorPrice U g H L κ a := mul_nonneg (TheoremCBlock.ComparisonData.mass_nonneg_of_nonneg (facts a).1.1)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have raw := hL C hC hi B hB hY (markedSites κ) (rawSpectator U g H L κ) (rawSpectatorPrice U g H L κ)
      (fun a=>(facts a).1) (fun a=>(facts a).2.2) (fun a=>(facts a).2.1) hp (fun _=>le_rfl)
    have same (bg : ∀a,AtomLaw L a) (a) : (if a∈markedSites κ then rawSpectator U g H L κ a else bg a)=rawEntry H L bg a (κ a) := by
      cases he : κ a <;> simp [markedSites,rawSpectator,rawEntry,he]
    rw [funext (same ((D).GB.N L)),funext (same ((D).GB.N₀ L))] at raw
    have scalar (a p r z : ℝ) : (a*p)*r+z=(a*r)*p+z := by ring
    unfold rawPackedEnergy
    exact raw.trans_eq (scalar A (P κ) (D).GB.Rerr (remainder c L B))
  rw [rawCost_finite,rawCost_finite,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun κ _=>one κ)).trans ?_)
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
  have hr : 0 ≤ remainder c L B := mul_nonneg (mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (density_nonneg _ _)
  have cnt : (K.card:ℝ) ≤ n := by exact_mod_cast rawOrientations_card L
  have h := add_le_add (le_refl ((A*(D).GB.Rerr)*∑κ∈K,P κ)) (mul_le_mul_of_nonneg_right cnt hr)
  refine h.trans_eq ?_
  change (A*(D).GB.Rerr)*(∑κ∈K,P κ)+(n:ℝ)*remainder c L B=A*((D).GB.Rerr*(∑κ∈K,P κ))+remainder ((n:ℝ)*c) L B
  unfold remainder
  ring

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
