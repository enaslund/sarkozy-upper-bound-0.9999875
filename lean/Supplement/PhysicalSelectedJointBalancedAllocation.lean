module

public import Supplement.PhysicalSelectedJointOrientationPairs
public import Supplement.PhysicalSelectedJointExteriorAllocation

/-! An evaluated parity-class charge on the two genuinely selected words.
The price uses one raw matching monomial and one spectral coefficient. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production Sarkozy.Structured Sarkozy.Comparison
  Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.OpsVariance Sarkozy.Variance
  Sarkozy.FirstStagePaper Sarkozy.TheoremCBlock Sarkozy.PartVRecords ChosenMiddle

set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
attribute [local irreducible] matchingParityKey matchingParityGroup matchingKeys

private theorem sum_at_pair {T : Type} [DecidableEq T] {W : Finset T} {l r : T} (he : W={l,r}) (hd : l≠r) (f : T → ℝ) :
    (∑ t∈W,f t)=f l+f r := by rw [he,sum_pair hd]

private theorem pair_weights {T : Type} [DecidableEq T] {W : Finset T} {side : T → Bool} {raw cap spectral : T → ℝ}
    (P : MatchingClassPair W side raw cap spectral) {f : T → ℝ} (h : f P.left=f P.right) (b : Bool) :
    matchingClassWeight W side f b=f P.left := by
  rw [matchingClassWeight,sum_at_pair P.group P.distinct,P.left_side,P.right_side]
  cases b <;> simp [h]

private theorem exterior_pair_price {T : Type} [DecidableEq T] {W : Finset T} {side : T → Bool} {raw cap spectral : T → ℝ}
    (P : MatchingClassPair W side raw cap spectral) (base debt guard : T → ℝ) (hB : base P.left=base P.right)
    (hD : debt P.left=debt P.right) (carry A exterior : ℝ) :
    matchingClassExteriorPrice W side spectral raw base debt guard carry A exterior =
    min (guard P.left+guard P.right) (2*base P.left-max 0 (spectral P.left*carry+raw P.left*exterior-2*debt P.left)) := by
  dsimp only [matchingClassExteriorPrice]
  simp only [pair_weights P P.spectral_eq,pair_weights P P.raw_eq,min_self,sub_self,abs_zero,zero_mul,sub_zero]
  simp only [sum_at_pair P.group P.distinct,←hB,←hD]
  ring_nf

private theorem standard_pair_price {T : Type} [DecidableEq T] {W : Finset T} {side : T → Bool} {raw cap spectral : T → ℝ}
    (P : MatchingClassPair W side raw cap spectral) (base debt guard : T → ℝ) (hB : base P.left=base P.right)
    (hD : debt P.left=debt P.right) (carry A : ℝ) :
    matchingClassPrice W side spectral base debt guard carry A =
    min (guard P.left+guard P.right) (2*base P.left-max 0 (spectral P.left*carry-2*debt P.left)) := by
  dsimp only [matchingClassPrice]
  simp only [pair_weights P P.spectral_eq,sub_self,abs_zero,zero_mul,sub_zero]
  simp only [sum_at_pair P.group P.distinct,←hB,←hD]
  ring_nf

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) {G : Refinement (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily}
  {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (I := (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily)
    (prefixOnly (I := U.toPrefix (hMR := hMR) (hFour := hFour) prices) G) d)

/-- The two-word price for every realized parity/support class. The signed
charge of the two native words remains available. The exterior contribution
is paid exactly once at symmetric singleton supports. -/
theorem physical_balanced_matching_price (L : ℕ) (B : Finset ℤ) (k : MatchingParityKey L) (hk : k∈matchingKeys U H L) :
    ∃ l r,matchingParityGroup U H L k={l,r} ∧ matchingWordLeft U H L l=true ∧ matchingWordLeft U H L r=false ∧
      rawWordPrice U H L l=rawWordPrice U H L r ∧ wordCreditWeight U H L l=wordCreditWeight U H L r ∧
      singletonExteriorGroupPrice U H L B k=min (oldFreeEntry U H L B l+oldFreeEntry U H L B r)
        (2*wordBasePrice U H L B l-max 0 (wordCreditWeight U H L l*matchingPairCarry U H L B k.1+
          (if k.1.card=1 then rawWordPrice U H L l*singletonExteriorCarry U H L B k.1 else 0)-2*wordCreditDebt U H L B l)) := by
  classical
  obtain ⟨P⟩ := physical_matching_class_pair U H L k hk
  let l := P.left
  let r := P.right
  have he (ω) (h : ω∈matchingParityGroup U H L k) : Choice.support ω=k.1 := by
    unfold matchingParityGroup at h
    rw [mem_filter] at h
    have hm : matchingParityKey U H L ω=k := h.2
    simpa only [matchingParityKey] using congrArg (fun u : MatchingParityKey L => u.1) hm
  have supp : Choice.support l=Choice.support r :=
    (he l (P.group ▸ mem_insert_self _ _)).trans (he r (P.group ▸ mem_insert_of_mem (mem_singleton_self _))).symm
  have eqCost : wordCostScale U H L B l=wordCostScale U H L B r := by
    unfold wordCostScale
    rw [monomial_π_eq (D:=productionData H) L l,monomial_π_eq (D:=productionData H) L r,selProd,selProd,supp,P.raw_eq]
  have eqBase : wordBasePrice U H L B l=wordBasePrice U H L B r := congrArg (·*(productionData H).B) eqCost
  have eqDebt : wordCreditDebt U H L B l=wordCreditDebt U H L B r := by
    unfold wordCreditDebt
    rw [eqCost,P.cap_eq]
  refine ⟨l,r,P.group,P.left_side,P.right_side,P.raw_eq,P.spectral_eq,?_⟩
  by_cases hs : k.1.card=1
  · rw [singletonExteriorGroupPrice,ite_eq_left hs,ite_eq_left hs]
    exact exterior_pair_price P _ _ _ eqBase eqDebt _ _ _
  · rw [singletonExteriorGroupPrice,ite_eq_right hs,ite_eq_right hs,add_zero,parityGroupPrice]
    exact standard_pair_price P _ _ _ eqBase eqDebt _ _

end Sarkozy.RecordInduction.Selected.Repair
