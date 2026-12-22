module

public import Supplement.PhysicalSelectedFiniteUpperHigherMarkings
public import Supplement.PhysicalSelectedFiniteUpperPacketSum
import all Supplement.PhysicalSelectedFiniteUpperParityCredit
import all Supplement.PhysicalSelectedFiniteUpperPacketSum
import all Supplement.PhysicalSelectedFiniteUpperPacketFactors

/-! Price the full uncredited raw family, precisely the higher matching
markings with nonzero physical energy, at its own diagonal coefficients. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper

open Filter Finset Sarkozy.Allocation Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.TheoremC Sarkozy.BlockSpecPaper
  Sarkozy.FirstStagePaper Sarkozy.MainAnchor Sarkozy.BlockAnchor Sarkozy.CancellationSteps Sarkozy.MainTarget
  Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.BlockFrame Sarkozy.PartVRecords Sarkozy.Functional
  Sarkozy.TheoremCBlock Sarkozy.BracketEnergy Sarkozy.DensityChain2 Sarkozy.DensityChain Sarkozy.MiddleRefinement
  Sarkozy.IndexSupport Sarkozy.FourierArithmetic Sarkozy.EnvelopeInputs Sarkozy.RecordInduction.BlockClosing
  Sarkozy.RecordInduction.Production Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityFibre Sarkozy.Structured ChosenMiddle
open Classical
set_option synthInstance.maxSize 1024
set_option maxRecDepth 16384
set_option exponentiation.threshold 1024
set_option maxHeartbeats 120000
set_option linter.constructorNameAsVariable false

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (g : FoldGrams hW A) {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
    (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) d)
local notation "D" => productionData H
local notation "blocks" => paperAtomMap blockMap
local notation "mods" => crtModuli paperM0 blocks paperTail
local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP
local notation "Fₗ" => blockLift paperM0 blocks paperTail

attribute [local irreducible] sites middleSites blockSites rawShapeEnergy rawSlot validRawShape markedSites insertMiddle
  creditedOrientations touchingEven upperPart matchingPart markedRate shapeSupport
private theorem mid_disjoint (L : ℕ) : Disjoint (sites L) (middleSites L) :=
  disjoint_left.mpr fun a up mid => (mem_sdiff.mp (show a∈blockSites L \ sites L by simpa only [middleSites] using mid)).2 up

private theorem off_rate (w : Target.Weil) (L : ℕ) (a : ScaleAtom L) (e : Option ChangeType) (s : MeanSupport.Coarse)
    (h : ¬validMiddleSlot e s) : middleSlotRate w L a e s=0 := by
  cases e with
  | none => cases s <;> first | rfl | exact (h trivial).elim
  | some e => cases e <;> cases s <;> first | rfl | exact (h trivial).elim

private theorem invalid_site {J : Type} [DecidableEq J] {S M : Finset J} {κ : J → Option ChangeType} {σ : J → MeanSupport.Coarse}
    (h : ¬validRawShape S M κ σ) : ∃a,(a∈M ∧ ¬validMiddleSlot (κ a) (σ a)) ∨
    (a∉M ∧ (σ a≠.inactive ∨ (a∉S ∧ κ a≠none))) := by
  unfold validRawShape at h
  obtain ⟨a,ha⟩ := not_forall.mp h
  refine ⟨a,?_⟩
  by_cases hm : a∈M
  · rw [ite_eq_left hm] at ha
    exact Or.inl ⟨hm,ha⟩
  · right
    refine ⟨hm,?_⟩
    rw [ite_eq_right hm] at ha
    by_cases inactive : σ a=.inactive
    · right;exact not_imp.mp (fun x => ha ⟨inactive,x⟩)
    · exact Or.inl inactive

private theorem higher_of_uncredited {J : Type} [Fintype J] [DecidableEq J] {S M : Finset J} (dis : Disjoint S M)
    {κ : J → Option ChangeType} {σ : J → MeanSupport.Coarse} (valid : validRawShape S M κ σ)
    (sel : κ∈touchingEven S \ creditedOrientations S M σ) : 2≤(matchingPart κ σ).card := by
  by_contra! h
  exact (mem_sdiff.mp sel).2 (credited_of_small dis valid (mem_sdiff.mp sel).1 (by omega))

private theorem bad_slot (left : Bool) (L : ℕ) (a : ScaleAtom L) (e : Option ChangeType) (s : MeanSupport.Coarse)
    (bad : (a∈middleSites L ∧ ¬validMiddleSlot e s) ∨ (a∉middleSites L ∧ (s≠.inactive ∨ (a∉sites L ∧ e≠none)))) :
    rawSlot U g H left L a e s=0 := by
  unfold rawSlot
  rcases bad with ⟨mid,off⟩|⟨nomid,off⟩
  · rw [ite_eq_left mid,off_rate hW L a e s off,zero_smul]
  · rw [ite_eq_right nomid]
    rcases off with active|⟨out,different⟩
    · rw [ite_eq_right active]
    · by_cases inactive : s=.inactive
      · rw [ite_eq_left inactive]
        cases e with
        | none => exact (different rfl).elim
        | some e => exact ite_eq_right out
      · exact ite_eq_right inactive

theorem rawShapeEnergy_off (left : Bool) (L : ℕ) (B : Finset ℤ) (κ : ScaleAtom L → Option ChangeType)
    (σ : ScaleAtom L → MeanSupport.Coarse) (h : ¬validRawShape (sites L) (middleSites L) κ σ) :
    rawShapeEnergy U g H left L B κ σ=0 := by
  obtain ⟨a,why⟩ := invalid_site h
  have eq := bad_slot U g H left L a (κ a) (σ a) why
  unfold rawShapeEnergy
  rw [tensorLaw_eq_zero_of_factor (fun b => rawSlot U g H left L b (κ b) (σ b)) a eq]
  rfl

theorem nonzero_uncredited_higher (left : Bool) (L : ℕ) (B : Finset ℤ)
    (κ : ScaleAtom L → Option ChangeType) (σ : ScaleAtom L → MeanSupport.Coarse)
    (sel : κ∈touchingEven (sites L) \ creditedOrientations (sites L) (middleSites L) σ)
    (nz : rawShapeEnergy U g H left L B κ σ≠0) :
    validRawShape (sites L) (middleSites L) κ σ ∧ 2≤(matchingPart κ σ).card := by
  have valid : validRawShape (sites L) (middleSites L) κ σ := by
    by_contra h
    exact nz (rawShapeEnergy_off U g H left L B κ σ h)
  exact ⟨valid,higher_of_uncredited (mid_disjoint L) valid sel⟩

noncomputable def higherMarkPrice (L : ℕ) (κ : ScaleAtom L → Option ChangeType) (σ : ScaleAtom L → MeanSupport.Coarse) :=
  let u := upperPart (sites L) κ
  let T := matchingPart κ σ
  if validRawShape (sites L) (middleSites L) κ σ ∧ 2≤T.card then
    (∏a,markedRate hW σ T a)*(2:ℝ)^((foldMask σ).card+(matchingMask σ).card)*
    orientationPrice ((D).CL.π L) u*(∏a∈activeMask (shapeSupport σ),scalarSiteFactor hW σ a)
  else 0

noncomputable def higherRawPrice (L : ℕ) :=
  ∑σ : ScaleAtom L → MeanSupport.Coarse,∑κ∈touchingEven (sites L) \ creditedOrientations (sites L) (middleSites L) σ,
    higherMarkPrice U g H L κ σ

private theorem raw_touches {J : Type} [Fintype J] [DecidableEq J] {S U : Finset J} {σ : J → MeanSupport.Coarse}
    {κ : J → Option ChangeType} (h : κ∈touchingEven U \ creditedOrientations U S σ) : ¬Disjoint (markedSites κ) U := by
  have m := (mem_sdiff.mp h).1
  rw [touchingEven] at m
  exact (mem_filter.mp m).2.1

private theorem mark_nonneg (w : Target.Weil) {L : ℕ} (σ : ScaleAtom L → MeanSupport.Coarse) (T : Finset (ScaleAtom L)) :
    0 ≤ ∏a,markedRate w σ T a := by
  apply prod_nonneg
  intro a _
  unfold markedRate
  split_ifs
  · exact (meanResources_order w L a).1
  · exact rawMeanSite_nonneg w σ a

private theorem highstep {A q Y E m o b a k : ℝ} (hm : 0 ≤ m) (hq : 1 ≤ q) (ha : 0 ≤ A)
    (hY : 0 ≤ Y) (hE : 0 ≤ E) (h : m*q ≤ o*b) (h₁ : 0 ≤ a*k) :
    a*(k*(m*(A*q*Y+E))) ≤ a*k*o*b*(A*Y+E) := by
  have p := mul_le_mul_of_nonneg_left (distribute_price h hm hq ha hY hE) h₁
  linarith only [p]

attribute [local irreducible] uncreditedRawCost higherRawPrice higherMarkPrice
  packetSiteMass scalarSiteFactor orientationPrice packetEnergy foldMask matchingMask

set_option maxRecDepth 1024 in
set_option maxHeartbeats 120000 in
/-- Density induction on each nonzero higher matching marking, with
the error multiplied by its physical price before the family is summed. -/
theorem uncreditedRawCost_priced :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (D).Y (fun L B => ∀left : Bool,
      uncreditedRawCost U g H left L B ≤ higherRawPrice U g H L*
        ((1+scaleU blockScale M₀ Qc stageTau L)*(D).Y L B+c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B)) := by
  obtain ⟨c,hc,ht⟩ := packet_energy_upper U g H
  refine ⟨c,hc,?_⟩
  filter_upwards [ht] with L hL
  intro C hC hi B hB hY left
  let Z := (1+scaleU blockScale M₀ Qc stageTau L)*(D).Y L B+c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B
  have e0 : 0 ≤ c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B := mul_nonneg (mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (density_nonneg _ B)
  have a0 : 0 ≤ 1+scaleU blockScale M₀ Qc stageTau L := add_nonneg zero_le_one (scaleU_nonneg _ _ _ _ _)
  have y0 := (Param.counterexample_pos params hC hY).le
  have z0 : 0 ≤ Z := add_nonneg (mul_nonneg a0 y0) e0
  unfold uncreditedRawCost higherRawPrice
  simp only [sum_mul]
  apply sum_le_sum
  intro σ _
  apply sum_le_sum
  intro κ hκ
  let u := upperPart (sites L) κ
  let T := matchingPart κ σ
  let f := shapeSupport σ
  by_cases gate : validRawShape (sites L) (middleSites L) κ σ ∧ 2≤T.card
  · have touched := raw_touches (J:=ScaleAtom L) (S:=middleSites L) (U:=sites L) (σ:=σ) (κ:=κ) hκ
    have hs := valid_supported gate.1
    have hu := upperPart_subset (sites L) κ
    have hn := upperPart_nonempty touched
    have dis := mid_disjoint L
    have id : insertMiddle u σ T=κ := valid_recover dis gate.1
    have shape (a) : f a=true → a∈middleSites L := by
      intro ha
      simp only [f,shapeSupport] at ha
      exact hs a (of_decide_eq_true ha)
    have sumh := sum_le_sum (s:=univ.filter (MeanOrientationFits σ)) (fun j hj =>
      (le_abs_self _).trans (hL C hC hi B hB hY left u f σ j hn hu (middle_mask shape) (fits_shapeSupport σ) (mem_filter.mp hj).2))
    rw [sum_const,nsmul_eq_mul] at sumh
    have cardn : ((univ.filter (MeanOrientationFits σ)).card:ℝ)=(2:ℝ)^((foldMask σ).card+(matchingMask σ).card) := by exact_mod_cast meanOrientations_card σ
    rw [cardn] at sumh
    have sub : T⊆matchingMask σ := by unfold T matchingPart;exact inter_subset_left
    have represented := inserted_shape_energy U g H left L B u hu σ hs T sub
    rw [id] at represented
    rw [represented]
    rw [higherMarkPrice,ite_eq_left gate]
    apply (mul_le_mul_of_nonneg_left sumh (mark_nonneg hW σ T)).trans
    have m0 (a : ScaleAtom L) : 0 ≤ packetSiteMass U g H L u σ a := by
      cases he : u a with
      | none => simpa only [packetSiteMass,he] using middle_mass_nonneg hW σ a
      | some e => simp only [packetSiteMass,he,packetMass];exact sum_nonneg (fun t _=>(D).CL.πt_nonneg L a t e)
    exact highstep (prod_nonneg fun a _ => m0 a)
      (Real.one_le_rpow (by exact_mod_cast (leastSquare_pos _)) (by norm_num [decay])) a0 y0 e0
      (packet_step_price U g H L u f σ hu shape) (mul_nonneg (mark_nonneg hW σ T) (by positivity))
  · have zero : rawShapeEnergy U g H left L B κ σ=0 := by
      by_contra nz
      exact gate (nonzero_uncredited_higher U g H left L B κ σ hκ nz)
    rw [zero,higherMarkPrice,ite_eq_right gate,zero_mul]

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
