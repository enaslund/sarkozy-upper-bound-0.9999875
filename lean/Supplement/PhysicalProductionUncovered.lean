module

public import Supplement.PhysicalProductionSelectedProducts

/-! Separate the positive product already bounded at the published parameters
from the nonempty selections of signed Gram corrections and small clique
increments. All terms use the same physical records and the same query. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor Sarkozy.MainAnchor
  Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.Structured Sarkozy.TheoremC Sarkozy.BracketEnergy
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.PaperFrame Sarkozy.FourierArithmetic
  Sarkozy.Functional Sarkozy.DensityChain Sarkozy.DensityChain2 Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper
  Sarkozy.IndexSupport Sarkozy.Comparison
open scoped Topology

section Product
variable {T : Type} [Fintype T] [DecidableEq T] {X : T → Type}
    [∀ b, Fintype (X b)] [∀ b, DecidableEq (X b)]

/-- Each summand has at least one residual atom. -/
noncomputable def nonemptyForm (N R : ∀ b, ((Slot → X b) → ℝ) →ₗ[ℝ] ℝ)
    (Z : (reservedCut.Half → ∀ b, X b) → ℝ) : ℝ :=
  ∑ f ∈ (univ : Finset (T → Bool)).erase (fun _ => false),
    reservedCut.form (tensorLaw fun b => if f b then R b else N b) Z Z

theorem form_split_nonempty (N R : ∀ b, ((Slot → X b) → ℝ) →ₗ[ℝ] ℝ)
    (Z : (reservedCut.Half → ∀ b, X b) → ℝ) :
    reservedCut.form (tensorLaw fun b => N b + R b) Z Z =
    reservedCut.form (tensorLaw N) Z Z + nonemptyForm N R Z := by
  rw [form_tensorLaw_add_eq_sum,add_comm]
  have h := sum_erase_add (univ : Finset (T → Bool)) (fun f =>
    reservedCut.form (tensorLaw fun b => if f b then R b else N b) Z Z) (mem_univ (fun _ => false))
  simpa only [Bool.false_eq_true,↓reduceIte,nonemptyForm] using h.symm

end Product

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A} {G : Refinement I.toFamily} {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly G) d)

local notation "D" => productionData H
local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP
local notation "PI" => FiniteLaw.uniform PhysicalQueryIndices

/-- The two background products use the same increments. Their reference is
the positive Gram or the original signed Gram. -/
noncomputable def backgroundGram (signed : Bool) (L : ℕ) :=
  if signed then (productionData H).GB.N L else (productionData H).GB.N₀ L

noncomputable def backgroundPrice (signed : Bool) : ℝ :=
  if signed then (productionData H).B else Real.exp (productionData H).GB.U₀

noncomputable def paidAtom (signed left : Bool) (i : IntervalChoice) (L : ℕ) (b : ScaleAtom L) :=
  open Classical in backgroundGram H signed L b + if fullMomentSites L b then intervalIncrement H left i L b else 0

noncomputable def residualAtom (signed left : Bool) (i : IntervalChoice) (L : ℕ) (b : ScaleAtom L) :=
  open Classical in (if signed then 0 else (productionData H).GB.N L b - (productionData H).GB.N₀ L b) +
    if fullMomentSites L b then 0 else intervalIncrement H left i L b

noncomputable abbrev coveredAtom := paidAtom H false
noncomputable abbrev uncoveredAtom := residualAtom H false

theorem atom_split_at (signed left : Bool) (i : IntervalChoice) (L : ℕ) (b : ScaleAtom L) :
    (productionData H).GB.N L b + intervalIncrement H left i L b =
    paidAtom H signed left i L b + residualAtom H signed left i L b := by
  classical
  cases signed <;> simp only [paidAtom,residualAtom,backgroundGram,Bool.false_eq_true,↓reduceIte]
    <;> split_ifs <;> abel

theorem atom_split (left : Bool) (i : IntervalChoice) (L : ℕ) (b : ScaleAtom L) :
    (productionData H).GB.N L b + intervalIncrement H left i L b =
    coveredAtom H left i L b + uncoveredAtom H left i L b := atom_split_at H false left i L b

/-- Once the signed product is paid for, every residual summand contains an
increment at a square-clique prime below 2¹⁶. -/
theorem signed_residualAtom (left : Bool) (i : IntervalChoice) (L : ℕ) (b : ScaleAtom L) :
    residualAtom H true left i L b =
      (open Classical in if fullMomentSites L b then 0 else intervalIncrement H left i L b) := by
  classical
  simp [residualAtom]

/-- The price assigned to the nonempty selections is nonnegative. -/
theorem residualPrice_nonneg (signed left : Bool) (i : IntervalChoice) (L : ℕ) :
    0 ≤ (productionData H).B*(∏ b,(1+intervalIncrementPrice H left i L b)) -
      backgroundPrice H signed*sitePrice H fullMomentSites left i L := by
  classical
  let u := intervalIncrementPrice H left i L
  have hu b : 0 ≤ u b := intervalIncrementPrice_nonneg H left i L b
  have hp : sitePrice H fullMomentSites left i L ≤ ∏ b,(1+u b) := by
    unfold sitePrice
    apply prod_le_prod₀
    · intro b _
      split_ifs <;> first | exact add_nonneg zero_le_one (hu b) | norm_num
    · intro b _
      split_ifs <;> first | exact le_rfl | exact add_le_add_right (hu b) _
  have hn : 0 ≤ ∏ b,(1+u b) := prod_nonneg fun b _ => add_nonneg zero_le_one (hu b)
  have hB : backgroundPrice H signed ≤ (productionData H).B := by
    cases signed
    · exact le_add_of_nonneg_right (BracketEnergy.Rerr_nonneg D)
    · exact le_rfl
  have hbase : 0 ≤ backgroundPrice H signed := by
    cases signed
    · exact (Real.exp_pos _).le
    · exact TheoremCBlock.Structured.B_nonneg D
  exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hp hbase).trans
    (mul_le_mul_of_nonneg_right hB hn))

theorem uncoveredPrice_nonneg (left : Bool) (i : IntervalChoice) (L : ℕ) :
    0 ≤ (productionData H).B*(∏ b,(1+intervalIncrementPrice H left i L b)) -
      Real.exp (productionData H).GB.U₀*sitePrice H fullMomentSites left i L :=
  residualPrice_nonneg H false left i L

/-- The exact remaining energy budget after paying only for the verified positive selection.
It applies to both interval conventions. For a fixed interval the empty active set is unused. -/
def ProductEnergyRemainder (signed : Bool) : Prop :=
  ∃ z : ℕ → ℝ, (∀ L, 0 ≤ z L) ∧ Tendsto z atTop (𝓝 0) ∧ ∃ c : ℝ, 0 ≤ c ∧
    Param.AtCounterexamples params (productionData H).Y (fun L A => ∀ (left : Bool)
      (active : Option (Finset Chamber)), (∀ S, active = some S → S ≠ ∅) →
      let i := physicalInterval left active
      let M := intervalPrice i
      let Y := (productionData H).Y L A
      let P := ∏ b,(1+intervalIncrementPrice H left i L b)
      let P₀ := sitePrice H fullMomentSites left i L
      let S := scaleU blockScale M₀ Qc stageTau L
      let Z := physicalHalf H L A left active
      physicalQueryLaw.expect (fun j => (PI).expect fun ω => nonemptyForm
        (paidAtom H signed left i L) (residualAtom H signed left i L) (Z j ω)) ≤
        ((1+S)*((productionData H).B*P - backgroundPrice H signed*P₀) + z L*P)*M*Y +
          remainder c L A)

/-- Terms with a signed correction or a small-clique increment. -/
abbrev UncoveredProductEnergies := ProductEnergyRemainder H false

/-- Terms with a small-clique increment over the original signed Gram. -/
abbrev SmallCliqueProductEnergies := ProductEnergyRemainder H true

/-- Product-energy estimates after restricting active increments to the
selected mixed-moment sites, using either reference Gram. -/
def PaidProductEnergies (signed : Bool) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
    ∀ (left : Bool) (active : Option (Finset Chamber)),
    let i := physicalInterval left active
    ProductEnergyAt physicalQueryLaw (PI) (backgroundGram H signed L)
      (fun b => open Classical in if fullMomentSites L b then intervalIncrement H left i L b else 0)
      (physicalHalf H L B left active)
      (fun b => open Classical in if fullMomentSites L b then intervalIncrementPrice H left i L b else 0)
      (intervalPrice i) (backgroundPrice H signed*(1+scaleU blockScale M₀ Qc stageTau L))
      ((productionData H).Y L B) (c*(L:ℝ)^(-cancellationDecay)*density (blockScale*L) B))

end Sarkozy.RecordInduction.Selected.Repair
