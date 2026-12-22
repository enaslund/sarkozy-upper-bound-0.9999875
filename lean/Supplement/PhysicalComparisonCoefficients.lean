module

public import Supplement.FirstPieceMatchingReprice
public import Supplement.PhysicalMatchingNorms

/-! The symmetric and skew comparison costs use the normalized quadratic
and cubic charges. Each quartic or quintic term is bounded by the cubic
charge at the piece's inverse square-root radius. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
open Finset Sarkozy.PartV Sarkozy.BlockSpecPaper Sarkozy.MiddleRecords Sarkozy.MainFinal
  Sarkozy.PartVLaws Sarkozy.PaperNumbers Sarkozy.CancellationSteps Sarkozy.RecordExpansion
open CompletionData StagePrice

/-- A rational upper bound on the verified single-prime symmetric matching
coefficient. The difference from the chosen price is at most 10⁻¹¹. -/
def comparisonSymE (i : Fin 33) : ℚ := value (rows i).matchSym + 1/10^11

def second (e : ChangeType) (i : Fin 33) : ℚ :=
  let W := record i
  match e with
  | .sym => 2*W.wD*comparisonSymE i
  | .skew => 2*W.wD*(value (rows i).foldLead + value (rows i).matchSkew)

def cubic (e : ChangeType) (i : Fin 33) : ℚ :=
  let W := record i
  let q := 1/(pieceStart i:ℚ)
  match e with
  | .sym => 2*W.wD*value (rows i).foldSym + 6*W.vR + 2*W.vD*(W.f₁+W.h₁)
  | .skew => 2*W.wD*value (rows i).foldRem + W.wR*(4*(1+8*radius i)/((1-2*q)*(1-3*q))+2/(1-q))

def quartic (e : ChangeType) (i : Fin 33) : ℚ :=
  let W := record i
  let q := 1/(pieceStart i:ℚ)
  match e with
  | .sym => 2*W.vC + W.wR*(20/((1-2*q)*(1-3*q))+4/(1-2*q)+2/(1-q))
  | .skew => 2*W.wC/(1-q)

def quintic (e : ChangeType) (i : Fin 33) : ℚ :=
  match e with
  | .sym => 2*(record i).wC/(1-1/(pieceStart i:ℚ))^2
  | .skew => 0

def third (e : ChangeType) (i : Fin 33) : ℚ :=
  cubic e i + quartic e i*radius i + quintic e i*radius i^2

def priceCeiling : ChangeType → ℚ
  | .sym => 0.0002627270
  | .skew => 0.982376

private def termQ (e : ChangeType) (i : Fin 33) : ℚ :=
  StagePrice.normalize i*comparisonReprice i*(second e i*cap2 i+third e i*cap3 i)
private def rounded (e : ChangeType) (i : Fin 33) : ℚ := (⌈10^40*termQ e i⌉₊:ℚ)/10^40

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem comparisonSigns (e : ChangeType) : ∀ i : Fin 33,
    0 ≤ second e i ∧ 0 ≤ third e i ∧ 0 ≤ quartic e i ∧ 0 ≤ quintic e i := by
  cases e <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem rounded_le (e : ChangeType) : ∑ i, rounded e i ≤ priceCeiling e := by
  cases e <;> decide +kernel

def ComparisonBlockBound (e : ChangeType) (f : Blk → ℝ) : Prop :=
  ∀ b i, blockSite b = .inl i → f b ≤
    ((second e i:ℝ)*BlockSpecPaper.blockScale b^2 + (third e i:ℝ)*BlockSpecPaper.blockScale b^3)*
      (StageCharges.normalizer b*UpperPrice.selection b)

/-- Exact scalar cost of all records of one comparison type, given its
per-block price polynomial. -/
theorem comparison_middle_le (H : AnchorCharges) (e : ChangeType) {f : Blk → ℝ}
    (h : ComparisonBlockBound e f) : middleBlockSum f ≤ (priceCeiling e:ℝ) := by
  let α := fun i : Fin 33 => (second e i:ℝ)
  let β := fun i : Fin 33 => (third e i:ℝ)
  let w := fun b : Blk => StageCharges.normalizer b*UpperPrice.selection b
  calc middleBlockSum f ≤ ∑ b, siteLin α β b (w b) (blockSite b) := by
         rw [middleBlockSum, sum_filter]
         apply sum_le_sum
         intro b _
         rcases hs : blockSite b with i | j
         · simpa only [Sum.isLeft_inl, ite_true, siteLin] using h b i hs
         · simp [siteLin]
       _ = ∑ i, (α i*StageCharges.charge 2 i + β i*StageCharges.charge 3 i) := sum_siteLin α β w
       _ ≤ ∑ i, (termQ e i:ℝ) := by
         apply sum_le_sum
         intro i _
         have hn : 0 ≤ (StagePrice.normalize i:ℝ) := by exact_mod_cast (pieceChecks i).2.2.2.2.1
         have hx := mul_nonneg hn (comparisonReprice_nonneg i)
         have h2 := (comparison_charge 2 i).trans (mul_le_mul_of_nonneg_left (H.two i) hx)
         have h3 := (comparison_charge 3 i).trans (mul_le_mul_of_nonneg_left (H.three i) hx)
         have ha : 0 ≤ (second e i:ℝ) := by exact_mod_cast (comparisonSigns e i).1
         have hb : 0 ≤ (third e i:ℝ) := by exact_mod_cast (comparisonSigns e i).2.1
         apply (add_le_add (mul_le_mul_of_nonneg_left h2 ha) (mul_le_mul_of_nonneg_left h3 hb)).trans_eq
         unfold termQ
         push_cast
         ring
       _ ≤ ∑ i, (rounded e i:ℝ) := by
         apply sum_le_sum
         intro i _
         have : termQ e i ≤ rounded e i := by
           apply (le_div_iff₀ (by norm_num : (0:ℚ) < 10^40)).mpr
           simpa [mul_comm] using Nat.le_ceil (10^40*termQ e i)
         exact_mod_cast this
       _ ≤ _ := by simpa only [Rat.cast_sum] using Rat.cast_le (K := ℝ) |>.mpr (rounded_le e)

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
