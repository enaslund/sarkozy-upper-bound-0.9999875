module

public import Supplement.PhysicalSignedMiddle
public import Supplement.UpperPriceLedger
public import Sarkozy.Extraction.CompressedPartition

/-! The physical nine-label cross supports and per-record to state ledger
calculation of the six-query comparisons in §26. -/
@[expose] public section

namespace Sarkozy.RecordInduction.UpperRepair.Nine

open Finset Sarkozy.PartV Sarkozy.UpperComparison Sarkozy.Labellings Sarkozy.HsumProof

/-- The first three rows soften the old signed support. The SS row uses
its six strict edges. -/
def state : Fin 4 → PType × PType := ![(.D,.D),(.D,.S),(.S,.D),(.S,.S)]
def multiplicity : Fin 4 → ℕ := ![6,4,6,4]
def oldSize : Fin 4 → ℕ := ![18,12,12,0]
def newSize : Fin 4 → ℕ := ![19,18,13,6]
def perSym : Fin 4 → ℚ := ![1.478922985748,1.798285763015,0.999561930536,1.208]
def perSkew : Fin 4 → ℚ := ![1.014574466504,1.437039335347,0.862319609396,1.208]

abbrev Obj (t : PType × PType) := t.1.field.Obj × t.2.field.Obj
abbrev Pat (t : PType × PType) := t.1.Pat × t.2.Pat

def projected (t : PType × PType) (φ : Pat t) (v : Slot) : Obj t :=
  let a := upEmission (t.1.pat φ.1) (t.2.pat φ.2) v
  (a.1,a.2.1)

def queries (t : PType × PType) (φ : Pat t) : Finset (Obj t × Obj t) :=
  univ.image fun j : Chamber => (projected t φ (querySource j), projected t φ (queryTarget j))

def forward (t : PType × PType) (a b : Obj t) : Bool :=
  twoLayerEdge t.1.field.rel t.2.field.rel (a.1,a.2,(0 : Fin 2)) (b.1,b.2,1)

/-- Support of the signed cross matrix before softening. -/
def oldSupport (t : PType × PType) : Finset (Obj t × Obj t) :=
  univ.filter fun ab => forward t ab.1 ab.2 || forward t ab.2 ab.1

/-- Positive softening preserves the surviving old support. Every
required entry is set to one, and its reverse is set to zero. -/
def newSupport (t : PType × PType) (φ : Pat t) : Finset (Obj t × Obj t) :=
  let Q := queries t φ
  Q ∪ ((oldSupport t).filter fun ab => (ab.2,ab.1) ∉ Q)

def beta : Fin 3 → ℚ := ![31/40,11/20,17/20]

def signedEntry (t : PType × PType) (a b : Obj t) : ℚ :=
  if forward t a b then 1 else if forward t b a then -1 else 0

def softenedEntry (k : Fin 3) (φ : Pat (state k.castSucc)) (a b : Obj (state k.castSucc)) : ℚ :=
  let t := state k.castSucc
  if (a,b) ∈ queries t φ then 1 else if (b,a) ∈ queries t φ then 0 else beta k * signedEntry t a b

/-- The support is that of the actual signed coefficients, including
the deletion of the reverse entry prescribed for the soft rows. -/
theorem support_signed (k : Fin 3) (φ : Pat (state k.castSucc)) :
    univ.filter (fun ab => softenedEntry k φ ab.1 ab.2 ≠ 0) = newSupport (state k.castSucc) φ := by
  have hβ : ∀ j, beta j ≠ 0 := by decide +kernel
  ext ⟨a,b⟩
  simp only [mem_filter,mem_univ,true_and,softenedEntry,oldSupport,newSupport,mem_union]
  by_cases h₁ : (a,b) ∈ queries (state k.castSucc) φ
  · simp [h₁]
  · by_cases h₂ : (b,a) ∈ queries (state k.castSucc) φ
    · simp [h₁,h₂]
    · simp [h₁,h₂,signedEntry]
      split_ifs <;> simp_all

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem physical_supports : ∀ k : Fin 4, (changedOf (state k)).card = multiplicity k ∧
    (oldSupport (state k)).card = oldSize k ∧ ∀ φ : Pat (state k),
    upperFate (true,⟨state k,φ⟩) = .changed →
      (newSupport (state k) φ).card = newSize k ∧
      ∀ ab ∈ queries (state k) φ, (ab.2,ab.1) ∉ queries (state k) φ := by
  decide +kernel

/-- Total size of the exhaustive comparison over the old and new
subsets of the sixteen soft records. SS uses a different certificate. -/
theorem soft_subset_count :
    (∑ k : Fin 3, multiplicity k.castSucc * (2 ^ oldSize k.castSucc + 2 ^ newSize k.castSucc)) = 5857280 := by
  decide +kernel

open Sarkozy.Extraction

private def mass {X : Type} [Fintype X] [DecidableEq X] (E : Finset (X × X)) : ℕ :=
  2^E.card - (1 + E.card + (∑ i : X, (2^rowDeg E i - 1 - rowDeg E i)) +
    ∑ j : X, (2^colDeg E j - 1 - colDeg E j))

private theorem card_eq_mass {X : Type} [Fintype X] [DecidableEq X] (E : Finset (X × X)) :
    (nonstars E).card = mass E := by
  have h := card_nonstars_add E
  unfold mass
  omega

def changedPatterns (t : PType × PType) : Finset (Pat t) :=
  univ.filter fun φ => upperFate (true,⟨t,φ⟩) = .changed

set_option maxRecDepth 10000 in
/-- Nonstars of the actual projected old and new supports, across every
changed DD, DS and SD record. -/
theorem soft_nonstar_count :
    (∑ k : Fin 3, ∑ φ ∈ changedPatterns (state k.castSucc),
      ((nonstars (oldSupport (state k.castSucc))).card +
       (nonstars (newSupport (state k.castSucc) φ)).card)) = 5855958 := by
  simp_rw [card_eq_mass]
  decide +kernel

/-- The separate SS comparison has exactly 51 nonstar subsets for each
of its four changed records. -/
theorem ss_nonstars : ∀ φ ∈ changedPatterns (state 3),
    (nonstars (newSupport (state 3) φ)).card = 51 := by
  simp_rw [card_eq_mass]
  decide +kernel

/-- Three distinct source labels have at most two common targets.
Consequently none of the corresponding subsets can be a complete
three by three cross graph. -/
def NoCubic {X : Type} [Fintype X] [DecidableEq X] (E : Finset (X × X)) : Prop :=
  ∀ a b c : X, a ≠ b → b ≠ c → a ≠ c →
    (univ.filter fun j => (a,j) ∈ E ∧ (b,j) ∈ E ∧ (c,j) ∈ E).card ≤ 2

instance {X : Type} [Fintype X] [DecidableEq X] (E : Finset (X × X)) : Decidable (NoCubic E) := by
  unfold NoCubic
  infer_instance

theorem NoCubic.subset {X : Type} [Fintype X] [DecidableEq X] {E T : Finset (X × X)}
    (h : NoCubic E) (ht : T ⊆ E) : NoCubic T := by
  intro a b c h₁ h₂ h₃
  apply le_trans _ (h a b c h₁ h₂ h₃)
  apply card_le_card
  intro j hj
  obtain ⟨_,ha,hb,hc⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨mem_univ _,ht ha,ht hb,ht hc⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem no_cubic_soft : ∀ k : Fin 3, ∀ φ ∈ changedPatterns (state k.castSucc),
    NoCubic (oldSupport (state k.castSucc)) ∧ NoCubic (newSupport (state k.castSucc) φ) := by
  decide +kernel

private theorem price_gates (b : Fin 310) (k : Fin 4) :
    multiplicity k * perSym k ≤ (UpperPrice.stateCap b (state k)).1 ∧
    multiplicity k * perSkew k ≤ (UpperPrice.stateCap b (state k)).2 := by
  have same : UpperPrice.stateCap b (state k) = UpperPrice.stateCap 0 (state k) := by
    fin_cases k <;> rfl
  rw [same]
  fin_cases k <;> decide +kernel

/-- The sixteen soft and four strict records satisfy their four ledger
rows whenever the indicated per-record estimates hold. -/
theorem state_prices (b : Fin 310) (k : Fin 4) (s a : UpIdx → ℝ)
    (hs : ∀ j ∈ changedOf (state k), s j ≤ (perSym k : ℝ))
    (ha : ∀ j ∈ changedOf (state k), a j ≤ (perSkew k : ℝ)) :
    (∑ j ∈ changedOf (state k), s j) ≤ ((UpperPrice.stateCap b (state k)).1 : ℝ) ∧
    (∑ j ∈ changedOf (state k), a j) ≤ ((UpperPrice.stateCap b (state k)).2 : ℝ) := by
  have aux (z : UpIdx → ℝ) (v : ℚ) (hz : ∀ j ∈ changedOf (state k), z j ≤ (v : ℝ)) :
      (∑ j ∈ changedOf (state k), z j) ≤ (multiplicity k : ℝ) * v := by
    simpa [Finset.sum_const, nsmul_eq_mul, (physical_supports k).1] using
      (sum_le_sum hz)
  refine ⟨(aux _ _ hs).trans ?_, (aux _ _ ha).trans ?_⟩
  · exact_mod_cast (price_gates b k).1
  · exact_mod_cast (price_gates b k).2

end Sarkozy.RecordInduction.UpperRepair.Nine

namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Sarkozy.PartV Sarkozy.UpperComparison Sarkozy.HsumProof
open Sarkozy.RecordInduction.UpperRepair

/-- Construct the upper input of the published endpoint using the printed
individual prices for DD, DS, SD and SS. Only the other state sums are
needed separately. -/
noncomputable def UpperRecordInputs.of_nine_prices {w : Target.Weil} {A : LocalInputs}
    (U : ∀ b, UpperLayer w A b)
    (rows : ∀ b k, ∀ j ∈ changedOf (Nine.state k),
      (U b).cs j ≤ (Nine.perSym k : ℝ) ∧ (U b).ca j ≤ (Nine.perSkew k : ℝ))
    (other : ∀ b t, (∀ k, Nine.state k ≠ t) →
      (∑ j ∈ changedOf t, (U b).cs j) ≤ ((UpperPrice.stateCap b.1 t).1 : ℝ) ∧
      (∑ j ∈ changedOf t, (U b).ca j) ≤ ((UpperPrice.stateCap b.1 t).2 : ℝ)) :
    UpperRecordInputs w A where
  upper := U
  ledger b t := by
    by_cases h : ∃ k, Nine.state k = t
    · obtain ⟨k,rfl⟩ := h
      exact Nine.state_prices b.1 k _ _ (fun j hj => (rows b k j hj).1)
        (fun j hj => (rows b k j hj).2)
    · exact other b t (fun k hk => h ⟨k,hk⟩)

end Sarkozy.RecordInduction.Selected.Repair
