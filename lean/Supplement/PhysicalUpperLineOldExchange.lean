module

public import Supplement.PhysicalUpperLineRepresentativePrices
public import Sarkozy.BlockInputs.Exchange

/-! The uncorrected LR and RL emitted pair laws are the same after exchanging
the two chamber slots. Only this uncorrected operator shares a radius across
the two genuine dense mixtures. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.DenseRecords

open Finset Matrix Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.BlockSpecPaper Sarkozy.HsumProof
open Sarkozy.UpperComparison Sarkozy.RecordInduction.UpperRepair Sarkozy.Labellings
open Sarkozy.ComparisonLawPaper Sarkozy.CancellationSteps Sarkozy.MainTarget Sarkozy.BlockAnchor Sarkozy.FirstStagePaper
open Sarkozy.F7Repair Sarkozy.Cuts Sarkozy.BlockInputs EmittedTensor

def transposeSlot (j : reservedCut.Half) : reservedCut.Half :=
  ⟨(j.val.2.1,j.val.1,0),by
    change (_,_,0) ∈ univ ×ˢ (univ ×ˢ ({0} : Finset (Fin 2)))
    simp⟩

theorem transposeSlot_twice (j : reservedCut.Half) : transposeSlot (transposeSlot j) = j := by
  apply Subtype.ext
  exact Prod.ext rfl (Prod.ext rfl (reserved_half_layer j).symm)

def transposeOutput {X : Type*} (z : reservedCut.Half → X) := z ∘ transposeSlot

variable {ι : Type} [Fintype ι] [DecidableEq ι] (pr : ι → ℕ) [∀ i,Fact (pr i).Prime]
    (hn : UpperNonempty pr)

omit [Fintype ι] [DecidableEq ι] in
/-- Both ordered old layers exchange together under the actual graph
isomorphism. The two representatives use the same matching pattern. -/
theorem old_exchange (s : Bool) (i : ι) :
    pair (representative (!s)) pr (old pr hn) i =
      (pair (representative s) pr (old pr hn) i).map (fun z => (transposeOutput z.1,transposeOutput z.2)) := by
  apply law_eq_of_expect
  intro f
  simp only [pair,old,FiniteLaw.expect_map]
  cases s
  · exact graphLaw_iso (fieldGraph .L .E (Fin 2)) (fieldGraph .E .L (Fin 2)) (coordSwap3 _ _)
      (coordSwap_transport .L .E).edges (hn.two .L .E i) (hn.two .E .L i) (fun z => f (read (representative true) z))
  · exact graphLaw_iso (fieldGraph .E .L (Fin 2)) (fieldGraph .L .E (Fin 2)) (coordSwap3 _ _)
      (coordSwap_transport .E .L).edges (hn.two .E .L i) (hn.two .L .E i) (fun z => f (read (representative false) z))

omit [Fintype ι] [DecidableEq ι] in
theorem old_exchange_expect (s : Bool) (i : ι) (u : Output (pr i) → ℝ) :
    (marginal (representative (!s)) pr hn i).expect u =
      (marginal (representative s) pr hn i).expect (u ∘ transposeOutput) := by
  unfold marginal
  rw [←expect_fst,←expect_fst,old_exchange pr hn s i,FiniteLaw.expect_map]
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem old_exchange_norm (s : Bool) (i : ι) (u : Output (pr i) → ℝ) :
    Recentering.nrm (marginal (representative (!s)) pr hn i) u =
      Recentering.nrm (marginal (representative s) pr hn i) (u ∘ transposeOutput) := by
  unfold Recentering.nrm Recentering.ip
  rw [old_exchange_expect pr hn s i]
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem old_exchange_form (s : Bool) (i : ι) (u v : Output (pr i) → ℝ) :
    u ⬝ᵥ (Nine.Strict.matrixOf (pair (representative (!s)) pr (old pr hn) i) *ᵥ v) =
      (u ∘ transposeOutput) ⬝ᵥ
        (Nine.Strict.matrixOf (pair (representative s) pr (old pr hn) i) *ᵥ (v ∘ transposeOutput)) := by
  simp only [Nine.Strict.matrix_form,pairForm_apply,old_exchange pr hn s i,FiniteLaw.expect_map]
  rfl

/-- A radius for the old centered operator on one representative. -/
def OldTest (s : Bool) (r : ℝ) : Prop :=
  ∀ i (u v : Output (pr i) → ℝ),
    (marginal (representative s) pr hn i).expect u=0 → (marginal (representative s) pr hn i).expect v=0 →
      |u ⬝ᵥ (Nine.Strict.matrixOf (pair (representative s) pr (old pr hn) i) *ᵥ v)| ≤
        r * Recentering.nrm (marginal (representative s) pr hn i) u * Recentering.nrm (marginal (representative s) pr hn i) v

omit [Fintype ι] [DecidableEq ι] in
theorem oldTest_flip {s r} (h : OldTest pr hn s r) : OldTest pr hn (!s) r := by
  intro i u v hu hv
  rw [old_exchange_expect pr hn s i] at hu hv
  rw [old_exchange_form pr hn s i,old_exchange_norm pr hn s i,old_exchange_norm pr hn s i]
  exact h i _ _ hu hv

section Selected

variable {w : Target.Weil} {A : LocalInputs}

/-- Equal share of the printed state price, including the least-prime scale. -/
noncomputable abbrev price (b : UpperPrice.UpperBlock) (s skew : Bool) : ℝ :=
  perRecord b.1 (LineSwap.state s) skew * BlockSpecPaper.blockScale b.2.val

/-- The actual uncorrected half form in a selected block. -/
noncomputable abbrev oldAt (b : UpperPrice.UpperBlock) :=
  OldTest (primes b.2.val) (upperNe w (upperConfig A b))

end Selected

end Sarkozy.RecordInduction.Selected.Repair.DenseRecords
