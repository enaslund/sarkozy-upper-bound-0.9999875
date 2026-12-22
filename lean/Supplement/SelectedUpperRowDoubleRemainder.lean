module

public import Supplement.SelectedUpperRowDoubleExtract
public import Supplement.SelectedUpperRowDoubleBudgets

/-! Sum the pinned matching-extraction bounds over the exact ordinary partition. -/
@[expose] public section
open scoped BigOperators
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.DoubleE

open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.ExtractionK
  Sarkozy.Extraction Sarkozy.Labellings Classes

variable {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 1500000 in
theorem nonstar (hp : 10^14≤p) (W : WeilBound (ZMod p)) (four : FourCycleBound p)
    (M : Finset (ZMod p)) (hM : M.card≤6) (μ : FiniteLaw (Fin 6→ZMod p))
    (hμ : ∀ x, μ.weight x=if x∈tuples M then ((tuples M).card:ℝ)⁻¹ else 0) :
    FormBound μ (Coll.nsKer sign) (3000*(√(p:ℝ))⁻¹^2) := by
  classical
  let C := compressedPartition rank E
  let pick (d : Datum) : Record := if hd : d∈C then (allocation d hd).choose else ⟨d,(0,0),(0,0)⟩
  have hspec (d) (hd : d∈C) : pick d∈candidates ∧ (pick d).dat=d ∧
      IsWitness E d.1 d.2 (pick d).w := by
    simpa only [pick,dite_eq_left hd] using (allocation d hd).choose_spec
  have hinj : Set.InjOn pick (↑C) := by
    intro a ha b hb hab
    exact (hspec a ha).2.1.symm.trans ((congrArg Record.dat hab).trans (hspec b hb).2.1)
  have hsub : C.image pick ⊆ candidates := by
    intro R hR
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hR
    exact (hspec d hd).1
  have hnat : (∑ d∈C, budget (pick d)) ≤ 2988570 := by
    rw [← Finset.sum_image hinj]
    exact (sum_le_sum_of_subset hsub).trans allocated_budget
  have hB : (∑ d∈C, (budget (pick d):ℝ)) ≤ 2988570 := by exact_mod_cast hnat
  have hpC := isExactPartition_compressedPartition rank (rank_injective.injOn (s:=↑E))
  let K := fun d : Datum => classKer (F:=ZMod p) sign d.1 (E \ (d.1∪d.2))
  have hsum : Coll.nsKer (F:=ZMod p) sign=fun x y => ∑ d∈C,K d x y := by
    funext x y
    change (∑ S ∈ nonstars E, ∏ e ∈ S, chiPair sign e x y)=_
    rw [←hpC.2.2,Finset.sum_biUnion hpC.2.1]
    apply sum_congr rfl
    intro d hd
    have hcd := hpC.1 d hd
    exact sum_cls_eq_classKer sign E d.1 d.2 hcd.1 hcd.2.2 x y
  let r := (√(p:ℝ))⁻¹
  have hclass (d) (hd : d∈C) : FormBound μ (K d) ((budget (pick d):ℝ)/1000*(1001/1000)*r^2) := by
    have hcd := hpC.1 d hd
    obtain ⟨_,he,hw⟩ := hspec d hd
    have hc' : IsClassDatum E (pick d).dat := by rw [he]; exact hcd
    have hw' : IsWitness E (pick d).dat.1 (pick d).dat.2 (pick d).w := by rw [he]; exact hw
    have h := one_class hp W four M hM μ hμ (pick d) hc' hw'
    simpa only [free,he,K] using h
  rw [hsum]
  apply Blocks.FormBound.mono (formBound_sum C hclass)
  simp only [←sum_mul,←sum_div]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg r)
  linarith only [hB]

end Sarkozy.RecordInduction.UpperPrime.JointRows.DoubleE
