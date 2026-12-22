module

public import Supplement.SelectedOrdinaryCompressedClass
public import Supplement.SelectedOrdinaryCompressedTally

/-! Transport the exact partition of the full nonstar operator into the
sum of integer prices over the small, computable set of physical class codes. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
open Finset Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.JointRows Sarkozy.Labellings Sarkozy.FiveType Sarkozy.FiveType.Blocks
variable {p : ℕ} [Fact p.Prime]

theorem nonstar_of_total (d : Bool) (hp : 10^14≤p) (W : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (M : Finset (ZMod p)) (hz : M.card≤12) (pin : I→ZMod p→ℤ)
    (hs : ∀i t,pin i t=0 ∨ pin i t=1 ∨ pin i t= -1)
    (hm : ∀i t,pin i t≠0 → t∈M) (hd : ∀i,pinCount pin i≤4)
    (μ : FiniteLaw (Flat p)) (hμ : ∀x,μ.weight x=if x∈pinLab M pin then ((pinLab M pin).card:ℝ)⁻¹ else 0)
    (B : ℕ) (total : ∑e∈physical d,groupSum d e≤B) :
    FormBound μ (Coll.nsKer (matrix d)) ((13/5)*(B:ℝ)*(√(p:ℝ))⁻¹^2) := by
  classical
  let X := physical d
  let T := compressedPartition rank X
  let pck (t : Data) := if h : t∈T then (covers X h).choose else ((0,0),.inr (0,0))
  have recorded {t : Data} (h : t∈T) : pck t∈codes X ∧ cert X (pck t)=t := by
    simp only [pck,dite_eq_left h]
    exact (covers X h).choose_spec
  have inj : Set.InjOn pck ↑T := fun t ht q hq eq=>(recorded ht).2.symm.trans ((congrArg (cert X) eq).trans (recorded hq).2)
  have fin : ∑t∈T,fee X (pck t)≤B := by
    apply le_trans _ (show ∑c∈codes X,fee X c≤B from (total_groups d).trans_le total)
    exact sum_le_sum_of_injOn pck inj (image_subset_iff.mpr (fun t ht=>(recorded ht).1)) (fun _ _=>le_rfl) (fun _ _ _=>Nat.zero_le _)
  have ex := isExactPartition_compressedPartition rank (Ex:=X) (Set.injOn_of_injective rank_inj)
  let K (t : Data) (x y : Flat p) := ∑S∈cls X t.1 t.2,∏e∈S,chiPair (matrix d) e x y
  have eq (x y : Flat p) : Coll.nsKer (matrix d) x y=∑t∈T,K t x y := by
    change (∑S∈nonstars X,∏e∈S,chiPair (matrix d) e x y)=_
    rw [←ex.2.2,sum_biUnion ex.2.1]
  let r := (√(p:ℝ))⁻¹
  let c (t : Data) := (13/5:ℝ)*(fee X (pck t):ℝ)*r^2
  have costs (t : Data) (ht : t∈T) : FormBound μ (K t) (c t) := by
    have tt := recorded ht
    have h := class_price d hp W h4 M hz pin hs hm hd μ hμ _ tt.1 (tt.2.symm ▸ ex.1 t ht)
    change FormBound μ (fun x y=>∑S∈cls X (cert X (pck t)).1 (cert X (pck t)).2,∏e∈S,chiPair (matrix d) e x y) (c t) at h
    rw [tt.2] at h
    exact h
  have op := formBound_sum T (μ:=μ) (K:=K) (e:=c) costs
  rw [show (Coll.nsKer (F:=ZMod p) (matrix d))=(fun x y=>∑t∈T,K t x y) from funext fun x=>funext fun y=>eq x y]
  apply FormBound.mono op
  dsimp only [c]
  rw [←sum_mul,←mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast fin) (by norm_num)) (sq_nonneg r)

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
