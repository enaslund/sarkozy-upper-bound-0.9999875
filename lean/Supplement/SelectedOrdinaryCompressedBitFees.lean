module

public import Supplement.SelectedOrdinaryCompressedMasks
public import Supplement.SelectedOrdinaryCompressedLists

/-! Bit population counts compute the same cylinder price as the physical edge sets. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed.Bits
open Finset Sarkozy.ExtractionK

def pop (n : ℕ) : ℕ := n.bitIndices.length
theorem pop_eq {m : ℕ} (small : m<2^144) (T : Finset Edge) (mem : ∀g,Hit m g ↔ g∈T) : pop m=T.card := by
  have s : T.image rank=m.bitIndices.toFinset := by
    ext k
    simp only [mem_image,List.mem_toFinset,Nat.mem_bitIndices]
    constructor
    · rintro ⟨g,h,rfl⟩;exact (mem g).mpr h
    · intro h
      have k0 : k<144 := by
        by_contra no
        have f := Nat.testBit_lt_two_pow (small.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt no)))
        rw [h] at f
        cases f
      let g : Edge := (⟨k%12,by omega⟩,⟨k/12,by omega⟩)
      have rk : rank g=k := by dsimp [g,rank];omega
      exact ⟨g,(mem g).mp (show m.testBit (rank g)=true by simpa only [rk] using h),rk⟩
  unfold pop
  rw [←List.toFinset_card_of_nodup Nat.bitIndices_nodup,←s,card_image_of_injective _ rank_inj]

def rowW (c : Code) : ℕ := row ((wit c 0).1) ||| row ((wit c 1).1)
def colW (c : Code) : ℕ := col ((wit c 0).2) ||| col ((wit c 1).2)
def extraCount (d : Bool) (c : Code) : ℕ := pop (avail d c &&& rowW c)+pop (avail d c &&& colW c)
def mult (d : Bool) (c : Code) : ℕ :=
  let w:=wit c
  if (present d c).testBit (rank ((w 0).1,(w 1).2)) && (present d c).testBit (rank ((w 1).1,(w 0).2)) then 2 else 1
def cost (d : Bool) (c : Code) : ℕ := mult d c*rounded (extraCount d c)

theorem over_eq (d : Bool) (c : Code) : extraCount d c=excess (physical d) c := by
  have low (n : ℕ) : (avail d c &&& n)<2^144 := Nat.and_le_left.trans_lt (Nat.and_le_left.trans_lt (cross_lt d))
  unfold extraCount excess
  congr 1
  · apply pop_eq (low _);intro g
    simp only [hit_and,hit_free,rowW,hit_or,hit_row,mem_filter,witV,mem_image,Fin.exists_fin_two,mem_univ,true_and]
    tauto
  · apply pop_eq (low _);intro g
    simp only [hit_and,hit_free,colW,hit_or,hit_col,mem_filter,witW,mem_image,Fin.exists_fin_two,mem_univ,true_and]
    tauto

theorem mult_eq (d : Bool) (c : Code) : mult d c=cyc (cert (physical d) c).1 (wit c) := by
  have H (g : Edge) : (present d c).testBit (rank g)=true ↔ _ := hit_P d c g
  simp only [mult,cyc,Bool.and_eq_true,H]
theorem cost_eq (d : Bool) (c : Code) : cost d c=fee (physical d) c := by simp only [cost,fee,mult_eq,over_eq]

def groupFast (d : Bool) (e : Edge) : ℕ := ∑b∈children (listed d) e,cost d (e,b)
theorem group_eq (d : Bool) (e : Edge) : groupSum d e=groupFast d e := by
  simp only [groupSum,groupFast,cost_eq,lists]

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed.Bits
