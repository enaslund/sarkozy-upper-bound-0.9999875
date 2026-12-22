module

public import Supplement.SelectedUpperRowLayerCycleRemainder
public import Sarkozy.JointRows.RawIndicator

/-! The physical directed three-cycle is the six signed cross constraints
of the expansion. Its raw kernel is symmetric, and its induced product
weight is exactly constant on the true accepting fibre. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerCycles
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.ExtractionK Sarkozy.Labellings
variable {p : ℕ} [Fact p.Prime]

theorem rows_iff (b : Y p) (t : Fin 2) (x : T p) : x∈rows b t ↔ Row b t x := by
  simp [rows,Fintype.mem_piFinset,allowed,Row]

private theorem adjacent (i : Fin 3) :
    sign i (next i)=1 ∧ sign (next i) i= -1 ∧
      (i,next i)∈Coll.pairSet sign ∧ (next i,i)∈Coll.pairSet sign := by revert i;decide

theorem compatible_iff (x y : T p) : Coll.Compatible sign x y ↔ Void x y ∧ Link x y := by
  refine and_congr_right fun _=>?_
  constructor
  · intro h i
    obtain ⟨a,b,c,d⟩ := adjacent i
    have lo := h (i,next i) c
    have hi := h (next i,i) d
    simp only [a,b,Int.cast_one,one_mul,Int.cast_neg,neg_mul] at lo hi
    refine ⟨lo,?_⟩
    unfold edge
    convert hi using 2; ring
  · intro L
    rintro ⟨i,j⟩ he
    have alt : j=next i ∨ i=next j := (by decide : ∀ (i j : Fin 3),(i,j)∈Coll.pairSet sign → j=next i ∨ i=next j) i j he
    rcases alt with rfl|rfl
    · simpa only [edge,(adjacent i).1,Int.cast_one,one_mul] using (L i).1
    · simp only [(adjacent j).2.1,Int.cast_neg,Int.cast_one,neg_mul,one_mul]
      have h := (L j).2
      unfold edge at h
      convert h using 2; ring

theorem raw_swap (x y : T p) : Coll.rawKer sign x y=Coll.rawKer sign y x := by
  have E : Coll.Compatible sign x y ↔ Coll.Compatible sign y x := by
    rw [compatible_iff,compatible_iff]
    constructor <;> rintro ⟨V,E⟩ <;> exact ⟨fun i j=>Ne.symm (V j i),fun j=>⟨(E j).2,(E j).1⟩⟩
  simp only [Coll.rawKer_indicator _ signs]
  by_cases h : Coll.Compatible sign x y
  · simp [h,E.mp h]
  · simp [h,mt E.mpr h]

open Classical in
theorem raw_weight (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p)
    (hb : Function.Injective (fun v : Fin 2×Fin 3=>b v.1 v.2)) (t : Fin 2) (x y : T p) :
    (ref hp h3 W b hb t).weight x*(ref hp h3 W b hb t).weight y*Coll.rawKer sign x y =
    if Part b t x y then ((rows b t).card:ℝ)⁻¹^2*64 else 0 := by
  simp only [ref_uniform,Coll.rawKer_indicator _ signs,compatible_iff,rows_iff]
  rw [show (Coll.pairSet sign).card=6 by decide, show (2:ℝ)^6=64 by norm_num]
  split_ifs <;> simp_all [Part,pow_two]

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerCycles
