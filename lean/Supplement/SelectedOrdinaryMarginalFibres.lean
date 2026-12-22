module

public import Supplement.SelectedOrdinaryMarginalData
public import Supplement.SelectedOrdinaryJointMovingCells

public import Supplement.SelectedOrdinaryMarginalPrime

/-! Each remaining exterior label is uniform on its actual four-pin cell after deleting the other eleven labels. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Marginal
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.ExtractionK Sarkozy.Labellings
variable {p : ℕ} [Fact p.Prime]

def avoid (x : Flat p) (i : I) := (univ.erase i).image x
def fibre (b x : Flat p) (i : I) := A b i \ avoid x i
def excluded (b x : Flat p) (i : I) := M b ∪ avoid x i

omit [Fact p.Prime] in
theorem avoid_card (x : Flat p) (i : I) : (avoid x i).card≤11 := by
  apply card_image_le.trans
  rw [card_erase_of_mem (mem_univ _)]
  decide

omit [Fact p.Prime] in
theorem excluded_card (b x : Flat p) (i : I) : (excluded b x i).card≤23 :=
  (card_union_le ..).trans (Nat.add_le_add (cap b) (avoid_card x i))

set_option maxHeartbeats 1500000 in
open Classical in
theorem fibre_formula {b : Flat p} (hb : Function.Injective b) (x : Flat p) (i : I) :
    fibre b x i=univ.filter fun z=> z∉excluded b x i ∧
      ∀k, quadraticChar (ZMod p) ((Trace.orient hb i k:ZMod p)*(z-Trace.root hb i k))=1 := by
  rw [fibre,Trace.cell_cond hb i,excluded]
  ext z
  simp only [mem_sdiff,mem_filter,mem_univ,true_and,mem_union,not_or]
  exact ⟨fun ⟨⟨a,b⟩,c⟩=>⟨⟨a,c⟩,b⟩,fun ⟨⟨a,c⟩,b⟩=>⟨⟨a,b⟩,c⟩⟩

theorem fibre_size (hp : floor≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)
    (x : Flat p) (i : I) :
    (fibre b x i).Nonempty ∧ (p:ℝ)/16/(fibre b x i).card≤1000000001/1000000000 := by
  have ca : (A b i).card≤(fibre b x i).card+11 :=
    (card_le_card_sdiff_add_card (s:=A b i) (t:=avoid x i)).trans (Nat.add_le_add_left (avoid_card x i) _)
  have cr : ((A b i).card:ℝ)≤(fibre b x i).card+11 := by exact_mod_cast ca
  have old := (abs_le.mp (old_counts W hb i)).1
  have R := mul_le_mul_of_nonneg_right (floor_sqrt hp) (Real.sqrt_nonneg (p:ℝ))
  rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at R
  have big : (10:ℝ)^24≤p := by exact_mod_cast hp
  have bound : (p:ℝ)/16≤(1000000001/1000000000)*(fibre b x i).card := by linarith only [R,old,cr,big]
  have pos : (0:ℝ)<(fibre b x i).card := by linarith only [bound,big]
  exact ⟨card_pos.mp (by exact_mod_cast pos),(div_le_iff₀ pos).mpr bound⟩

theorem row_good (b x : Flat p) : x∈S b ↔ Function.Injective x ∧ ∀i,x i∈A b i := by
  change x∈pinLab (M b) (pins b) ↔ _
  rw [strict]
  simp only [Coll.strictSet,mem_filter,mem_univ,true_and]

theorem fibre_mem {b x : Flat p} {i : I} {v : ZMod p} (h : Function.update x i v∈S b) (z : ZMod p) :
    Function.update x i z∈S b ↔ z∈fibre b x i := by
  obtain ⟨inj,ok⟩:=(row_good ..).mp h
  rw [row_good,fibre,mem_sdiff]
  constructor
  · rintro ⟨inj',range'⟩
    refine ⟨by simpa only [Function.update_self] using range' i,?_⟩
    intro m
    obtain ⟨j,jm,eq⟩:=mem_image.mp m
    have ne := (mem_erase.mp jm).1
    have bad : Function.update x i z j=Function.update x i z i := by simpa only [Function.update_of_ne ne,Function.update_self] using eq
    exact ne (inj' bad)
  · rintro ⟨zi,n⟩
    have sep (j : I) (ne : j≠i) : x j≠z := fun eq=>n (mem_image.mpr ⟨j,mem_erase.mpr ⟨ne,mem_univ _⟩,eq⟩)
    constructor
    · intro j k e
      by_cases a : j=i <;> by_cases d : k=i
      · exact a.trans d.symm
      · subst j;simp only [Function.update_self,Function.update_of_ne d] at e;exact (sep k d e.symm).elim
      · subst k;simp only [Function.update_self,Function.update_of_ne a] at e;exact (sep j a e).elim
      · exact inj (by simpa only [Function.update_of_ne a,Function.update_of_ne d] using e)
    · intro j
      by_cases a : j=i
      · simpa only [a,Function.update_self] using zi
      · simpa only [Function.update_of_ne a] using ok j

theorem fibre_sum (hp : floor≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)
    (x : Flat p) (i : I) {v : ZMod p} (good : Function.update x i v∈S b) (f : ZMod p→ℝ) :
    (∑z,(Base.law (floor_low hp) W hb).weight (Function.update x i z)*f z)=((S b).card:ℝ)⁻¹*∑z∈fibre b x i,f z := by
  classical
  have wt (z : ZMod p) : (Base.law (floor_low hp) W hb).weight (Function.update x i z)=
      if z∈fibre b x i then ((S b).card:ℝ)⁻¹ else 0 := by
    change (if Function.update x i z ∈S b then _ else 0)=_
    simp only [fibre_mem good]
  simp only [wt,ite_mul,zero_mul,←sum_filter,filter_mem_eq_inter,univ_inter,mul_sum]

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Marginal
