module

public import Supplement.SelectedUpperRowLayerCycleClosing
public import Supplement.SelectedUpperRowLayerCycleMoments

/-! The reserved layer-field matching form at the actual selected price,
with the three-site correlation proved on the physical pin supports. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerCycles
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.FiveType.TwoCoord Sarkozy.PartV Sarkozy.PartVLaws
open Sarkozy.JointRows Sarkozy.Labellings Sarkozy.UpperRecords Sarkozy.BlockRows Sarkozy.BlockInputs Sarkozy.Peyre
variable {p : ℕ} [Fact p.Prime]

theorem three_site (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) : ThreeSite p := by
  classical
  intro b hb t hn
  let N : ℝ := (rows b t).card
  let C : ℝ := (fibre b t).card
  have A : 0<N := by
    obtain ⟨x,y⟩ := hn
    have H := (mem_filter.mp y).2
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨x.1,(rows_iff b t x.1).mpr H.1⟩)
  have B : 0<C := Nat.cast_pos.mpr hn.card_pos
  let Z := N⁻¹^2*64*C
  apply corr_of_data hp h3 W b hb t hn Z (by dsimp [Z];positivity) _ _ raw_swap (first_moments hp h3 W b hb t)
  · intro x y;rw [raw_weight hp h3 W b hb t x y,part_weight]
    split
    next _ => change N⁻¹^2*64=Z*C⁻¹;dsimp only [Z];field_simp
    next _ => exact (mul_zero _).symm
  · intro x hx
    have hx' : x∈rows b t := by by_contra n;exact hx ((ref_uniform hp h3 W b hb t x).trans (ite_eq_right n))
    exact raw_row hp h3 W b hb t x ((rows_iff b t x).mp hx')

theorem selected_matching (k : Fin 310) (lo : (bandOf k).1≤p) (h3 : p%4=3) (W : WeilBound (ZMod p))
    (n : TailNonempty p) (b : X p) (hb : (nuOf (E n)).weight b≠0) :
    FormBound (nubOf (E n) b) (matchCov (kernelOf (E n) (E n) b))
      (min (((entry k).prices false .L).cE:ℝ) ((bandRes k .L).h:ℝ)*(√(p:ℝ))⁻¹) :=
  physical_matching k lo h3 W (three_site ((RowFoldE.band_prices k).1.trans lo) h3 W) n b hb

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerCycles
