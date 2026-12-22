module

public import Supplement.PhysicalUpperLineDenseLowCollision
public import Supplement.PhysicalUpperLineDenseLowOldNonstar
public import Supplement.PhysicalUpperLineDenseHighPhysical

/-! Explicit remainder prices on the actual low-band chart laws, with existence
of the original joint law supplied by the proved selected-prime count. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low
open Finset Sarkozy.SpectralC Sarkozy.SpectralD.StarMatrix Sarkozy.Labellings Sarkozy.Recentering
open Sarkozy.Cuts Sarkozy.Extraction Sarkozy.PartV Sarkozy.PartVRecords
open WeakExtraction
variable {p : ℕ} [Fact p.Prime] {s : Bool}

theorem old_remainder (hp : P3≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (hn : (injLabellings (ZMod p) (G s)).Nonempty) (f g : (I → ZMod p) → ℝ) :
    |High.form (halfLaw hn) (fun x y=>Insertion.channelH (original s) x y-1-High.star (original s) x y) f g|≤
      (385080/(p:ℝ))*nrm (halfLaw hn) f*nrm (halfLaw hn) g := by
  let D := original s
  let μ := halfLaw hn
  have hp0 : 2^47≤p := (by decide : 2^47≤P3).trans hp
  have hn₂ := (PartVLaws.tailNonempty_explicit p w (PartVLaws.threshold_le_P3.trans (Nat.cast_le.mpr hp))).two .E .L
  have ns := old_nonstar (by omega : 2^46≤p) h3 w h4 hn₂ hn f g
  have col := collision_form hp0 h3 w hn D (by decide) (old_geometry s) f g
  rw [kernelForm_apply,←High.form_nested] at col
  have eq : (fun x y : I→ZMod p=>Insertion.channelH D x y-1-High.star D x y)=
      (fun x y=>nonstar D x y-collisionPart D x y) := by
    funext x y
    change Hdense _ x y-1-softStarPart _ x y=_
    rw [raw_expansion]
    ring
  change |High.form μ _ f g|≤_
  rw [eq,High.form_sub]
  exact (abs_sub _ _).trans ((add_le_add ns col).trans_eq (by dsimp [μ]; ring))

theorem component_collision (hp : P3≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (v : Fin 3) (a : Fin 4)
    (hn : (injLabellings (ZMod p) (G (isRL v))).Nonempty) (f g : (I → ZMod p) → ℝ) :
    |High.form (halfLaw hn) (collisionPart (component v a)) f g| ≤
      ((if isRL v then 17976 else 14712)/(p:ℝ))*nrm (halfLaw hn) f*nrm (halfLaw hn) g := by
  have c := collision_form ((by decide : 2^47≤P3).trans hp) h3 w hn (component v a)
    (show (if isRL v then 17856 else 14592)≤17856 by split <;> decide) (new_geometry v a) f g
  rw [High.form_nested,←kernelForm_apply]
  by_cases h : isRL v <;> norm_num [h] at c ⊢ <;> exact c

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low
