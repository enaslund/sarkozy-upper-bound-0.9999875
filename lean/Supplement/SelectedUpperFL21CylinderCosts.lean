module

public import Supplement.SelectedUpperFL21CylinderGeometry
public import Supplement.SelectedUpperDoubleChamberOccupancy

/-! Exposure and occupancy prices for every candidate free-edge cover in the FL21 certificate. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.DoubleChamber.FL21

open Finset Sarkozy.Labellings Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.SpectralD

set_option synthInstance.maxSize 8192

theorem exposure (r : Data) :
    cmpEx (DoubleChamber.data .fl).halfGraph (F r) (witV (W r)) (witW (W r)) (X r) (Y r) = fee r := by
  have masked (s : Finset Idx) (g : Edge → Prop) [DecidablePred g] (q : Idx → Bool)
      (h : ∀ k, g (edgeAt k) ↔ q k) :
      ((s.image edgeAt).filter g).card = (s.filter fun k => q k).card := by
    rw [filter_image,card_image_of_injective _ edge_inj]
    exact congrArg Finset.card (filter_congr fun k _ => h k)
  have innerC (g : Edge → Prop) [DecidablePred g] (q : Fin 36 → Bool)
      (h : ∀ t, g (internalAt t) ↔ q t) :
      ((DoubleChamber.data .fl).halfGraph.E.filter g).card = (univ.filter fun t => q t).card := by
    rw [half_eq,filter_image,card_image_of_injective _ internal_inj]
    exact congrArg Finset.card (filter_congr fun t _ => h t)
  have split (b : Idx → Bool) :
      ((univ.filter (fun k => alive r k)).filter (fun k => b k)).card =
        (univ.filter (fun k => alive r k && b k)).card := by
    congr 1
    ext j
    simp
  unfold cmpEx fee edgesIn edgesBetween
  rw [free_edges]
  change _+_+(_+_)+(_+_) = _+_+(_+_)+(_+_)
  refine congrArg₂ (·+·) (congrArg₂ (·+·) (congrArg₂ (·+·) ?_ ?_) (congrArg₂ (·+·) ?_ ?_)) (congrArg₂ (·+·) ?_ ?_)
  · exact (masked _ _ _ (fun k => wit_left r (left k))).trans (split _)
  · exact (masked _ _ _ (fun k => wit_right r (right k))).trans (split _)
  · apply innerC
    intro t
    rw [Bool.and_eq_true]
    exact and_congr (wit_left r _) (wit_left r _)
  · apply innerC
    intro t
    rw [Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true]
    exact or_congr (and_congr (wit_left r _) (site_mem _ _)) (and_congr (site_mem _ _) (wit_left r _))
  · apply innerC
    intro t
    rw [Bool.and_eq_true]
    exact and_congr (wit_right r _) (wit_right r _)
  · apply innerC
    intro t
    rw [Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true]
    exact or_congr (and_congr (wit_right r _) (site_mem _ _)) (and_congr (site_mem _ _) (wit_right r _))

set_option synthInstance.maxSize 8192

theorem occupancy (r : Data) :
    cmpOc (DoubleChamber.data .fl).halfGraph (F r) (witV (W r)) (witW (W r)) (X r) (Y r) ≤ 73728 := by
  apply cylinder_occupancy
  rw [← DoubleChamber.cross_eq, cross_eq]
  exact sdiff_subset

end Sarkozy.RecordInduction.UpperPrime.DoubleChamber.FL21
