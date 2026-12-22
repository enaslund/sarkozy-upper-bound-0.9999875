module

public import Supplement.PhysicalEnvelopeIdentificationRawLaw
public import Sarkozy.F7Repair.TailOneWay

/-! Both raw half-marginal density errors for the twelve-query tail graphs. -/
@[expose] public section

namespace Sarkozy.RecordInduction.TailIdentification

open Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.PartVRecords Sarkozy.Labellings Sarkozy.F7Repair Sarkozy.TailPrices Sarkozy.UpperComparison

/-- For each changed record and each layer, the discrepancy from the old marginal
is at most the density allowance fineU(p) times the raw density,
pointwise on all half labellings (including zero-density labellings). -/
theorem raw_layer_density {p : ℕ} [Fact p.Prime] (t : PType × PType) (φ : t.1.Pat × t.2.Pat)
    (hW : WeilBound (ZMod p)) (hp : (81*10^12 : ℝ) ≤ p) (h4 : (2:ℝ)^512 ≤ p)
    (hc : paperFate (true,⟨t,φ⟩) = .changed) (hne : TailNonempty p)
    (k : Fin 2) (x : t.1.field.Obj × t.2.field.Obj → ZMod p) :
    |((tailOld p hne t).map (fun y => layerOf y k)).weight x -
      ((rawLaw t φ hW hp hc).map (fun y => layerOf y k)).weight x| ≤
      fineU p * ((rawLaw t φ hW hp hc).map (fun y => layerOf y k)).weight x := by
  have hq : (2:ℝ)^512 ≤ Fintype.card (ZMod p) := by rwa [ZMod.card]
  have h1 := layer_density_fine hW (fieldGraph t.1.field t.2.field (Fin 2)) (rawGraph t φ)
    (hne.two _ _) (raw_nonempty t φ hW hp hc) k
    (fun y => (feasible_layerSet_iff _ _ _ k y).symm) hq (card_two_le _ _) x
  have h2 := layer_density_fine hW (rawGraph t φ) (fieldGraph t.1.field t.2.field (Fin 2))
    (raw_nonempty t φ hW hp hc) (hne.two _ _) k
    (fun y => feasible_layerSet_iff _ _ _ k y) hq (card_two_le _ _) x
  have hR : 1 ≤ fineR (Fintype.card (ZMod p)) ^ 144 := one_le_pow₀ (fineR_ge_one _)
  have h := abs_sub_le_of_two_sided h1 h2 hR ((FiniteLaw.nonneg _) x)
  change _ ≤ fineU p * _
  rw [← show fineU (Fintype.card (ZMod p)) = fineU p by rw [ZMod.card]]
  exact h

end Sarkozy.RecordInduction.TailIdentification
