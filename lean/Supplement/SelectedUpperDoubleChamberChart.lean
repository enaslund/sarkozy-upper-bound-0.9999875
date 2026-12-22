module

public import Supplement.SelectedUpperDoubleChamberGeometry

/-! Integer coordinates used to check the two eighteen-site chamber certificates. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.DoubleChamber.Chart

def vertex (i : Fin 18) : Vertex :=
  ((i.val/2%3:ℕ), ⟨i.val/6,by omega⟩, ⟨i.val%2,Nat.mod_lt _ (by decide)⟩)

theorem mem_half (i : Fin 18) : vertex i ∈ baseCut.half := by
  revert i
  decide +kernel

theorem rank_bound : ∀ i : Site, siteRank i < 18 := by decide +kernel

def dec (i : Fin 18) : Site := ⟨vertex i,mem_half i⟩
def enc (i : Site) : Fin 18 := ⟨siteRank i,rank_bound i⟩

def siteEquiv : Site ≃ Fin 18 where
  toFun := enc
  invFun := dec
  left_inv := by change ∀ i,dec (enc i)=i; decide +kernel
  right_inv := by change ∀ i,enc (dec i)=i; decide +kernel

end Sarkozy.RecordInduction.UpperPrime.DoubleChamber.Chart
