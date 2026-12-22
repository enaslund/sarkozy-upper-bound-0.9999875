module

public import Supplement.SelectedUpperLL10Geometry

/-! Row-major integer coordinates for the actual eighteen-site LL10 half. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.LL10.Chart

def vertex (i : Fin 18) : ZMod 6 × ZMod 6 × Unit :=
  ((i.val/6:ℕ),(i.val%6:ℕ),())

theorem mem_half (i : Fin 18) : vertex i ∈ D.cut.half := by
  apply (PartVLaws.FieldGraphs.mem_chamberHalf .L Unit (vertex i)).mpr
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

end Sarkozy.RecordInduction.UpperPrime.LL10.Chart
