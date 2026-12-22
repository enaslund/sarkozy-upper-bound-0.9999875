module

public import Supplement.SelectedUpperRowChecks00
public import Supplement.SelectedUpperRowChecks01
public import Supplement.SelectedUpperRowChecks02
public import Supplement.SelectedUpperRowChecks03
public import Supplement.SelectedUpperRowChecks04
public import Supplement.SelectedUpperRowChecks05
public import Supplement.SelectedUpperRowChecks06
public import Supplement.SelectedUpperRowChecks07
public import Supplement.SelectedUpperRowChecks08
public import Supplement.SelectedUpperRowChecks09

@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows

/-- Both layer conventions and all three physical fields in every band. -/
theorem checks (k : Fin 310) : Check k := by
  let block : Fin 10 := ⟨k.val / 31, by omega⟩
  let offset : Fin 31 := ⟨k.val % 31, Nat.mod_lt _ (by decide)⟩
  have atBlock (b : Fin 10) (j : Fin 31) :
      Check ⟨31*b.val+j.val, by omega⟩ := by
    fin_cases b
    · exact checks00 j
    · exact checks01 j
    · exact checks02 j
    · exact checks03 j
    · exact checks04 j
    · exact checks05 j
    · exact checks06 j
    · exact checks07 j
    · exact checks08 j
    · exact checks09 j
  have hk : (⟨31*block.val+offset.val, by omega⟩ : Fin 310) = k := by
    apply Fin.ext
    dsimp [block, offset]
    omega
  exact hk ▸ atBlock block offset

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
/-- In the matching field the two separate operator prices already fit the
published joint price in both layer conventions. -/
theorem matchingFieldPrices : ∀ (k : Fin 310) (ordinary : Bool),
    let v := (entry k).prices ordinary .E
    0 ≤ v.cF ∧ v.cE+v.cF ≤ v.joint := by decide +kernel

end Sarkozy.RecordInduction.UpperPrime.JointRows
