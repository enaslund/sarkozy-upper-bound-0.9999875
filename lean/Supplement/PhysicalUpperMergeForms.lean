module

public import Supplement.PhysicalUpperRecords

/-! Bounds before emission for a change of two-layer law. They can also be used
after a relabelling whose two half permutations differ. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair

open Sarkozy.PartV Sarkozy.UpperComparison Sarkozy.Recentering Sarkozy.Structured

variable {ι : Type} [Fintype ι] [DecidableEq ι] (pr : ι → ℕ) [∀ i, Fact (pr i).Prime]
  (hne : UpperNonempty pr) (t : PType × PType)

structure FullBounds (law : FiniteLaw (t.1.field.Obj × t.2.field.Obj × Fin 2 → BlockLabel pr))
    (r cs ca : ℝ) : Prop where
  sym : ∀ f g, |(recChangeForm pr hne t law f g + recChangeForm pr hne t law g f)/2| ≤
    cs*r*mnrm (recHalf pr hne t) (recU pr hne t) f*mnrm (recHalf pr hne t) (recU pr hne t) g
  skew : ∀ f g, |(recChangeForm pr hne t law f g - recChangeForm pr hne t law g f)/2| ≤
    ca*r*mnrm (recHalf pr hne t) (recU pr hne t) f*mnrm (recHalf pr hne t) (recU pr hne t) g

theorem FullBounds.unsigned {law r cs ca} (h : FullBounds pr hne t law r cs ca) (f g) :
    |recChangeForm pr hne t law f g| ≤
      (cs+ca)*r*mnrm (recHalf pr hne t) (recU pr hne t) f*mnrm (recHalf pr hne t) (recU pr hne t) g := by
  let a := recChangeForm pr hne t law f g
  let b := recChangeForm pr hne t law g f
  have eq : a=(a+b)/2+(a-b)/2 := by ring
  calc |a| = |(a+b)/2+(a-b)/2| := congrArg abs eq
       _ ≤ _ := (abs_add_le ..).trans ((add_le_add (h.sym f g) (h.skew f g)).trans_eq (by ring))

end Sarkozy.RecordInduction.UpperRepair
