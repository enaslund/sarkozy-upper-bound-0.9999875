module

public import Supplement.PhysicalUpperLineDenseTables

/-! Integer/rational intermediates for the MixtureIVisible signed star tests.
These are the singleton difference and both higher-star Grams. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.MixtureIVisible
open Nine.Soft

def singleton : PSD.Table 12 :=
  #v[#v[0,0,1,0,0,0,0,0,0,0,(21/50),0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,(21/50),0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0]]

def symmetric : PSD.Table 12 :=
  #v[#v[(4623/10000),0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,(4623/10000),0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,(441/2500),0],#v[0,0,0,0,0,0,0,0,0,0,0,0]]

def skew : PSD.Table 12 :=
  #v[#v[(4623/10000),0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,(4623/10000),0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0]]

def leaves (a : Bool) : PSD.Table 12 := if a then skew else symmetric

theorem delta_checked : ∀ i j,PSD.entry singleton i j=(cached 0 true).delta i j := by decide +kernel

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.MixtureIVisible
