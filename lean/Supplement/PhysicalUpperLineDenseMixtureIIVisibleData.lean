module

public import Supplement.PhysicalUpperLineDenseTables

/-! Integer/rational intermediates for the MixtureIIVisible signed star tests.
These are the singleton difference and both higher-star Grams. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.MixtureIIVisible
open Nine.Soft

def singleton : PSD.Table 12 :=
  #v[#v[0,0,1,0,0,0,0,0,0,0,(538529/1250000),0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,(538529/1250000),0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0]]

def symmetric : PSD.Table 12 :=
  #v[#v[(2864895451523/6250000000000),0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,(2864895451523/6250000000000),0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,(290013483841/1562500000000),0],#v[0,0,0,0,0,0,0,0,0,0,0,0]]

def skew : PSD.Table 12 :=
  #v[#v[(2864895451523/6250000000000),0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,(2864895451523/6250000000000),0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0],#v[0,0,0,0,0,0,0,0,0,0,0,0]]

def leaves (a : Bool) : PSD.Table 12 := if a then skew else symmetric

theorem delta_checked : ∀ i j,PSD.entry singleton i j=(cached 1 true).delta i j := by decide +kernel

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.MixtureIIVisible
