module

public import Supplement.PhysicalUpperLineDenseLowELGroup00
public import Supplement.PhysicalUpperLineDenseLowELGroup01
public import Supplement.PhysicalUpperLineDenseLowELGroup02
public import Supplement.PhysicalUpperLineDenseLowELGroup03
public import Supplement.PhysicalUpperLineDenseLowELGroup04
public import Supplement.PhysicalUpperLineDenseLowELGroup05
public import Supplement.PhysicalUpperLineDenseLowELGroup06
public import Supplement.PhysicalUpperLineDenseLowELGroup07
public import Supplement.PhysicalUpperLineDenseLowELGroup08
public import Supplement.PhysicalUpperLineDenseLowELGroup09
public import Supplement.PhysicalUpperLineDenseLowELGroup10
public import Supplement.PhysicalUpperLineDenseLowELGroup11
public import Supplement.PhysicalUpperLineDenseLowELGroup12
public import Supplement.PhysicalUpperLineDenseLowELGroup13
public import Supplement.PhysicalUpperLineDenseLowELGroup14
public import Supplement.PhysicalUpperLineDenseLowELGroup15
public import Supplement.PhysicalUpperLineDenseLowELGroup16
public import Supplement.PhysicalUpperLineDenseLowELGroup17
public import Supplement.PhysicalUpperLineDenseLowELGroup18
public import Supplement.PhysicalUpperLineDenseLowELGroup19

/-! Exhaustive depth-zero cylinders for the physical EL dense mask. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.Forest.EL
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

def tail78 : Tree := .star
theorem good78 : tail78.check half mask ∅ a78=true := by decide +kernel

def tail77 : Tree := .fork (9,17) tail78 g77
theorem good77 : tail77.check half mask ∅ a77=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good78⟩,check77⟩

def tail76 : Tree := .fork (7,17) tail77 g76
theorem good76 : tail76.check half mask ∅ a76=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good77⟩,check76⟩

def tail75 : Tree := .fork (3,17) tail76 g75
theorem good75 : tail75.check half mask ∅ a75=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good76⟩,check75⟩

def tail74 : Tree := .fork (1,17) tail75 g74
theorem good74 : tail74.check half mask ∅ a74=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good75⟩,check74⟩

def tail73 : Tree := .fork (8,16) tail74 g73
theorem good73 : tail73.check half mask ∅ a73=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good74⟩,check73⟩

def tail72 : Tree := .fork (6,16) tail73 g72
theorem good72 : tail72.check half mask ∅ a72=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good73⟩,check72⟩

def tail71 : Tree := .fork (2,16) tail72 g71
theorem good71 : tail71.check half mask ∅ a71=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good72⟩,check71⟩

def tail70 : Tree := .fork (0,16) tail71 g70
theorem good70 : tail70.check half mask ∅ a70=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good71⟩,check70⟩

def tail69 : Tree := .fork (11,15) tail70 g69
theorem good69 : tail69.check half mask ∅ a69=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good70⟩,check69⟩

def tail68 : Tree := .fork (7,15) tail69 g68
theorem good68 : tail68.check half mask ∅ a68=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good69⟩,check68⟩

def tail67 : Tree := .fork (5,15) tail68 g67
theorem good67 : tail67.check half mask ∅ a67=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good68⟩,check67⟩

def tail66 : Tree := .fork (1,15) tail67 g66
theorem good66 : tail66.check half mask ∅ a66=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good67⟩,check66⟩

def tail65 : Tree := .fork (10,14) tail66 g65
theorem good65 : tail65.check half mask ∅ a65=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good66⟩,check65⟩

def tail64 : Tree := .fork (6,14) tail65 g64
theorem good64 : tail64.check half mask ∅ a64=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good65⟩,check64⟩

def tail63 : Tree := .fork (4,14) tail64 g63
theorem good63 : tail63.check half mask ∅ a63=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good64⟩,check63⟩

def tail62 : Tree := .fork (0,14) tail63 g62
theorem good62 : tail62.check half mask ∅ a62=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good63⟩,check62⟩

def tail61 : Tree := .fork (11,13) tail62 g61
theorem good61 : tail61.check half mask ∅ a61=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good62⟩,check61⟩

def tail60 : Tree := .fork (9,13) tail61 g60
theorem good60 : tail60.check half mask ∅ a60=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good61⟩,check60⟩

def tail59 : Tree := .fork (5,13) tail60 g59
theorem good59 : tail59.check half mask ∅ a59=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good60⟩,check59⟩

def tail58 : Tree := .fork (3,13) tail59 g58
theorem good58 : tail58.check half mask ∅ a58=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good59⟩,check58⟩

def tail57 : Tree := .fork (10,12) tail58 g57
theorem good57 : tail57.check half mask ∅ a57=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good58⟩,check57⟩

def tail56 : Tree := .fork (8,12) tail57 g56
theorem good56 : tail56.check half mask ∅ a56=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good57⟩,check56⟩

def tail55 : Tree := .fork (4,12) tail56 g55
theorem good55 : tail55.check half mask ∅ a55=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good56⟩,check55⟩

def tail54 : Tree := .fork (2,12) tail55 g54
theorem good54 : tail54.check half mask ∅ a54=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good55⟩,check54⟩

def tail53 : Tree := .fork (15,11) tail54 g53
theorem good53 : tail53.check half mask ∅ a53=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good54⟩,check53⟩

def tail52 : Tree := .fork (13,11) tail53 g52
theorem good52 : tail52.check half mask ∅ a52=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good53⟩,check52⟩

def tail51 : Tree := .fork (3,11) tail52 g51
theorem good51 : tail51.check half mask ∅ a51=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good52⟩,check51⟩

def tail50 : Tree := .fork (1,11) tail51 g50
theorem good50 : tail50.check half mask ∅ a50=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good51⟩,check50⟩

def tail49 : Tree := .fork (14,10) tail50 g49
theorem good49 : tail49.check half mask ∅ a49=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good50⟩,check49⟩

def tail48 : Tree := .fork (12,10) tail49 g48
theorem good48 : tail48.check half mask ∅ a48=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good49⟩,check48⟩

def tail47 : Tree := .fork (2,10) tail48 g47
theorem good47 : tail47.check half mask ∅ a47=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good48⟩,check47⟩

def tail46 : Tree := .fork (0,10) tail47 g46
theorem good46 : tail46.check half mask ∅ a46=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good47⟩,check46⟩

def tail45 : Tree := .fork (17,9) tail46 g45
theorem good45 : tail45.check half mask ∅ a45=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good46⟩,check45⟩

def tail44 : Tree := .fork (13,9) tail45 g44
theorem good44 : tail44.check half mask ∅ a44=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good45⟩,check44⟩

def tail43 : Tree := .fork (5,9) tail44 g43
theorem good43 : tail43.check half mask ∅ a43=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good44⟩,check43⟩

def tail42 : Tree := .fork (1,9) tail43 g42
theorem good42 : tail42.check half mask ∅ a42=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good43⟩,check42⟩

def tail41 : Tree := .fork (16,8) tail42 g41
theorem good41 : tail41.check half mask ∅ a41=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good42⟩,check41⟩

def tail40 : Tree := .fork (12,8) tail41 g40
theorem good40 : tail40.check half mask ∅ a40=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good41⟩,check40⟩

def tail39 : Tree := .fork (4,8) tail40 g39
theorem good39 : tail39.check half mask ∅ a39=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good40⟩,check39⟩

def tail38 : Tree := .fork (0,8) tail39 g38
theorem good38 : tail38.check half mask ∅ a38=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good39⟩,check38⟩

def tail37 : Tree := .fork (17,7) tail38 g37
theorem good37 : tail37.check half mask ∅ a37=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good38⟩,check37⟩

def tail36 : Tree := .fork (15,7) tail37 g36
theorem good36 : tail36.check half mask ∅ a36=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good37⟩,check36⟩

def tail35 : Tree := .fork (5,7) tail36 g35
theorem good35 : tail35.check half mask ∅ a35=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good36⟩,check35⟩

def tail34 : Tree := .fork (3,7) tail35 g34
theorem good34 : tail34.check half mask ∅ a34=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good35⟩,check34⟩

def tail33 : Tree := .fork (16,6) tail34 g33
theorem good33 : tail33.check half mask ∅ a33=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good34⟩,check33⟩

def tail32 : Tree := .fork (14,6) tail33 g32
theorem good32 : tail32.check half mask ∅ a32=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good33⟩,check32⟩

def tail31 : Tree := .fork (4,6) tail32 g31
theorem good31 : tail31.check half mask ∅ a31=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good32⟩,check31⟩

def tail30 : Tree := .fork (2,6) tail31 g30
theorem good30 : tail30.check half mask ∅ a30=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good31⟩,check30⟩

def tail29 : Tree := .fork (15,5) tail30 g29
theorem good29 : tail29.check half mask ∅ a29=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good30⟩,check29⟩

def tail28 : Tree := .fork (13,5) tail29 g28
theorem good28 : tail28.check half mask ∅ a28=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good29⟩,check28⟩

def tail27 : Tree := .fork (9,5) tail28 g27
theorem good27 : tail27.check half mask ∅ a27=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good28⟩,check27⟩

def tail26 : Tree := .fork (7,5) tail27 g26
theorem good26 : tail26.check half mask ∅ a26=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good27⟩,check26⟩

def tail25 : Tree := .fork (1,5) tail26 g25
theorem good25 : tail25.check half mask ∅ a25=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good26⟩,check25⟩

def tail24 : Tree := .fork (14,4) tail25 g24
theorem good24 : tail24.check half mask ∅ a24=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good25⟩,check24⟩

def tail23 : Tree := .fork (12,4) tail24 g23
theorem good23 : tail23.check half mask ∅ a23=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good24⟩,check23⟩

def tail22 : Tree := .fork (8,4) tail23 g22
theorem good22 : tail22.check half mask ∅ a22=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good23⟩,check22⟩

def tail21 : Tree := .fork (6,4) tail22 g21
theorem good21 : tail21.check half mask ∅ a21=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good22⟩,check21⟩

def tail20 : Tree := .fork (2,4) tail21 g20
theorem good20 : tail20.check half mask ∅ a20=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good21⟩,check20⟩

def tail19 : Tree := .fork (17,3) tail20 g19
theorem good19 : tail19.check half mask ∅ a19=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good20⟩,check19⟩

def tail18 : Tree := .fork (13,3) tail19 g18
theorem good18 : tail18.check half mask ∅ a18=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good19⟩,check18⟩

def tail17 : Tree := .fork (11,3) tail18 g17
theorem good17 : tail17.check half mask ∅ a17=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good18⟩,check17⟩

def tail16 : Tree := .fork (7,3) tail17 g16
theorem good16 : tail16.check half mask ∅ a16=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good17⟩,check16⟩

def tail15 : Tree := .fork (5,3) tail16 g15
theorem good15 : tail15.check half mask ∅ a15=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good16⟩,check15⟩

def tail14 : Tree := .fork (16,2) tail15 g14
theorem good14 : tail14.check half mask ∅ a14=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good15⟩,check14⟩

def tail13 : Tree := .fork (12,2) tail14 g13
theorem good13 : tail13.check half mask ∅ a13=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good14⟩,check13⟩

def tail12 : Tree := .fork (10,2) tail13 g12
theorem good12 : tail12.check half mask ∅ a12=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good13⟩,check12⟩

def tail11 : Tree := .fork (6,2) tail12 g11
theorem good11 : tail11.check half mask ∅ a11=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good12⟩,check11⟩

def tail10 : Tree := .fork (0,2) tail11 g10
theorem good10 : tail10.check half mask ∅ a10=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good11⟩,check10⟩

def tail9 : Tree := .fork (17,1) tail10 g9
theorem good9 : tail9.check half mask ∅ a9=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good10⟩,check9⟩

def tail8 : Tree := .fork (15,1) tail9 g8
theorem good8 : tail8.check half mask ∅ a8=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good9⟩,check8⟩

def tail7 : Tree := .fork (11,1) tail8 g7
theorem good7 : tail7.check half mask ∅ a7=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good8⟩,check7⟩

def tail6 : Tree := .fork (9,1) tail7 g6
theorem good6 : tail6.check half mask ∅ a6=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good7⟩,check6⟩

def tail5 : Tree := .fork (3,1) tail6 g5
theorem good5 : tail5.check half mask ∅ a5=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good6⟩,check5⟩

def tail4 : Tree := .fork (16,0) tail5 g4
theorem good4 : tail4.check half mask ∅ a4=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good5⟩,check4⟩

def tail3 : Tree := .fork (14,0) tail4 g3
theorem good3 : tail3.check half mask ∅ a3=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good4⟩,check3⟩

def tail2 : Tree := .fork (10,0) tail3 g2
theorem good2 : tail2.check half mask ∅ a2=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good3⟩,check2⟩

def tail1 : Tree := .fork (8,0) tail2 g1
theorem good1 : tail1.check half mask ∅ a1=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good2⟩,check1⟩

def tail0 : Tree := .fork (4,0) tail1 g0
theorem good0 : tail0.check half mask ∅ a0=true := by
  change (_ && _ && _) = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,good1⟩,check0⟩

theorem total : tail0.price=1911095 := by decide +kernel

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.Forest.EL
