module

public import Supplement.PhysicalUpperLineDenseLowTree

/-! Exhaustive depth-zero cylinders for the physical EL dense mask. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.Forest.EL
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

def mask : Finset Edge := {(4,0),(8,0),(10,0),(14,0),(16,0),(3,1),(9,1),(11,1),(15,1),(17,1),(0,2),(6,2),(10,2),(12,2),(16,2),(5,3),(7,3),(11,3),(13,3),(17,3),(2,4),(6,4),(8,4),(12,4),(14,4),(1,5),(7,5),(9,5),(13,5),(15,5),(2,6),(4,6),(14,6),(16,6),(3,7),(5,7),(15,7),(17,7),(0,8),(4,8),(12,8),(16,8),(1,9),(5,9),(13,9),(17,9),(0,10),(2,10),(12,10),(14,10),(1,11),(3,11),(13,11),(15,11),(2,12),(4,12),(8,12),(10,12),(3,13),(5,13),(9,13),(11,13),(0,14),(4,14),(6,14),(10,14),(1,15),(5,15),(7,15),(11,15),(0,16),(2,16),(6,16),(8,16),(1,17),(3,17),(7,17),(9,17)}

def half : Finset Edge := {(0,8),(0,14),(1,11),(1,17),(2,10),(2,16),(3,7),(3,13),(4,6),(4,12),(5,9),(5,15),(6,2),(6,14),(7,5),(7,17),(8,4),(8,16),(9,1),(9,13),(10,0),(10,12),(11,3),(11,15),(12,2),(12,8),(13,5),(13,11),(14,4),(14,10),(15,1),(15,7),(16,0),(16,6),(17,3),(17,9)}

def a0 : Finset Edge := ∅
def a1 : Finset Edge := insert (4,0) a0
def a2 : Finset Edge := insert (8,0) a1
def a3 : Finset Edge := insert (10,0) a2
def a4 : Finset Edge := insert (14,0) a3
def a5 : Finset Edge := insert (16,0) a4
def a6 : Finset Edge := insert (3,1) a5
def a7 : Finset Edge := insert (9,1) a6
def a8 : Finset Edge := insert (11,1) a7
def a9 : Finset Edge := insert (15,1) a8
def a10 : Finset Edge := insert (17,1) a9
def a11 : Finset Edge := insert (0,2) a10
def a12 : Finset Edge := insert (6,2) a11
def a13 : Finset Edge := insert (10,2) a12
def a14 : Finset Edge := insert (12,2) a13
def a15 : Finset Edge := insert (16,2) a14
def a16 : Finset Edge := insert (5,3) a15
def a17 : Finset Edge := insert (7,3) a16
def a18 : Finset Edge := insert (11,3) a17
def a19 : Finset Edge := insert (13,3) a18
def a20 : Finset Edge := insert (17,3) a19
def a21 : Finset Edge := insert (2,4) a20
def a22 : Finset Edge := insert (6,4) a21
def a23 : Finset Edge := insert (8,4) a22
def a24 : Finset Edge := insert (12,4) a23
def a25 : Finset Edge := insert (14,4) a24
def a26 : Finset Edge := insert (1,5) a25
def a27 : Finset Edge := insert (7,5) a26
def a28 : Finset Edge := insert (9,5) a27
def a29 : Finset Edge := insert (13,5) a28
def a30 : Finset Edge := insert (15,5) a29
def a31 : Finset Edge := insert (2,6) a30
def a32 : Finset Edge := insert (4,6) a31
def a33 : Finset Edge := insert (14,6) a32
def a34 : Finset Edge := insert (16,6) a33
def a35 : Finset Edge := insert (3,7) a34
def a36 : Finset Edge := insert (5,7) a35
def a37 : Finset Edge := insert (15,7) a36
def a38 : Finset Edge := insert (17,7) a37
def a39 : Finset Edge := insert (0,8) a38
def a40 : Finset Edge := insert (4,8) a39
def a41 : Finset Edge := insert (12,8) a40
def a42 : Finset Edge := insert (16,8) a41
def a43 : Finset Edge := insert (1,9) a42
def a44 : Finset Edge := insert (5,9) a43
def a45 : Finset Edge := insert (13,9) a44
def a46 : Finset Edge := insert (17,9) a45
def a47 : Finset Edge := insert (0,10) a46
def a48 : Finset Edge := insert (2,10) a47
def a49 : Finset Edge := insert (12,10) a48
def a50 : Finset Edge := insert (14,10) a49
def a51 : Finset Edge := insert (1,11) a50
def a52 : Finset Edge := insert (3,11) a51
def a53 : Finset Edge := insert (13,11) a52
def a54 : Finset Edge := insert (15,11) a53
def a55 : Finset Edge := insert (2,12) a54
def a56 : Finset Edge := insert (4,12) a55
def a57 : Finset Edge := insert (8,12) a56
def a58 : Finset Edge := insert (10,12) a57
def a59 : Finset Edge := insert (3,13) a58
def a60 : Finset Edge := insert (5,13) a59
def a61 : Finset Edge := insert (9,13) a60
def a62 : Finset Edge := insert (11,13) a61
def a63 : Finset Edge := insert (0,14) a62
def a64 : Finset Edge := insert (4,14) a63
def a65 : Finset Edge := insert (6,14) a64
def a66 : Finset Edge := insert (10,14) a65
def a67 : Finset Edge := insert (1,15) a66
def a68 : Finset Edge := insert (5,15) a67
def a69 : Finset Edge := insert (7,15) a68
def a70 : Finset Edge := insert (11,15) a69
def a71 : Finset Edge := insert (0,16) a70
def a72 : Finset Edge := insert (2,16) a71
def a73 : Finset Edge := insert (6,16) a72
def a74 : Finset Edge := insert (8,16) a73
def a75 : Finset Edge := insert (1,17) a74
def a76 : Finset Edge := insert (3,17) a75
def a77 : Finset Edge := insert (7,17) a76
def a78 : Finset Edge := insert (9,17) a77

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.Forest.EL
