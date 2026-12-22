module

public import Supplement.SelectedUpperFFGeometry
public import Sarkozy.F3Kernel.Components

/-! A partition of all FF22 nonstar monomials into 161 disjoint cylinders.
Each row gives the present and absent edge masks, two witness edges, the
two vertex-cover masks, the exposure, and an integer ceiling for twice
the square root of the power of two contributed by the exposure.
Edge and site positions are zero-based. -/
@[expose] public section

namespace Sarkozy.RecordInduction.UpperPrime.FF.Certificate

open Finset Sarkozy.Labellings Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.SpectralD

abbrev Site := D.cut.Half
abbrev Edge := Site × Site
abbrev Row := Fin 161

def site (i : Fin 9) : Site :=
  ⟨(⟨i.val / 3,by omega⟩,⟨i.val % 3,by omega⟩,0), (BlockAdapter.mem_upHalf _ _ _).mpr rfl⟩

def edgeList : Vector (Fin 9 × Fin 9) 18 :=
  #v[(6,1), (5,6), (1,6), (6,5), (5,0), (7,2),
    (3,2), (0,5), (2,3), (8,3), (8,1), (2,7),
    (3,8), (1,8), (0,8), (0,7), (7,0), (8,0)]

def edge (j : Fin 18) : Edge := (site (edgeList[j].1),site (edgeList[j].2))
def allEdges : Finset Edge := univ.image edge
def edges (mask : ℕ) : Finset Edge := (univ.filter (fun i : Fin 18 => mask.testBit i.val)).image edge
def sites (mask : ℕ) : Finset Site := (univ.filter (fun i : Fin 9 => mask.testBit i.val)).image site

structure Data where
  present : ℕ
  absent : ℕ
  first : Fin 18
  second : Fin 18
  leftCover : ℕ
  rightCover : ℕ
  exposed : ℕ
  twicePrice : ℕ

def table : Vector Data 161 :=
  #v[⟨1033,261110,3,10,0,0,0,2⟩, ⟨3,0,0,1,399,173,9,48⟩,
    ⟨5,2,0,2,397,429,8,32⟩, ⟨17,6,0,4,399,44,8,32⟩,
    ⟨33,22,0,5,271,33,7,24⟩, ⟨65,54,0,6,389,289,6,16⟩,
    ⟨129,126,0,7,396,392,6,16⟩, ⟨137,118,0,7,396,392,6,16⟩,
    ⟨257,246,0,8,267,161,6,16⟩, ⟨513,1526,0,9,132,417,4,8⟩,
    ⟨1537,502,0,9,132,417,4,8⟩, ⟨2049,1014,0,11,385,288,5,12⟩,
    ⟨4097,3062,0,12,387,160,7,24⟩, ⟨8193,7158,0,13,385,160,6,16⟩,
    ⟨16385,15350,0,14,384,160,6,16⟩, ⟨32769,31734,0,15,384,32,4,8⟩,
    ⟨65537,64502,0,16,256,32,4,8⟩, ⟨131073,131062,0,17,0,32,2,4⟩,
    ⟨132097,130038,0,17,0,32,2,4⟩, ⟨22,262121,4,2,0,0,0,2⟩,
    ⟨10,1,1,3,399,397,8,32⟩, ⟨34,9,1,5,271,257,7,24⟩,
    ⟨66,41,1,6,391,257,6,16⟩, ⟨130,105,1,7,270,393,8,32⟩,
    ⟨258,233,1,8,258,385,5,12⟩, ⟨514,489,1,9,134,387,7,24⟩,
    ⟨1026,1001,1,10,134,385,6,16⟩, ⟨2050,2025,1,11,259,257,5,12⟩,
    ⟨4098,4073,1,12,131,129,6,16⟩, ⟨8194,8173,1,13,129,129,4,8⟩,
    ⟨8198,8169,1,13,129,129,4,8⟩, ⟨16386,16361,1,14,2,129,5,12⟩,
    ⟨32770,32745,1,15,2,1,4,8⟩, ⟨65538,65529,1,16,258,0,2,4⟩,
    ⟨65554,65513,1,16,258,0,2,4⟩, ⟨131074,131065,1,17,2,0,2,4⟩,
    ⟨131090,131049,1,17,2,0,2,4⟩, ⟨12,3,2,3,429,396,6,16⟩,
    ⟨20,11,2,4,397,268,6,16⟩, ⟨36,27,2,5,269,257,6,16⟩,
    ⟨68,59,2,6,389,257,5,12⟩, ⟨132,123,2,7,12,395,6,16⟩,
    ⟨260,251,2,8,257,385,5,12⟩, ⟨516,507,2,9,132,387,6,16⟩,
    ⟨1028,1019,2,10,132,385,5,12⟩, ⟨2052,2043,2,11,1,257,3,6⟩,
    ⟨4100,12283,2,12,129,129,2,4⟩, ⟨12292,4091,2,12,129,129,2,4⟩,
    ⟨16388,16379,2,14,0,129,2,4⟩, ⟨24580,8187,2,14,0,129,2,4⟩,
    ⟨32772,24571,2,15,0,257,2,4⟩, ⟨65540,57339,2,16,256,256,4,8⟩,
    ⟨131076,122875,2,17,0,256,3,6⟩, ⟨24,7,3,4,399,14,7,24⟩,
    ⟨40,23,3,5,269,259,6,16⟩, ⟨72,55,3,6,389,258,4,8⟩,
    ⟨264,119,3,8,385,386,5,12⟩, ⟨520,375,3,9,133,387,6,16⟩,
    ⟨1032,887,3,10,133,385,5,12⟩, ⟨2056,1911,3,11,385,256,3,6⟩,
    ⟨4104,3959,3,12,387,128,5,12⟩, ⟨8200,8055,3,13,385,128,4,8⟩,
    ⟨16392,16375,3,14,384,128,3,6⟩, ⟨16520,16247,3,14,384,128,3,6⟩,
    ⟨32776,32759,3,15,384,0,2,4⟩, ⟨32904,32631,3,15,384,0,2,4⟩,
    ⟨65544,65399,3,16,257,0,4,8⟩, ⟨131080,130935,3,17,1,0,3,6⟩,
    ⟨48,65551,4,5,271,2,5,12⟩, ⟨65584,15,4,5,271,2,5,12⟩,
    ⟨80,47,4,6,391,258,7,24⟩, ⟨144,111,4,7,398,394,10,64⟩,
    ⟨272,239,4,8,395,130,8,32⟩, ⟨528,131567,4,9,132,386,5,12⟩,
    ⟨131600,495,4,9,132,386,5,12⟩, ⟨1040,132079,4,10,132,384,4,8⟩,
    ⟨132112,1007,4,10,132,384,4,8⟩, ⟨2064,2031,4,11,395,0,7,24⟩,
    ⟨4112,4079,4,12,387,0,7,24⟩, ⟨8208,8175,4,13,385,0,6,16⟩,
    ⟨16400,16367,4,14,384,128,8,32⟩, ⟨32784,32751,4,15,384,0,6,16⟩,
    ⟨65632,196511,16,6,0,0,0,2⟩, ⟨160,31,5,7,10,395,8,32⟩,
    ⟨288,159,5,8,267,131,9,48⟩, ⟨544,415,5,9,8,387,8,32⟩,
    ⟨1056,927,5,10,8,385,6,16⟩, ⟨2080,1951,5,11,267,257,8,32⟩,
    ⟨4128,4063,5,12,3,1,5,12⟩, ⟨4192,3999,5,12,3,1,5,12⟩,
    ⟨8224,8095,5,13,9,1,5,12⟩, ⟨16416,16287,5,14,8,129,6,16⟩,
    ⟨32800,32671,5,15,8,1,5,12⟩, ⟨131104,130975,5,17,8,0,2,4⟩,
    ⟨196640,65439,5,17,8,0,2,4⟩, ⟨192,63,6,7,2,395,6,16⟩,
    ⟨320,191,6,8,259,387,8,32⟩, ⟨576,447,6,9,128,387,7,24⟩,
    ⟨1088,959,6,10,128,385,5,12⟩, ⟨2112,1983,6,11,3,257,5,12⟩,
    ⟨8256,8127,6,13,129,1,2,4⟩, ⟨12352,4031,6,13,129,1,2,4⟩,
    ⟨16448,16319,6,14,0,129,3,6⟩, ⟨20544,12223,6,14,0,129,3,6⟩,
    ⟨32832,28607,6,15,0,257,3,6⟩, ⟨65600,61375,6,16,256,256,4,8⟩,
    ⟨131136,126911,6,17,0,256,3,6⟩, ⟨384,127,7,8,258,387,7,24⟩,
    ⟨640,383,7,9,4,387,7,24⟩, ⟨1152,895,7,10,4,385,6,16⟩,
    ⟨2176,34687,7,11,2,257,3,6⟩, ⟨34944,1919,7,11,2,257,3,6⟩,
    ⟨4224,20351,7,12,2,129,4,8⟩, ⟨20608,3967,7,12,2,129,4,8⟩,
    ⟨8320,24447,7,13,0,129,3,6⟩, ⟨24704,8063,7,13,0,129,3,6⟩,
    ⟨65664,16255,7,16,256,384,8,32⟩, ⟨131200,81791,7,17,0,384,6,16⟩,
    ⟨2816,259327,11,9,0,0,0,2⟩, ⟨1280,767,8,10,0,385,4,8⟩,
    ⟨1792,255,8,10,0,385,4,8⟩, ⟨4352,1279,8,12,387,128,8,32⟩,
    ⟨8448,5375,8,13,385,128,6,16⟩, ⟨16640,13567,8,14,256,129,6,16⟩,
    ⟨33024,31999,8,15,256,1,3,6⟩, ⟨35072,29951,8,15,256,1,3,6⟩,
    ⟨65792,62719,8,16,256,128,5,12⟩, ⟨131328,128767,8,17,0,128,2,4⟩,
    ⟨131840,128255,8,17,0,128,2,4⟩, ⟨2560,511,9,11,1,259,6,16⟩,
    ⟨4608,2559,9,12,131,131,10,64⟩, ⟨8704,6655,9,13,129,131,8,32⟩,
    ⟨16896,14847,9,14,0,131,7,24⟩, ⟨33280,31231,9,15,0,3,4,8⟩,
    ⟨66048,195071,9,16,0,2,1,3⟩, ⟨197120,63999,9,16,0,2,1,3⟩,
    ⟨3072,1023,10,11,1,257,5,12⟩, ⟨5120,3071,10,12,131,129,8,32⟩,
    ⟨9216,7167,10,13,129,129,6,16⟩, ⟨17408,15359,10,14,0,129,5,12⟩,
    ⟨33792,31743,10,15,0,1,3,6⟩, ⟨66560,195583,10,16,0,0,0,2⟩,
    ⟨197632,64511,10,16,0,0,0,2⟩, ⟨6144,2047,11,12,387,0,6,16⟩,
    ⟨10240,6143,11,13,385,0,4,8⟩, ⟨18432,47103,11,14,0,1,2,4⟩,
    ⟨51200,14335,11,14,0,1,2,4⟩, ⟨67584,30719,11,16,257,0,5,12⟩,
    ⟨133120,96255,11,17,1,0,3,6⟩, ⟨36864,20479,12,15,2,1,3,6⟩,
    ⟨53248,4095,12,15,2,1,3,6⟩, ⟨69632,36863,12,16,259,0,6,16⟩,
    ⟨135168,102399,12,17,3,0,6,16⟩, ⟨40960,24575,13,15,0,1,2,4⟩,
    ⟨57344,8191,13,15,0,1,2,4⟩, ⟨73728,40959,13,16,257,0,5,12⟩,
    ⟨139264,106495,13,17,1,0,4,8⟩, ⟨81920,16383,14,16,256,128,6,16⟩,
    ⟨147456,81919,14,17,0,128,4,8⟩, ⟨98304,32767,15,16,256,0,4,8⟩,
    ⟨163840,98303,15,17,0,0,2,4⟩]

def P (i : Row) := edges table[i].present
def A (i : Row) := edges table[i].absent
def W (i : Row) : Fin 2 → Edge := ![edge table[i].first,edge table[i].second]
def X (i : Row) := sites table[i].leftCover
def Y (i : Row) := sites table[i].rightCover
def free (i : Row) := allEdges \ (P i ∪ A i)
def family (i : Row) := cls allEdges (P i) (A i)

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

theorem cross_eq : D.crossPairs = allEdges := by
  rw [crossPairs_eq_edgeCrossPairs D (twoLayerEdge typeF typeF) (by
    intro u v
    exact mem_twoLayerGraph _ _ PartV.FType.F.rel_proper PartV.FType.F.rel_proper (u,v))]
  decide +kernel

theorem price : ∑ i : Row, table[i].twicePrice ≤ 2200 := by decide +kernel

theorem data_checks : ∀ i : Row, P i ⊆ allEdges ∧ A i ⊆ allEdges ∧ Disjoint (P i) (A i) := by decide +kernel

theorem witness_checks : ∀ i : Row, (∀ j, W i j ∈ P i) ∧
    (∀ a b, (W i a).1 = (W i b).1 → a=b) ∧ (∀ a b, (W i a).2 = (W i b).2 → a=b) ∧
    (∀ e ∈ allEdges, (∃ a, (W i a).1=e.1) → (∃ b, (W i b).2=e.2) → e ∈ P i ∨ e ∈ A i) := by decide +kernel

theorem cover_checks : ∀ i : Row, (∀ a, (W i a).1 ∉ X i) ∧ (∀ b, (W i b).2 ∉ Y i) ∧
    (∀ e ∈ P i ∪ free i, ¬((∃ a, (W i a).1=e.1) ∧ (∃ b, (W i b).2=e.2)) →
      e.1 ∈ X i ∨ e.2 ∈ Y i) := by decide +kernel

private def halfEdges : Finset Edge :=
  {(site 6,site 5),(site 0,site 7),(site 2,site 7),(site 0,site 5),(site 0,site 8),
    (site 1,site 8),(site 3,site 2),(site 3,site 8),(site 1,site 6)}

private theorem halfEdges_eq : D.halfGraph.E = halfEdges := by
  ext uv
  obtain ⟨u,v⟩ := uv
  rw [Cuts.SpecData.mem_halfGraph]
  have he : (u.val,v.val) ∈ D.G.E ↔ twoLayerEdge typeF typeF u.val v.val = true :=
    mem_twoLayerGraph _ _ PartV.FType.F.rel_proper PartV.FType.F.rel_proper _
  change (u.val,v.val) ∈ D.G.E ↔ _
  rw [he]
  clear he
  revert u v
  decide +kernel

theorem cost_checks : ∀ i : Row,
    cmpEx D.halfGraph (free i) (witV (W i)) (witW (W i)) (X i) (Y i) ≤ table[i].exposed ∧
    4*2^table[i].exposed ≤ table[i].twicePrice^2 := by
  unfold cmpEx edgesIn edgesBetween
  rw [halfEdges_eq]
  decide +kernel

theorem rectangle_checks : ∀ i : Row, ∃ b : Fin 3,
    witnessIdx (P i) (W i) = F3Kernel.Components.rectangle 2 (2*b.val) := by decide +kernel

theorem mass : ∑ i : Row, 2^(free i).card = 262097 := by decide +kernel

theorem stars_count : 1 + allEdges.card +
    ∑ j : Site, (2 ^ rowDeg allEdges j-1-rowDeg allEdges j) +
    ∑ k : Site, (2 ^ colDeg allEdges k-1-colDeg allEdges k) = 47 := by decide +kernel

private theorem bit_conflict (a b : ℕ) (ha : a < 2^18) (hn : a &&& b ≠ 0) :
    ∃ k : Fin 18, a.testBit k ∧ b.testBit k := by
  have hk : (a &&& b).log2 < 18 := (Nat.log2_lt hn).mpr (Nat.and_le_left.trans_lt ha)
  refine ⟨⟨(a &&& b).log2,hk⟩,?_⟩
  simpa only [Nat.testBit_and,Bool.and_eq_true] using Nat.testBit_log2 hn

private theorem present_size : ∀ i : Row, table[i].present < 2^18 := by decide +kernel

private theorem mask_conflicts : ∀ i j : Row, i ≠ j →
    table[i].present &&& table[j].absent ≠ 0 ∨ table[j].present &&& table[i].absent ≠ 0 := by
  decide +kernel

theorem conflicts : ∀ i j : Row, i ≠ j → ∃ k : Fin 18,
    (table[i].present.testBit k ∧ table[j].absent.testBit k) ∨
    (table[j].present.testBit k ∧ table[i].absent.testBit k) := by
  intro i j h
  rcases mask_conflicts i j h with hij | hji
  · obtain ⟨k,hk⟩ := bit_conflict _ _ (present_size i) hij
    exact ⟨k, Or.inl hk⟩
  · obtain ⟨k,hk⟩ := bit_conflict _ _ (present_size j) hji
    exact ⟨k, Or.inr hk⟩

end Sarkozy.RecordInduction.UpperPrime.FF.Certificate
