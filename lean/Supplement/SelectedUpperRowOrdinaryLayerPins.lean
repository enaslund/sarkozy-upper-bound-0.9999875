module

public import Supplement.SelectedUpperRowPinnedSites
public import Supplement.SelectedUpperRowLayerEdgeSchedule

/-! All twelve sites of one exterior row of the ordinary L geometry,
indexed by layer-field object and physical twin. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer
open Finset Sarkozy.Labellings Sarkozy.ExtractionK Sarkozy.JointRows Sarkozy.PartVLaws Sarkozy.PartV
open PinnedSites (extra)
abbrev I := Fin 12
abbrev Flat (p : ℕ) := I→ZMod p
abbrev Sign := PinnedSites.SignN 12
def pos : I≃ZMod 6×Fin 2 where
  toFun i := ((i.val/2:ℕ),⟨i.val%2,by omega⟩)
  invFun j := ⟨j.1.val*2+j.2.val,by have hz : j.1.val<6 := ZMod.val_lt _;omega⟩
  left_inv := by decide
  right_inv := by decide

def group (i : I) : ℕ := i.val/2
def overlap (i j : I) : Prop := group i = group j ∨ group i%2 ≠ group j%2
instance (i j : I) : Decidable (overlap i j) := by unfold overlap;infer_instance

def pinSign (i j : I) : ℤ := if twoLayerEdge typeE typeL ((1:Fin 3),pos i) ((0:Fin 3),pos j) then 1
  else if twoLayerEdge typeE typeL ((0:Fin 3),pos j) ((1:Fin 3),pos i) then -1 else 0
def sign (i j : I) : ℤ := if twoLayerEdge typeF typeL ((0:Fin 3),pos i) ((2:Fin 3),pos j) then 1 else 0
abbrev matchSign := pinSign
abbrev matrix (s : Bool) : Sign := if s then sign else matchSign

variable {p : ℕ} [Fact p.Prime]
abbrev M (b : Flat p) := univ.image b
abbrev pins (b : Flat p) := extra b pinSign
abbrev A (b : Flat p) := pinAllowed (M b) (pins b)
abbrev S (b : Flat p) := pinLab (M b) (pins b)

theorem signs : ∀d i j,matrix d i j=0 ∨ matrix d i j=1 ∨ matrix d i j= -1 := by decide +kernel
theorem opposite : ∀i j, ¬overlap i j → ∃a,pinSign a i=1 ∧ pinSign a j= -1 ∨ pinSign a i= -1 ∧ pinSign a j=1 := by decide +kernel
theorem degrees : ∀d j,(pinNY (matrix d) j).card=(if d then 6 else 4) := by decide +kernel
theorem degreeSwap : ∀d j,(pinNY (pinSwap (matrix d)) j).card=(if d then 6 else 4) := by decide +kernel
theorem edges : ∀d,(Coll.pairSet (matrix d)).card=(if d then 72 else 48) := by decide +kernel
theorem edgesSwap : ∀d,(Coll.pairSet (pinSwap (matrix d))).card=(if d then 72 else 48) := by decide +kernel
omit [Fact p.Prime] in
theorem cap (b : Flat p) : (M b).card≤12 := card_image_le.trans (by decide : (univ:Finset (I)).card≤12)
omit [Fact p.Prime] in
theorem pin_mem (b : Flat p) (j : I) (t : ZMod p) (h : pins b j t≠0) : t∈M b := by
  by_contra n
  exact h (PinnedSites.extra_off _ _ _ n)
omit [Fact p.Prime] in
theorem pin_signs {b : Flat p} (hb : Function.Injective b) (j : I) (t : ZMod p) :
    pins b j t=0 ∨ pins b j t=1 ∨ pins b j t= -1 := by
  by_cases m : t∈M b
  · obtain ⟨i,_,rfl⟩ := mem_image.mp m
    simp only [pins,PinnedSites.extra_at b hb]
    exact signs false i j
  exact Or.inl (PinnedSites.extra_off _ _ _ m)

theorem pin_degree {b : Flat p} (hb : Function.Injective b) (j : I) : pinCount (pins b) j =4 := by
  have eq : pinRoots (pins b) j=(pinNY pinSign j).image b := by
    ext t
    by_cases m : t∈M b
    · obtain ⟨i,_,rfl⟩ := mem_image.mp m
      simp [pins,pinRoots,PinnedSites.extra_at b hb,pinNY,hb.eq_iff]
    · have h : t∉(pinNY pinSign j).image b := fun u=>m (image_subset_image (subset_univ _) u)
      simp [pinRoots,pins,PinnedSites.extra_off _ _ _ m,h]
  rw [pinCount,eq,card_image_of_injective _ hb]
  exact (by decide +kernel : ∀j,(pinNY pinSign j).card =4) j


end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer
