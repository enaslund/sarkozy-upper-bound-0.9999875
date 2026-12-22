module

public import Supplement.SelectedUpperRowLayerMiddleCells

/-! The six sites of an ordinary fold row, including both physical layers.
A fixed middle label supplies at most two signed pins per site. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.Twin
open Finset Sarkozy.Labellings Sarkozy.ExtractionK Sarkozy.JointRows Sarkozy.FiveType
open LayerFold (Flat)
open LayerFold.Exterior (Sign extra)
variable {p : ℕ} [Fact p.Prime]

def group (i : Fin 6) := i.val/2

def pinSign (i j : Fin 6) : ℤ := if group i=0 ∧ group j=2 then 1 else
    if group i=2 ∧ group j=0 then -1 else 0

def sign (i j : Fin 6) : ℤ := if (group i,group j) ∈
    ([(0,1),(1,0),(1,2),(2,1),(0,2)] : List (ℕ×ℕ)) then 1 else 0

abbrev matchSign := pinSign
abbrev matrix (fold : Bool) : Sign := if fold then sign else matchSign
abbrev M (b : Flat p) := univ.image b
abbrev pins (b : Flat p) := extra b pinSign
abbrev A (b : Flat p) := pinAllowed (M b) (pins b)
abbrev S (b : Flat p) := pinLab (M b) (pins b)

theorem signs : ∀d i j,matrix d i j=0 ∨ matrix d i j=1 ∨ matrix d i j= -1 := by decide +kernel
theorem degrees : ∀d j,(pinNY (matrix d) j).card≤4 := by decide +kernel
theorem edges : ∀d,(Coll.pairSet (matrix d)).card=∑j,(pinNY (matrix d) j).card := by decide +kernel
omit [Fact p.Prime] in
theorem cap (b : Flat p) : (M b).card≤6 := card_image_le.trans (by decide : (univ:Finset (Fin 6)).card≤6)
omit [Fact p.Prime] in
theorem pin_mem (b : Flat p) (j : Fin 6) (t : ZMod p) (h : pins b j t≠0) : t∈M b := by
  by_contra n
  exact h (LayerFold.Exterior.extra_off _ _ _ n)
omit [Fact p.Prime] in
theorem pin_signs {b : Flat p} (hb : Function.Injective b) (j : Fin 6) (t : ZMod p) :
    pins b j t=0 ∨ pins b j t=1 ∨ pins b j t= -1 := by
  by_cases m : t∈M b
  · obtain ⟨i,_,rfl⟩ := mem_image.mp m
    simp only [pins,LayerFold.Exterior.extra_at b hb]
    exact signs false i j
  exact Or.inl (LayerFold.Exterior.extra_off _ _ _ m)

theorem pin_degree {b : Flat p} (hb : Function.Injective b) (j : Fin 6) : pinCount (pins b) j≤2 := by
  have eq : pinRoots (pins b) j=(pinNY pinSign j).image b := by
    ext t
    by_cases m : t∈M b
    · obtain ⟨i,_,rfl⟩ := mem_image.mp m
      simp [pins,pinRoots,LayerFold.Exterior.extra_at b hb,pinNY,hb.eq_iff]
    · have h : t∉(pinNY pinSign j).image b := fun u=>m (image_subset_image (subset_univ _) u)
      simp [pinRoots,pins,LayerFold.Exterior.extra_off _ _ _ m,h]
  rw [pinCount,eq,card_image_of_injective _ hb]
  exact (by decide +kernel : ∀j,(pinNY pinSign j).card≤2) j

theorem old_counts (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b) (j : Fin 6) :
    |(2:ℝ)^(pinCount (pins b) j)*((A b j).card:ℝ)-p|≤25 := by
  have H := LayerFold.Middle.graded W (M b) (pins b) (pin_signs hb) (pin_mem b) j
  let d := pinCount (pins b) j
  have hd : d≤2 := pin_degree hb j
  have a : gradedA d=0 ∧ gradedB d≤1 ∧ (2:ℝ)^d≤4 := by interval_cases d <;> norm_num [gradedA,gradedB]
  change |(2:ℝ)^d*((A b j).card:ℝ)-p|≤gradedA d*√(p:ℝ)+gradedB d+2^d*((M b).card:ℝ) at H
  rw [a.1,zero_mul,zero_add] at H
  have h := mul_le_mul a.2.2 (show ((M b).card:ℝ)≤6 by exact_mod_cast cap b) (Nat.cast_nonneg _) (by norm_num)
  linarith only [H,a.2.1,h]

theorem size (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b) (j : Fin 6) :
    (p:ℝ)≤(4001/1000)*((A b j).card:ℝ) := by
  have h := (abs_le.mp (old_counts W hb j)).1
  have P : (10:ℝ)^14≤p := by exact_mod_cast hp
  have d := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (pin_degree hb j)
  have k := mul_le_mul_of_nonneg_right d (Nat.cast_nonneg (α:=ℝ) (A b j).card)
  linarith only [k,h,P]

theorem positive (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)
    (j : Fin 6) : (A b j).Nonempty := card_pos.mp (by
  have h := size hp W hb j
  have P : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  exact_mod_cast (show (0:ℝ)<(A b j).card by linarith only [h,P]))

noncomputable abbrev sites (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)
    (j : Fin 6) := Coll.unifOn (A b j) (positive hp W hb j)

theorem density (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)
    (j : Fin 6) (t : ZMod p) : (sites hp W hb j).weight t ≤ (4001/1000)/(p:ℝ) := by
  have a : 0<((A b j).card:ℝ) := by exact_mod_cast (positive hp W hb j).card_pos
  have p0 : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  change (if t∈A b j then ((A b j).card:ℝ)⁻¹ else 0)≤_
  split
  · rw [←one_div,div_le_div_iff₀ a p0,one_mul];exact size hp W hb j
  · positivity

end Sarkozy.RecordInduction.UpperPrime.JointRows.Twin
