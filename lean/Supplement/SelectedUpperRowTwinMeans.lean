module

public import Supplement.SelectedUpperRowTwinPins

/-! A uniform Paley mean for zero, one, or two old pins, evaluated off
the full six-label middle row. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.Twin
open Finset Sarkozy.Labellings Sarkozy.ExtractionK Sarkozy.JointRows Sarkozy.JointRows.StarOps Sarkozy.FiveType
open LayerFold (Flat)
variable {p : ℕ} [Fact p.Prime]

theorem mean_scaled_numerator (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)
    (j : Fin 6) (t : ZMod p) (out : t∉M b) :
    (2:ℝ)^(pinCount (pins b) j)*|((∑x∈A b j,quadraticChar (ZMod p) (x-t):ℤ):ℝ)|≤2*√(p:ℝ)+28 := by
  let T := pinRoots (pins b) j
  let β : T→ZMod p := Subtype.val
  let s : T→ℤ := fun a=>quadraticChar (ZMod p) (pins b j a:ZMod p)
  have pm (a : T) : pins b j a=1 ∨ pins b j a= -1 := (pin_signs hb j a).resolve_left (mem_filter.mp a.2).2
  have same : A b j=admissible β s (M b) := by
    ext v
    simp only [A,pinAllowed,admissible,mem_filter,mem_univ,true_and,and_congr_right_iff]
    intro _
    constructor
    · exact fun h a=>(pin_cond_iff (pm a) _).mp (h _ (mem_filter.mp a.2).2)
    · intro h u n
      have m : u∈T := mem_filter.mpr ⟨mem_univ _,n⟩
      exact (pin_cond_iff (pm ⟨u,m⟩) _).mpr (h ⟨u,m⟩)
  have H := character_admissible_bound W β Subtype.val_injective s (fun a=>pin_char_pm (pm a)) (M b)
    (fun a=>pin_mem b j _ (mem_filter.mp a.2).2) t (fun a e=>out (e ▸ pin_mem b j _ (mem_filter.mp a.2).2))
  let d := pinCount (pins b) j
  rw [←same,show Fintype.card T=d from Fintype.card_coe _] at H
  let R := √(p:ℝ)
  have hd : d≤2 := pin_degree hb j
  have aux : softCountError (ZMod p) (d+1)+softCountError (ZMod p) d ≤ 2*R+4 := by
    interval_cases d <;> norm_num [softCountError,gradedA,gradedB,ZMod.card,R] <;> linarith only [Real.sqrt_nonneg (p:ℝ)]
  have power := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hd
  have add := mul_le_mul power (show ((M b).card:ℝ)≤6 by exact_mod_cast cap b) (Nat.cast_nonneg _) (by norm_num)
  simp only [Int.cast_sum] at H ⊢
  change 2^d*_≤_
  linarith only [H,aux,add]

theorem mean_numerator (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)
    (j : Fin 6) (t : ZMod p) (out : t∉M b) :
    |((∑x∈A b j,quadraticChar (ZMod p) (x-t):ℤ):ℝ)|≤2*√(p:ℝ)+28 := by
  have h := mean_scaled_numerator W hb j t out
  have lo := one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=pinCount (pins b) j)
  linarith only [h,mul_le_mul_of_nonneg_right lo (abs_nonneg (((∑x∈A b j,quadraticChar (ZMod p) (x-t):ℤ):ℝ)))]

theorem means (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)
    (i j : Fin 6) (t : ZMod p) (nz : (sites hp W hb i).weight t≠0) :
    |mchi (sites hp W hb j) t|≤1/1000000 := by
  have mem : t∈A b i := by by_contra n; exact nz (ite_eq_right n)
  have out := (mem_filter.mp mem).2.1
  let R := √(p:ℝ)
  have big : (10:ℝ)^14≤p := by exact_mod_cast hp
  have Rbig : (10:ℝ)^7≤R := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr (by norm_num at big ⊢; exact big)
  have square : R*R=(p:ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have cost := mul_le_mul_of_nonneg_right Rbig (by positivity : 0≤R)
  have n := size hp W hb j
  have cn : 0<((A b j).card:ℝ) := by exact_mod_cast (positive hp W hb j).card_pos
  apply (PinCoordinate.mchi_unifOn_le _ _ _).trans
  rw [div_le_iff₀ cn]
  have H := mean_numerator W hb j t out
  simp only [Int.cast_sum] at H ⊢
  linarith only [H,n,square,cost,Rbig]

end Sarkozy.RecordInduction.UpperPrime.JointRows.Twin
