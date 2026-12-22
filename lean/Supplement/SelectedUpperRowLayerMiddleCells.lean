module

public import Supplement.SelectedUpperRowLayerMarginalVerified

/-! Graded character counts for each individual exterior cell. The
degree-five and degree-four square-root coefficients are kept separate. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Middle
open Finset Sarkozy.FiveType Sarkozy.PartV Sarkozy.Labellings Sarkozy.ExtractionK Sarkozy.JointRows
open Exterior (Sign Pins fixed augmented)
open LayerCycles (Y M)
variable {p : ℕ} [Fact p.Prime]

theorem graded (W : WeilBound (ZMod p)) (B : Finset (ZMod p)) (pin : Pins p)
    (hs : ∀j v,pin j v=0 ∨ pin j v=1 ∨ pin j v= -1) (hm : ∀ j v,pin j v≠0→v∈B) (j : Fin 6) :
    let d := pinCount pin j
    |(2:ℝ)^d*((pinAllowed B pin j).card:ℝ)-p| ≤ gradedA d*√(p:ℝ)+gradedB d+2^d*B.card := by
  intro d
  let T := pinRoots pin j
  let β : T→ZMod p := Subtype.val
  let s : T→ℤ := fun a=>quadraticChar (ZMod p) (pin j a:ZMod p)
  have pm (a : T) : pin j a=1 ∨ pin j a= -1 := (hs j a).resolve_left (mem_filter.mp a.2).2
  have eq : pinAllowed B pin j=admissible β s B := by
    ext t
    simp only [pinAllowed,admissible,mem_filter,mem_univ,true_and,and_congr_right_iff]
    intro _
    constructor
    · exact fun H a=>(pin_cond_iff (pm a) _).mp (H _ (mem_filter.mp a.2).2)
    · intro H v nz
      have m : v∈T := mem_filter.mpr ⟨mem_univ _,nz⟩
      exact (pin_cond_iff (pm ⟨v,m⟩) _).mpr (H ⟨v,m⟩)
  have H := extension_bounds W β Subtype.val_injective s (fun a=>pin_char_pm (pm a)) B
    (fun a=>hm _ _ (mem_filter.mp a.2).2)
  rw [←eq,show Fintype.card T=d from Fintype.card_coe _,ZMod.card] at H
  exact abs_le.mpr ⟨by linarith only [H.2],by linarith only [H.1,show (0:ℝ)≤2^d*B.card by positivity]⟩

theorem ratio_close (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p)
    (hb : Function.Injective (unc b)) (x : Flat p) (hx : x∈S b) (s : Sign)
    (hs : ∀i j,s i j=0 ∨ s i j=1 ∨ s i j= -1) (j : Fin 6) {k : ℕ} (hk : k=2 ∨ k=3) (deg : (pinNY s j).card=k) :
    |Marginal.ratio b x s j-1|≤(gradedA (2+k)+1/10)*(√(p:ℝ))⁻¹ := by
  let R := √(p:ℝ)
  let A := ((pinAllowed (M b) (pins b) j).card:ℝ)
  let D := ((pinAllowed (fixed (M b) x) (augmented (M b) (pins b) x s) j).card:ℝ)
  have ea := LayerCycles.allowed_card h3 W b hb (order.symm j).1 (order.symm j).2
  rw [←cell b hb j] at ea
  change (p:ℝ)/4-7≤A ∧ A≤(p:ℝ)/4+1 at ea
  have big : (10:ℝ)^14≤p := by exact_mod_cast hp
  have Rbig : (10:ℝ)^7≤R := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg p)).mpr (by norm_num at big ⊢;exact big)
  have R0 : 0<R := by linarith only [Rbig]
  have pos : 0<A := by linarith only [big,ea.1]
  have ec := graded W (fixed (M b) x) (augmented (M b) (pins b) x s) (Exterior.augmented_signs hx (pin_signs b) s hs) (Exterior.augmented_mem s) j
  simp only [Exterior.count hx (pin_mem b),two_pins b hb,deg] at ec
  change |2^(2+k)*D-p|≤gradedA (2+k)*R+gradedB (2+k)+2^(2+k)*((fixed (M b) x).card:ℝ) at ec
  have ex : ((fixed (M b) x).card:ℝ)≤12 := by exact_mod_cast Exterior.fixed_card (middle_card b) x
  have er : |4*A-(p:ℝ)|≤28 := abs_le.mpr ⟨by linarith only [ea.1],by linarith only [ea.2]⟩
  have qua : (p:ℝ)=R*R := (Real.mul_self_sqrt (Nat.cast_nonneg p)).symm
  have major : 0≤gradedA (2+k) ∧ gradedA (2+k)≤34 ∧ gradedB (2+k)≤15 ∧ (2:ℝ)^(2+k)≤32 := by
    rcases hk with rfl|rfl <;> norm_num [gradedA,gradedB]
  have pad := mul_le_mul major.2.2.2 ex (Nat.cast_nonneg _) (by norm_num)
  have del : 4*|2^k*D-A|≤gradedA (2+k)*R+427 := by
    rw [←abs_of_pos (by norm_num : (0:ℝ)<4),←abs_mul,show (4:ℝ)*(2^k*D-A)=(2^(2+k)*D-p)-(4*A-p) by rw [pow_add];ring]
    apply (abs_sub ..).trans
    linarith only [ec,er,pad,major.2.2.1]
  unfold Marginal.ratio
  rw [deg]
  change |2^k*D/A-1|≤(gradedA (2+k)+1/10)*R⁻¹
  rw [div_sub_one pos.ne',abs_div,abs_of_pos pos,div_le_iff₀ pos,←div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ R0]
  have H := mul_le_mul_of_nonneg_right del R0.le
  have low := mul_le_mul_of_nonneg_left ea.1 (add_nonneg major.1 (by norm_num : (0:ℝ)≤1/10))
  rw [qua] at low
  nlinarith only [H,low,mul_le_mul_of_nonneg_right Rbig R0.le,major.2.1,Rbig]

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Middle
