module

public import Supplement.SelectedUpperRowLayerMiddleCells
public import Supplement.SelectedTwoVariable
public import Sarkozy.Spectral.TwoVariable

/-! The complete two-variable literature estimate applied to the actual
two-pin outer cells. The middle labels excluded from both cells are kept. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Middle
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.PartV Sarkozy.Labellings Sarkozy.ExtractionK Sarkozy.JointRows
open Sarkozy.JointRows.PaleyGauss
open LayerCycles (Y M)
variable {p : ℕ} [Fact p.Prime]

noncomputable def single (ν : Marginal.Sites p) (i j : Fin 6) : ℝ :=
  (ν j).expect fun t=>(ν i).expect fun y=>chiR p (t-y)

noncomputable abbrev sigma (b : Y p) (i : Fin 6) (v : ZMod p) := quadraticChar (ZMod p) (pins b i v:ZMod p)

private theorem sig (b : Y p) (i : Fin 6) (v : ZMod p) (hv : v∈pinRoots (pins b) i) :
    sigma b i v=1 ∨ sigma b i v= -1 :=
  pin_char_pm ((pin_signs b i v).resolve_left (mem_filter.mp hv).2)

private theorem soft_eq (b : Y p) (hb : Function.Injective (unc b)) (i : Fin 6) (t : ZMod p) (ht : t∈(M b)ᶜ) :
    ((∏v∈pinRoots (pins b) i, (1+sigma b i v*quadraticChar (ZMod p) (t-v)):ℤ):ℝ)=
      if t∈pinAllowed (M b) (pins b) i then 4 else 0 := by
  classical
  let T := pinRoots (pins b) i
  let α : T→ZMod p := Subtype.val
  let s := fun a : T=>sigma b i a
  have pm (v : T) := (pin_signs b i v).resolve_left (mem_filter.mp v.2).2
  have n : Fintype.card T=2 := (Fintype.card_coe _).trans (two_pins b hb i)
  have sg := prod_soft_eq α s (fun a=>sig b i a a.2) (x:=t)
    (fun a h=>mem_compl.mp ht (h ▸ pin_mem b i a (mem_filter.mp a.2).2))
  have eq : (∀a : T,quadraticChar (ZMod p) (t-α a)=s a) ↔ t∈pinAllowed (M b) (pins b) i := by
    simp only [pinAllowed,mem_filter,mem_univ,true_and,mem_compl.mp ht,not_false_eq_true]
    constructor
    · intro H v nz
      have m : v∈T := mem_filter.mpr ⟨mem_univ _,nz⟩
      exact (pin_cond_iff (pm ⟨v,m⟩) _).mpr (H ⟨v,m⟩)
    · exact fun H a=>(pin_cond_iff (pm a) _).mp (H _ (mem_filter.mp a.2).2)
  rw [n] at sg
  change ((∏v∈T,(1+sigma b i v*quadraticChar (ZMod p) (t-v)):ℤ):ℝ)=_
  rw [←prod_coe_sort T,sg]
  by_cases h : t∈pinAllowed (M b) (pins b) i
  · rw [ite_eq_left h,ite_eq_left (eq.mpr h)]
    norm_num
  · rw [ite_eq_right h,ite_eq_right (fun e=>h (eq.mp e))]
    norm_num

private theorem sum_soft_le (b : Y p) (hb : Function.Injective (unc b)) (i : Fin 6) :
    ((∑ y,∏ v∈pinRoots (pins b) i,(1+sigma b i v*quadraticChar (ZMod p) (y-v)):ℤ):ℝ)≤4*p := by
  have one (v t : ZMod p) : 1+sigma b i v*quadraticChar (ZMod p) (t-v)≤2 ∧
      0≤1+sigma b i v*quadraticChar (ZMod p) (t-v) := by
    rcases quadraticChar_isQuadratic (ZMod p) (pins b i v:ZMod p) with H|H|H <;>
      rcases quadraticChar_isQuadratic (ZMod p) (t-v) with a|a|a <;> norm_num [sigma,H,a]
  have L (t : ZMod p) : (∏v∈pinRoots (pins b) i,(1+sigma b i v*quadraticChar (ZMod p) (t-v)):ℤ)≤4 := by
    apply (prod_le_prod₀ (fun v _=>(one v t).2) (fun v _=>(one v t).1)).trans
    rw [prod_const,show (pinRoots (pins b) i).card=2 from two_pins b hb i]
    norm_num
  have h := sum_le_sum (s:=univ) fun t _=>L t
  simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul] at h
  exact_mod_cast (h.trans_eq (mul_comm _ _))

private theorem coeff {p : ℕ} (hp : 10^14≤p) : ∑i∈range (2+1), ∑j∈range (2+1),
    ((2 : ℕ).choose i:ℝ)*((2:ℕ).choose j:ℝ)*Spectral.twoVarCoeff p i j ≤28 := by
  have r : (√(p:ℝ))⁻¹≤1/10000000 := RowFoldE.inv_sqrt_le hp
  have r0 : 0≤(√(p:ℝ))⁻¹ := by positivity
  have sq := pow_le_pow_left₀ r0 r 2
  norm_num [Finset.sum_range_succ,Spectral.twoVarCoeff,Target.twoVarBound,Target.gam,Nat.choose,one_div]
  rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg p)] at sq
  linarith only [sq]

variable (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p)
    (hb : Function.Injective (unc b))

theorem singleton (TV : Target.TwoVariable) (i j : Fin 6) :
    |single (Marginal.sites hp h3 W b hb) i j| ≤ 230/(p:ℝ) := by
  let A := pinAllowed (M b) (pins b)
  let T := pinRoots (pins b)
  let V := fun v=>sigma b v
  let O := fun (i : Fin 6) (t : ZMod p)=>((∏v∈T i,(1+V i v*quadraticChar (ZMod p) (t-v)):ℤ):ℝ)
  have sg (i : Fin 6) (u : ZMod p) : |V i u|≤1 := by
    rcases quadraticChar_isQuadratic (ZMod p) (pins b i u:ZMod p) with h|h|h <;> norm_num [V,sigma,h]
  have H := Spectral.two_variable_restricted TV (by omega : p≠2)
    (T i) (T j) ∅ ∅ (by simp) (by simp) (V i) (V j) (sig b i) (sig b j) (sg i) (sg j)
    (Su:=4) (Sv:=4) (M b) (M b) (sum_soft_le b hb i) (sum_soft_le b hb j) (middle_card b) (middle_card b)
  have size (i : Fin 6) : (T i).card=2 := two_pins b hb i
  simp only [prod_empty,map_one,one_mul,card_empty,add_zero,size] at H
  let B := ∑ y∈A i,∑z∈A j,chiR p (z-y)
  have sub (i : Fin 6) : A i⊆(M b)ᶜ := fun _ ht=>mem_compl.mpr (mem_filter.mp ht).2.1
  have eq : ∑ y∈(M b)ᶜ, ∑z∈(M b)ᶜ,O i y*O j z*chiR p (z-y) = 16*B := by
    calc
      _ = ∑y∈(M b)ᶜ, if y∈A i then 16*(∑z∈A j,chiR p (z-y)) else 0 := by
        apply sum_congr rfl
        intro y hy
        have a : O i y=if y∈A i then 4 else 0 := soft_eq b hb i y hy
        rw [a]
        by_cases m : y∈A i
        · rw [ite_eq_left m,ite_eq_left m]
          rw [show (∑z∈(M b)ᶜ,4*O j z*chiR p (z-y))=∑z∈(M b)ᶜ,if z∈A j then 16*chiR p (z-y) else 0 by
            apply sum_congr rfl;intro z hz
            have a' : O j z=if z∈A j then 4 else 0 := soft_eq b hb j z hz
            rw [a'];split <;> ring]
          rw [sum_ite_mem,inter_eq_right.mpr (sub j),mul_sum]
        · simp [m]
      _ = _ := by rw [sum_ite_mem,inter_eq_right.mpr (sub i),←mul_sum]
  change |∑y∈(M b)ᶜ,∑z∈(M b)ᶜ,O i y*O j z*chiR p (z-y)|≤_ at H
  rw [eq,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<16)] at H
  have p0 : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have upper : 16*|B|≤220*p := by
    simp only [Nat.cast_ofNat] at H
    linarith only [H,mul_le_mul_of_nonneg_left (coeff hp) p0.le]
  have card (j : Fin 6) : (p:ℝ)*(999/1000) ≤ 4*(A j).card := by
    unfold A;rw [cell b hb j]
    linarith only [show (10:ℝ)^14≤p by exact_mod_cast hp,(LayerCycles.allowed_card h3 W b hb (order.symm j).1 (order.symm j).2).1]
  have pos (i : Fin 6) : 0<((A i).card:ℝ) := by linarith only [mul_pos p0 (by norm_num : (0:ℝ)<999/1000),card i]
  have S : single (Marginal.sites hp h3 W b hb) i j=B/((A i).card*(A j).card) := by
    unfold single
    simp_rw [PinCoordinate.expect_unifOn,←cell b hb]
    change (∑t∈A j,(∑y∈A i,chiR p (t-y))/(A i).card)/(A j).card=_
    rw [←sum_div,sum_comm,div_div]
  rw [S,abs_div,abs_of_pos (mul_pos (pos i) (pos j)),div_le_div_iff₀ (mul_pos (pos i) (pos j)) p0]
  have bnd := mul_le_mul (card i) (card j) (by positivity) (by positivity)
  have H' := mul_le_mul_of_nonneg_right upper p0.le
  nlinarith only [bnd,H',sq_nonneg (p:ℝ)]

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Middle
