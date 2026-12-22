module

public import Supplement.SelectedUpperRowLayerFoldExterior

/-! Explicit uniform lower and upper counts for six injective coordinates
with the same number of signed pins per site. The same estimate applies
after adjoining a previously exposed outer row. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Exterior
open Finset Sarkozy.Labellings Sarkozy.ExtractionK
variable {p : ℕ} [Fact p.Prime]

noncomputable def unit (p d : ℕ) : ℝ := (p:ℝ)*(2:ℝ)⁻¹^d
noncomputable def error (p : ℕ) : ℝ := 81*(√(p:ℝ))⁻¹

omit [Fact p.Prime] in
theorem ePin_le (hp : 10^14≤p) {z d : ℕ} (hz : z≤12) (hd : d≤5) :
    ePin p 6 z d ≤ error p := by
  apply (ePin_mono (p:ℝ) 6 z hd).trans
  let r := (√(p:ℝ))⁻¹
  have h0 : 0≤r := by positivity
  have hr : r≤1/10000000 := RowFoldE.inv_sqrt_le hp
  have z' : (z:ℝ)≤12 := by exact_mod_cast hz
  have h := mul_le_mul_of_nonneg_right (show 2*(6:ℝ)+z≤24 by linarith) (sq_nonneg r)
  unfold ePin error
  norm_num only [Nat.cast_ofNat]
  change 32*((12+(z:ℝ))*r^2+5/2*r)≤81*r
  nlinarith only [h,mul_le_mul_of_nonneg_right hr h0]

theorem allowed_upper (hp : 10^14≤p) (W : WeilBound (ZMod p)) (M : Finset (ZMod p))
    (pin : Pins p) (hs : ∀ j v,pin j v=0 ∨ pin j v=1 ∨ pin j v= -1)
    (hm : ∀ j v,pin j v≠0 → v∈M) (j : Fin 6) {d : ℕ} (hcount : pinCount pin j=d) (hd : d≤5) :
    ((pinAllowed M pin j).card:ℝ) ≤ unit p d*(1+error p) := by
  let T := pinRoots pin j
  let β : T → ZMod p := Subtype.val
  let s : T → ℤ := fun a=>quadraticChar (ZMod p) (pin j a : ZMod p)
  have pm (a : T) : pin j a=1 ∨ pin j a= -1 := (hs j a).resolve_left (mem_filter.mp a.2).2
  have same : pinAllowed M pin j = admissible β s M := by
    ext v
    simp only [pinAllowed,admissible,mem_filter,mem_univ,true_and,and_congr_right_iff]
    intro _
    constructor
    · intro h a
      exact (pin_cond_iff (pm a) _).mp (h _ (mem_filter.mp a.2).2)
    · intro h u nu
      have hu : u∈T := mem_filter.mpr ⟨mem_univ _,nu⟩
      exact (pin_cond_iff (pm ⟨u,hu⟩) _).mpr (h ⟨u,hu⟩)
  have count : Fintype.card T=d := (Fintype.card_coe _).trans hcount
  have h := (extension_bounds W β Subtype.val_injective s (fun a=>pin_char_pm (pm a)) M
    (fun a=>hm j _ (mem_filter.mp a.2).2)).1
  rw [←same,count,ZMod.card] at h
  have A : gradedA d≤34 ∧ gradedB d≤15 := by interval_cases d <;> norm_num [gradedA,gradedB]
  let R := √(p:ℝ)
  have s0 : 0<R := Real.sqrt_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)
  have big : 10^7 ≤ R := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr
    (by exact_mod_cast (by norm_num : (10^7)^2=10^14).trans_le hp)
  have rs : (p:ℝ)*R⁻¹=R := by
    rw [←Real.mul_self_sqrt (Nat.cast_nonneg (α:=ℝ) p),mul_assoc,mul_inv_cancel₀ s0.ne',mul_one]
  unfold unit error
  rw [inv_pow,←div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ (by positivity : (0:ℝ)<2^d)]
  have F := mul_le_mul_of_nonneg_right A.1 s0.le
  change _ ≤ (p:ℝ)*(1+81*R⁻¹)
  linarith only [h,F,A.2,rs,big]

theorem strict_counts (hp : 10^14≤p) (W : WeilBound (ZMod p)) (M : Finset (ZMod p)) (hz : M.card≤12)
    (pin : Pins p) (hs : ∀ j v,pin j v=0 ∨ pin j v=1 ∨ pin j v= -1)
    (hm : ∀ j v,pin j v≠0 → v∈M) {d : ℕ} (hc : ∀ j,pinCount pin j=d) (hd : d≤5) :
    (unit p d*(1-error p))^6 ≤ (pinLab M pin).card ∧
      ((pinLab M pin).card:ℝ) ≤ (unit p d*(1+error p))^6 := by
  have e := ePin_le hp hz hd
  have err : error p < 1 := by unfold error; linarith only [RowFoldE.inv_sqrt_le hp]
  have ee : ePin (Fintype.card (ZMod p)) 6 M.card d<1 := by rw [ZMod.card]; exact e.trans_lt err
  have k := card_pinLab_ge W M pin hs hm d (fun j=>(hc j).le) ee
  simp only [ZMod.card,hc,prod_const,card_univ,Fintype.card_fin] at k
  constructor
  · apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (by linarith))
      (mul_le_mul_of_nonneg_left (sub_le_sub_left e 1) (by positivity)) 6).trans k
  · have hsub : pinLab M pin ⊆ Fintype.piFinset (pinAllowed M pin) :=
      fun _ h=>Fintype.mem_piFinset.mpr (mem_pinLab.mp h).2
    calc
      _ ≤ ((Fintype.piFinset (pinAllowed M pin)).card:ℝ) := by exact_mod_cast card_le_card hsub
      _ = ∏ i, ((pinAllowed M pin i).card:ℝ) := by rw [Fintype.card_piFinset,Nat.cast_prod]
      _ ≤ ∏ _i : Fin 6, unit p d*(1+error p) := prod_le_prod₀ (fun i _=>Nat.cast_nonneg _)
        (fun i _=>allowed_upper hp W M pin hs hm i (hc i) hd)
      _ = _ := by simp

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Exterior
