module

public import Supplement.SelectedFoldLowTraces

/-! The six forbidden middle labels and centering cost at most 40/p in a physical two-pin matching cell. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.MatchLow
open Finset Sarkozy.ExtractionK Sarkozy.FiveType Sarkozy.JointRows Sarkozy.JointRows.StarOps Sarkozy.JointRows.PaleyGauss Sarkozy.Labellings
open LayerFold (Flat)
open LayerFold.Joint.Certificate (gam_center_field ch)
variable {p : ℕ} [Fact p.Prime]

noncomputable abbrev score (b : Flat p) (s : Bool) (t v : ZMod p) := traces (w p s) (y b s 0) (y b s 1) t v
omit [Fact p.Prime] in
theorem root_mem (b : Flat p) (s : Bool) (j : Fin 2) : y b s j∈M b := mem_image_of_mem _ (mem_univ _)
omit [Fact p.Prime] in
theorem roots_diff {b : Flat p} (hb : Function.Injective b) (s : Bool) : y b s 0≠y b s 1 :=
  fun e=> (by decide : (0:Fin 2)≠1) (site_inj (!s) (hb e))

theorem hard (h3 : p%4=3) {b : Flat p} (hb : Function.Injective b) (s : Bool) {t v : ZMod p}
    (out : t∉M b) (diff : t≠v) :
    |4*((∑x∈Q b s,ch x t*ch x v:ℤ):ℝ)-(p:ℝ)*score b s t v| ≤ 26 := by
  let B : Fin 2→ℤ := fun _=>w p s
  let z (x : ZMod p) := (ch x t*ch x v)*∏k,(1+B k*ch x (y b s k))
  have E := weighted_admissible_split (y b s) B (fun _=>pm s) (M b) (root_mem b s) (fun x=>ch x t*ch x v)
  rw [←cell_adm b hb s] at E
  change (4:ℤ)*(∑x∈Q b s,ch x t*ch x v)=(∑x,z x)-∑x∈M b,z x at E
  have er : |(∑x∈M b,z x:ℤ)|≤24 := by
    apply (abs_sum_le_sum_abs ..).trans
    have h (x:ZMod p) : |z x|≤4 := by
      rw [show z x=ch x t*(ch x v*∏k,(1+B k*ch x (y b s k))) by simp only [z,mul_assoc],abs_mul]
      have small : |ch x t|≤1 := by rcases quadraticChar_isQuadratic (ZMod p) (x-t) with m|m|m <;> simp [ch,m]
      exact (mul_le_mul small (abs_character_soft_le (y b s) B (fun _=>pm s) v x) (abs_nonneg _) zero_le_one).trans (by norm_num)
    have cap' : ((M b).card:ℤ)≤6 := by exact_mod_cast cap b
    have q := sum_le_sum (s:=M b) fun x _=>h x
    simp only [sum_const,nsmul_eq_mul] at q
    linarith only [q,cap']
  have no (k : Fin 2) : y b s k≠t := fun e=>out (e ▸ root_mem b s k)
  have es := soft_traces h3 (w p s) _ _ _ _ (roots_diff hb s) (no 0) (no 1) diff
  have zz (x : ZMod p) : z x=(1+w p s*ch x (y b s 0))*(1+w p s*ch x (y b s 1))*ch x t*ch x v := by
    simp only [z,B,Fin.prod_univ_two];ring
  rw [←show (∑x,z x)=_ from sum_congr rfl (fun x _=>zz x)] at es
  have qr : 4*((∑x∈Q b s,ch x t*ch x v:ℤ):ℝ)=((∑x,z x:ℤ):ℝ)-((∑x∈M b,z x:ℤ):ℝ) := by exact_mod_cast E
  have mr : |((∑x∈M b,z x:ℤ):ℝ)|≤24 := by exact_mod_cast er
  have e2 : ((w p s:ℤ):ℝ)^2=1 := by rcases pm (p:=p) s with h|h <;> rw [h] <;> norm_num
  change _=(p:ℝ)*score b s t v-1-((w p s:ℤ):ℝ)^2 at es
  rw [qr,es,e2]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp mr).2],by linarith only [(abs_le.mp mr).1]⟩

theorem gamma_approx (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)
    (s : Bool) (k : Fin 2) (t v : ZMod p) (ht : t∉M b) (hv : v∉M b) (diff : t≠v) :
    let α := (p:ℝ)/(4*((Q b s).card:ℝ))
    |gam (sites hp W hb (site s k)) t v-α*score b s t v|≤40/(p:ℝ) := by
  intro α
  let ν := sites hp W hb (site s k)
  let F := score b s t v
  let A0 := ((∑x∈Q b s,ch x t*ch x v:ℤ):ℝ)
  let card := ((Q b s).card:ℝ)
  have pos : 0<card := Nat.cast_pos.mpr (positive hp W hb (site s 0)).card_pos
  have pp : 0<(p:ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have qc : (p:ℝ)≤(4001/1000)*card := size hp W hb (site s 0)
  have es : |4*A0-(p:ℝ)*F|≤26 := hard h3 hb s ht diff
  have pair : ν.expect (fun a=>chiR p (t-a)*chiR p (v-a))=A0/card := by
    rw [PinCoordinate.expect_unifOn, same b hb s k]
    congr 1
    dsimp only [A0]
    push_cast
    apply sum_congr rfl
    intro a _
    unfold ch chiR
    rw [ReservedFold.chi_rev h3 a t,ReservedFold.chi_rev h3 a v,Int.cast_neg,Int.cast_neg,neg_mul_neg]
  have base : |A0/card-α*F|≤27/(p:ℝ) := by
    rw [show A0/card-α*F=(4*A0-(p:ℝ)*F)/(4*card) by dsimp only [α,card];field_simp,abs_div,
        abs_of_pos (show 0<4*card by positivity)]
    apply (div_le_div_of_nonneg_right es (by positivity)).trans
    rw [div_le_div_iff₀ (by positivity) pp]
    linarith only [qc,pos]
  have z := mul_le_mul (mean hp W hb (site s k) t ht) (mean hp W hb (site s k) v hv) (abs_nonneg _) (by positivity)
  rw [←abs_mul] at z
  have zz : |mchi ν t*mchi ν v|≤9/(p:ℝ) := z.trans_eq (by
    rw [show 3*(√(p:ℝ))⁻¹*(3*(√(p:ℝ))⁻¹)=9*((√(p:ℝ))⁻¹)^2 by ring,inv_pow,Real.sq_sqrt pp.le,div_eq_mul_inv])
  rw [gam_center_field,pair]
  change |A0/card-_-α*F|≤_
  rw [sub_right_comm]
  apply (abs_sub ..).trans
  exact (add_le_add base zz).trans (by rw [←add_div];exact div_le_div_of_nonneg_right (by norm_num) pp.le)

end Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.MatchLow
