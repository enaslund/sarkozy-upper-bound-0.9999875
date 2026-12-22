module

public import Supplement.SelectedOrdinaryBaseCharacters

public import Supplement.SelectedOrdinaryJointMovingCells

/-! After fixing four middle pins, exclusions and the two separate character
means contribute only a uniform multiple of 1/p to the trace expansion. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Trace
open Finset Sarkozy.ExtractionK Sarkozy.FiveType Sarkozy.JointRows Sarkozy.JointRows.StarOps Sarkozy.JointRows.PaleyGauss Sarkozy.Labellings
open LayerFold.Joint.Certificate (gam_center_field)
variable {p : ℕ} [Fact p.Prime]

theorem hard (h3 : p%4=3) {b : Flat p} (hb : Function.Injective b) (i : I) {t v : ZMod p}
    (out : t∉M b) (diff : t≠v) :
    |16*((∑x∈A b i,χ x t*χ x v:ℤ):ℝ)-(p:ℝ)*score (root hb i) (w hb i) t v| ≤ 208 := by
  let y := root hb i
  let B := w hb i
  let z (x : ZMod p) := (χ x t*χ x v)*∏k,(1+B k*χ x (y k))
  have E := weighted_admissible_split y B (w_pm hb i) (M b) (root_mem hb i) (fun x=>χ x t*χ x v)
  rw [←cell_adm hb i] at E
  change (16:ℤ)*(∑x∈A b i,χ x t*χ x v)=(∑x,z x)-∑x∈M b,z x at E
  have er : |(∑x∈M b,z x:ℤ)|≤192 := by
    apply (abs_sum_le_sum_abs ..).trans
    have h (x:ZMod p) : |z x|≤16 := by
      rw [show z x=χ x t*(χ x v*∏k,(1+B k*χ x (y k))) by simp only [z,mul_assoc],abs_mul]
      have small : |χ x t|≤1 := by rcases quadraticChar_isQuadratic (ZMod p) (x-t) with m|m|m <;> simp [χ,m]
      exact (mul_le_mul small (abs_character_soft_le y B (w_pm hb i) v x) (abs_nonneg _) zero_le_one).trans (by norm_num)
    have cap' : ((M b).card:ℤ)≤12 := by exact_mod_cast cap b
    have q := sum_le_sum (s:=M b) fun x _=>h x
    simp only [sum_const,nsmul_eq_mul] at q
    linarith only [q,cap']
  have no (k : Fin 4) : t≠y k := fun e=>out (e ▸ root_mem hb i k)
  have es := soft y (root_inj hb i) B (w_pm hb i) no diff h3
  change |((∑x,z x:ℤ):ℝ)-(p:ℝ)*score y B t v|≤16 at es
  have qr : 16*((∑x∈A b i,χ x t*χ x v:ℤ):ℝ)=((∑x,z x:ℤ):ℝ)-((∑x∈M b,z x:ℤ):ℝ) := by exact_mod_cast E
  have mr : |((∑x∈M b,z x:ℤ):ℝ)|≤192 := by exact_mod_cast er
  rw [qr,sub_right_comm]
  exact (abs_sub ..).trans (by linarith only [es,mr])

theorem gamma_approx_base (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)
    (i : I) (t v : ZMod p) (ht : t∉M b) (hv : v∉M b) (diff : t≠v) :
    let α := (p:ℝ)/(16*((A b i).card:ℝ))
    |gam (Base.sites hp W hb i) t v-α*score (root hb i) (w hb i) t v|≤11000/(p:ℝ) := by
  intro α
  let ν := Base.sites hp W hb i
  let F := score (root hb i) (w hb i) t v
  let A0 := ((∑x∈A b i,χ x t*χ x v:ℤ):ℝ)
  let card := ((A b i).card:ℝ)
  have pos : 0<card := Nat.cast_pos.mpr (Base.positive hp W hb i).card_pos
  have pp : 0<(p:ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have qc : (p:ℝ)≤κ*card := Base.size hp W hb i
  have es : |16*A0-(p:ℝ)*F|≤208 := hard h3 hb i ht diff
  have pair : ν.expect (fun a=>chiR p (t-a)*chiR p (v-a))=A0/card := by
    rw [PinCoordinate.expect_unifOn]
    congr 1
    dsimp only [A0]
    push_cast
    apply sum_congr rfl
    intro a _
    unfold χ chiR
    rw [ReservedFold.chi_rev h3 a t,ReservedFold.chi_rev h3 a v,Int.cast_neg,Int.cast_neg,neg_mul_neg]
  have base : |A0/card-α*F|≤210/(p:ℝ) := by
    rw [show A0/card-α*F=(16*A0-(p:ℝ)*F)/(16*card) by dsimp only [α,card];field_simp,abs_div,
        abs_of_pos (show 0<16*card by positivity)]
    apply (div_le_div_of_nonneg_right es (by positivity)).trans
    rw [div_le_div_iff₀ (by positivity) pp]
    norm_num only [κ,c] at qc
    linarith only [qc,pos]
  have active (a : ZMod p) (out : a∉M b) : a∉pinRoots (pins b) i := fun m=>out (pin_mem b i a (mem_filter.mp m).2)
  have z := mul_le_mul (Base.mean hp W hb i t (active t ht)) (Base.mean hp W hb i v (active v hv)) (abs_nonneg _) (by positivity)
  rw [←abs_mul] at z
  have zz : |mchi ν t*mchi ν v|≤2116/(p:ℝ) := z.trans_eq (by
    rw [show 46*(√(p:ℝ))⁻¹*(46*(√(p:ℝ))⁻¹)=2116*((√(p:ℝ))⁻¹)^2 by ring,inv_pow,Real.sq_sqrt pp.le,div_eq_mul_inv])
  rw [gam_center_field,pair]
  change |A0/card-_-α*F|≤_
  rw [sub_right_comm]
  apply (abs_sub ..).trans
  exact (add_le_add base zz).trans (by rw [←add_div];exact div_le_div_of_nonneg_right (by norm_num) pp.le)

theorem gamma_approx (hp : cutoff≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)
    (i : I) (t v : ZMod p) (ht : t∉M b) (hv : v∉M b) (diff : t≠v) :
    let α := (p:ℝ)/(16*((A b i).card:ℝ))
    |gam (sites hp W hb i) t v-α*score (root hb i) (w hb i) t v|≤11000/(p:ℝ) := by

  exact gamma_approx_base (small hp) h3 W hb i t v ht hv diff

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Trace
