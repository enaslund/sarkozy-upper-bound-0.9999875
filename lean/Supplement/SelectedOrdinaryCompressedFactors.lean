module

public import Supplement.SelectedOrdinaryCompressedCodes
public import Supplement.SelectedOrdinaryLayerBaseChange

/-! Four prescribed signs and the six possible incident free edges cost at
most 1.001 per integration, uniformly at the lowest selected prime. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
open Finset Sarkozy.ExtractionK Sarkozy.Extraction Sarkozy.Labellings
variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem count_four (hp : 10^14≤p) {z : ℕ} (hz : z≤12) : ePin p 12 z 4≤1/100000 := by
  let r := (√(p:ℝ))⁻¹
  have r0 : 0≤r := by positivity
  have hs : r≤1/10000000 := RowFoldE.inv_sqrt_le hp
  have z' : (z:ℝ)≤12 := by exact_mod_cast hz
  have k := mul_le_mul_of_nonneg_right (show (24+(z:ℝ))≤36 by linarith) (sq_nonneg r)
  unfold ePin
  norm_num only [Nat.cast_ofNat]
  change (16:ℝ)*((24+(z:ℝ))*r^2+2*r)≤_
  nlinarith only [k,pow_le_pow_left₀ r0 hs 2,hs]

omit [Fact p.Prime] in
theorem count_ten (hp : 10^14≤p) {z : ℕ} (hz : z≤12) : ePin p 12 z 10≤6/10000 := by
  let r := (√(p:ℝ))⁻¹
  have r0 : 0≤r := by positivity
  have hs : r≤1/10000000 := RowFoldE.inv_sqrt_le hp
  have z' : (z:ℝ)≤12 := by exact_mod_cast hz
  have k := mul_le_mul_of_nonneg_right (show (24+(z:ℝ))≤36 by linarith) (sq_nonneg r)
  unfold ePin
  norm_num only [Nat.cast_ofNat]
  change (1024:ℝ)*((24+(z:ℝ))*r^2+5*r)≤_
  nlinarith only [k,pow_le_pow_left₀ r0 hs 2,hs]

omit [Fact p.Prime] in
theorem small_factor (hp : 10^14≤p) {z a h : ℕ} (hz : z≤12) (hd : a+h≤10) : peF p 12 z 4 a h≤1001/1000 := by
  let r := (√(p:ℝ))⁻¹
  have pp : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
  have c4 := count_four hp hz
  have low : ePin p 12 z 4<1 := c4.trans_lt (by norm_num)
  have c10 := (ePin_mono (p:ℝ) 12 z hd).trans (count_ten hp hz)
  have h := peF_le pp low a h
  apply h.trans
  rw [div_le_iff₀ (by linarith only [low])]
  have pow := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hd
  have r0 : 0≤r := by positivity
  have r1 : r≤1/10000000 := RowFoldE.inv_sqrt_le hp
  have er := mul_le_mul_of_nonneg_left pow (show 0≤r^2*12 by positivity)
  dsimp only [r] at *
  norm_num only [Nat.cast_ofNat] at *
  nlinarith only [c10,c4,er,pow_le_pow_left₀ r0 r1 2]

theorem factor (d : Bool) (hp : 10^14≤p) {z : ℕ} (hz : z≤12) (pin : I→ZMod p→ℤ)
    (hd : ∀i,pinCount pin i≤4) (Fr : Finset Edge) (hs : ∀e∈Fr,matrix d e.1 e.2≠0)
    (V W : Finset I) : peFactor p 12 z 4 pin Fr V W (univ\V) (univ\W) ≤ (1001/1000:ℝ)^24 := by
  have pp : 0<(p:ℝ) := Nat.cast_pos.mpr (Fact.out:p.Prime).pos
  have e4 : ePin p 12 z 4<1 := (count_four hp hz).trans_lt (by norm_num)
  have dx : ∀j,(pinNX (matrix d) j).card≤6 := by cases d <;> decide +kernel
  have dy : ∀j,(pinNY (matrix d) j).card≤6 := by cases d <;> decide +kernel
  have fx (i : I) := small_factor hp hz ((Nat.add_le_add (hd i) ((pe_intH_card_le hs i).trans (dx i))): _≤10)
  have fy (i : I) := small_factor hp hz ((Nat.add_le_add (hd i) ((pe_colH_card_le hs i).trans (dy i))): _≤10)
  have nb (S : Finset I) (g : I→ℝ) (hn : ∀i,0≤g i) (hc : ∀i,g i≤1001/1000) :
      (∏i∈S,g i)≤(1001/1000:ℝ)^12 := by
    apply (prod_le_prod₀ (fun i _=>hn i) (fun i _=>hc i)).trans
    rw [prod_const]
    exact pow_le_pow_right₀ (by norm_num) (card_le_univ S)
  have cx : V ∪ (univ\V)=univ := union_sdiff_of_subset (subset_univ V)
  have cz : W ∪ (univ\W)=univ := union_sdiff_of_subset (subset_univ W)
  simp [peFactor,cx,cz]
  have ha := nb (univ\W) _ (fun i=>peF_nonneg pp e4 (pinCount pin i) (peColH Fr i).card) fy
  have hb := nb (univ\V) _ (fun i=>peF_nonneg pp e4 (pinCount pin i) (intH Fr i).card) fx
  calc
    _ ≤ (1001/1000:ℝ)^12*(1001/1000:ℝ)^12 := mul_le_mul ha hb (prod_nonneg fun i _=>peF_nonneg pp e4 _ _) (by positivity)
    _ = _ := by ring

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
