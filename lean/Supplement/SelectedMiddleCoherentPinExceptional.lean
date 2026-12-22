module

public import Supplement.SelectedMiddleCoherentPinClasses

/-! The weighted multiple-collision error on the old chart. Ordinary
configurations cost at most 600 per unit mass; exceptional ones are
charged only on the actual three-or-more-identification event. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Pin
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.Labellings
open Sarkozy.PartV Sarkozy.PartV.CoherentDictionary Sarkozy.Extraction Sarkozy.PositiveRoots.CoherentFrame
variable {p : ℕ} [Fact p.Prime]

open Classical in
noncomputable def exceptional (x y : Fin 6→ZMod p) :=
  if Exceptional false (chamberLabelsEquiv true x) (chamberLabelsEquiv false y) then collisionKernel D20Z x y else 0

theorem exceptional_row (hp : 2^45≤p) (h3 : p%4=3)
    (hn : (injLabellings (ZMod p) G6).Nonempty) (x : Fin 6→ZMod p) (hx : Function.Injective x) :
    (graphLaw G6 hn).expect (exceptional x) ≤ 144*65536*chamberCubeDensity p/(p:ℝ)^3 := by
  classical
  let a := chamberLabelsEquiv true x
  let hne := chamber_half_nonempty (p:=p) h3 (by omega : 7<p) false
  let ν := graphLaw (inducedHalfGraph false false) hne
  let ψ (b : CoherentDictionary.Half false false→ZMod p) := if Exceptional false a b then rawCrossKernel false (joinHalves false a b) else 0
  have hi : Function.Injective a := fun _ _ e => (chamberEquiv true).symm.injective (hx e)
  have A := chamber_exceptional_mass_graph h3 (by omega : 7<p) a hi hne
  have E : CubePins.mass (fun b => ν.weight b*rawCrossKernel false (joinHalves false a b)) (Exceptional false a)=ν.expect ψ := by
    unfold CubePins.mass FiniteLaw.expect ψ
    rw [sum_filter]
    exact sum_congr rfl fun b _ => by split_ifs <;> simp
  rw [E,show ν.expect ψ=_ from graphLaw_iso G6 (inducedHalfGraph false false) (chamberEquiv false) (chamberEquiv_edges false) hn hne ψ] at A
  apply LE.le.trans _ A
  apply le_of_eq; apply (graphLaw G6 hn).expect_congr; intro y
  unfold ψ exceptional
  change (if Exceptional false a (chamberLabelsEquiv false y) then collisionKernel D20Z x y else 0)=
    (if Exceptional false a (chamberLabelsEquiv false y) then rawCrossKernel false (joinHalves false a (chamberLabelsEquiv false y)) else 0)
  rw [chamber_raw_kernel]

private theorem regular (hp : 2^45≤p) :
    ((1/100:ℚ):ℝ)+(1+|((67/40:ℚ):ℝ)| *(14+1/Real.sqrt p))^2 ≤ 600 := by
  norm_num only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,abs_of_pos (show (0:ℝ)<67/40 by norm_num)]
  rw [one_div (Real.sqrt _)]
  change eta+(1+t*(14+rad p))^2 ≤ _
  have rs := rad_small hp
  have z := pow_le_pow_left₀ (show 0≤1+t*(14+rad p) by positivity [rad_pos (p:=p)]) (show 1+t*(14+rad p)≤1+t*(14+1/5000000) by linarith only [rs]) 2
  norm_num [t,eta] at z ⊢
  linarith only [z]

private theorem exceptional_weight (hp : 2^45≤p) (x y : Fin 6→ZMod p) : weight x y ≤ 40*(p:ℝ) := by
  have h := (dictionary39_unrestricted_weight (67/40) (1/100) (chamberConfiguration x y)).2
  apply h.trans
  norm_num only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,abs_of_pos (show (0:ℝ)<67/40 by norm_num)]
  have hs : (1:ℝ) ≤ Real.sqrt p := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr (by exact_mod_cast (show 1^2≤p by omega))
  have h2 := Real.sq_sqrt (Nat.cast_nonneg p)
  have z := pow_le_pow_left₀ (show 0≤1+t*(13/5*Real.sqrt p) by positivity)
    (show 1+t*(13/5*Real.sqrt p)≤6*Real.sqrt p by linarith only [hs]) 2
  change eta+(1+t*(13/5*Real.sqrt p))^2 ≤ _
  norm_num [eta]; nlinarith only [z,h2,hs]

theorem multiple_majorant (hp : 2^45≤p) (w : WeilBound (ZMod p)) (x y : Fin 6→ZMod p) (hy : Function.Injective y) :
    collisionKernel2 D20Z x y*weight x y ≤
      600*collisionKernel2 D20Z x y+(40*(p:ℝ))*exceptional x y := by
  classical
  have k0 := collisionKernel2_nonneg D20Z x y
  have c0 := collisionKernel_nonneg D20Z x y
  have p0 : 0≤40*(p:ℝ) := by positivity
  by_cases e : Exceptional false (chamberLabelsEquiv true x) (chamberLabelsEquiv false y)
  · simp only [exceptional,e,ite_true]
    have le : collisionKernel2 D20Z x y≤collisionKernel D20Z x y := by unfold collisionKernel2; split_ifs <;> first | exact le_rfl | exact c0
    have b := (mul_le_mul_of_nonneg_left (exceptional_weight hp x y) k0).trans (mul_le_mul_of_nonneg_right le p0)
    linarith only [b,k0]
  · simp only [exceptional,e,ite_false,mul_zero,add_zero]
    have hi : Function.Injective (chamberLabelsEquiv false y) := fun _ _ e => (chamberEquiv false).symm.injective (hy e)
    have h := score_off_exceptional w false (chamberLabelsEquiv true x) _ hi e
    have H := (coherentWeight_bound_of_score (67/40) (1/100) _ _ h).trans (regular hp)
    exact (mul_le_mul_of_nonneg_left H k0).trans_eq (mul_comm _ _)

theorem exceptional_price (hp : 2^45≤p) :
    (40*(p:ℝ))*(144*65536*chamberCubeDensity p/(p:ℝ)^3) ≤ (p:ℝ)⁻¹ := by
  have hp0 : (0:ℝ)<p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have pbig : (10000000000:ℝ)≤p := by exact_mod_cast (show 10000000000≤p by omega)
  have c := chamberCubeDensity_le (show 4096≤p by omega)
  rw [←mul_div_assoc,div_le_iff₀ (pow_pos hp0 _)]
  have e : (p:ℝ)⁻¹*(p:ℝ)^3=(p:ℝ)^2 := by field_simp
  rw [e]
  nlinarith only [mul_le_mul_of_nonneg_left c hp0.le,mul_le_mul_of_nonneg_left pbig hp0.le]

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Pin
