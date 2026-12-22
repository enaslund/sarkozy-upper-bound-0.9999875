module

public import Supplement.SelectedUpperRowPathColumns
public import Sarkozy.JointRows.RawIndicator
public import Supplement.SelectedUpperRowCycleDegrees

/-! Scale each accepted coordinate count by its number of new signs. Both
orientations have at most five new edges, and each scaled factor differs
from one by at most seven inverse square roots. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold.Path
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.Labellings Sarkozy.JointRows Sarkozy.ExtractionK Sarkozy.Peyre
variable {p : ℕ} [Fact p.Prime]

def orient (s rev : Bool) := if rev then pinSwap (sign s) else sign s

theorem orient_signs : ∀ (s rev : Bool) (i j : Fin 3),orient s rev i j=0 ∨ orient s rev i j=1 ∨ orient s rev i j= -1 := by decide +kernel
theorem degree : ∀ (s rev : Bool) (j : Fin 3),(pinNY (orient s rev) j).card≤2 := by decide +kernel
theorem edge_count : ∀ (s rev : Bool), (Coll.pairSet (orient s rev)).card=∑j,(pinNY (orient s rev) j).card := by decide +kernel
theorem edge_limit : ∀ (s rev : Bool), 2^(Coll.pairSet (orient s rev)).card≤(32:ℕ) := by decide +kernel

theorem raw_swap (D : Fin 3→Fin 3→ℤ) (x y : Y p) : Coll.rawKer D y x = Coll.rawKer (pinSwap D) x y := by
  have h := Coll.rawKer_add_pinKer D y x
  have h' := Coll.rawKer_add_pinKer (pinSwap D) x y
  have b : (∏ j,pinOmega D y j (x j))=∏ j,pinOmega (pinSwap D) x j (y j) := by
    simp only [pinOmega,pinNY_swap]
    unfold pinNY pinNX
    rw [pin_prod_pairs D]
    refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
    simp only [pinSwap,Int.cast_neg]; congr 3; ring
  rw [b,pinKer_swap] at h
  linarith

private theorem ratio_gate {r a d : ℝ} (hr : 0≤r) (h : r≤1/10000000)
    (ha : 1-3*r≤a ∧ a≤1+3*r) (hd : 1-3*r≤d ∧ d≤1+3*r) :
    1-7*r≤a/d ∧ a/d≤1+7*r := by
  have dp : 0<d := by linarith
  constructor
  · rw [le_div_iff₀ dp]
    have t := mul_le_mul_of_nonneg_left hd.2 (by linarith : 0≤1-7*r)
    nlinarith only [ha.1,t,sq_nonneg r,hr]
  · rw [div_le_iff₀ dp]
    have t := mul_le_mul_of_nonneg_left hd.1 (by linarith : 0≤1+7*r)
    nlinarith only [ha.2,t,mul_le_mul_of_nonneg_right h hr,hr]

theorem scaled_site (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b x : Y p) (hb : Function.Injective b)
    (hx : x∈support b) (s rev : Bool) (j : Fin 3) :
    let d := orient s rev
    let v := (2:ℝ)^(pinNY d j).card*(targets b x d j).card/(allowed b j).card
    let r := (√(p:ℝ))⁻¹
    1-7*r≤v ∧ v≤1+7*r := by
  intro D v r
  let a := (2:ℝ)^((sites j).card+(pinNY D j).card)*(targets b x D j).card
  let c := (2:ℝ)^(sites j).card*(allowed b j).card
  have ha := target_counts hp W b x hb hx D (orient_signs s rev) (degree s rev) j
  have hc := old_counts hp h3 W b hb j
  have pp : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have root := Real.sq_sqrt pp.le
  have rt : r*(p:ℝ)=√(p:ℝ) := by
    dsimp only [r]; field_simp; nlinarith only [root]
  have norm (u : ℝ) (H : (p:ℝ)-3*√p≤u ∧ u≤(p:ℝ)+3*√p) : 1-3*r≤u/p ∧ u/p≤1+3*r := by
    rw [le_div_iff₀ pp,div_le_iff₀ pp]
    constructor <;> nlinarith only [rt,H.1,H.2]
  have A := ratio_gate (show 0≤r by dsimp only [r]; positivity) (RowFoldE.inv_sqrt_le hp)
    (norm a ha) (norm c hc)
  have same : (a/p)/(c/p)=v := by
    dsimp only [a,c,v]
    rw [div_div_div_cancel_right₀ pp.ne',pow_add]
    field_simp
  rwa [same] at A

theorem prob_site (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b x : Y p) (s rev : Bool) (j : Fin 3) :
    let D := orient s rev
    (coord hp h3 W b j).expect (fun t=>FoldProduct.mark (t∈targets b x D j))=(targets b x D j).card/(allowed b j).card := by
  intro D
  unfold FiniteLaw.expect
  let T := targets b x D j
  have eq (u : ZMod p) : (coord hp h3 W b j).weight u*FoldProduct.mark (u∈T)=if u∈T then ((allowed b j).card:ℝ)⁻¹ else 0 := by
    by_cases h : u∈T
    · have a := ((target_mem h3 b x D (orient_signs s rev) j u).mp h).1
      simp [coord,Coll.unifOn,FoldProduct.mark,h,a]
    · simp [FoldProduct.mark,h]
  change (∑ u,(coord hp h3 W b j).weight u*FoldProduct.mark (u∈T))=_
  simp only [eq,←sum_filter,sum_const,nsmul_eq_mul,filter_mem_eq_inter,univ_inter,div_eq_mul_inv]
  rfl

end Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold.Path
