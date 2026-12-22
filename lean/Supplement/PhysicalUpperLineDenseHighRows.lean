module

public import Supplement.PhysicalUpperLineDenseSelectedCorrection

/-! The same selected insertion orders make the complete physical rows,
columns and both raw and old normalizers exponentially close to one in the
last finite upper-prime range. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.High
open Finset Sarkozy.Labellings Sarkozy.PartV
open Insertion.External (halfMass)
open Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion (budget)
set_option exponentiation.threshold 2048
variable {p : ℕ} [Fact p.Prime] {s : Bool}

def close (n : ℕ) (t : ℝ) : Prop := 1-1/2^n≤t ∧ t≤1+1/2^n

omit [Fact p.Prime] in
private theorem prices (hp : 2^216≤p) {c : ℕ × ℕ} (h : c.1≤2^12 ∧ c.2≤2^16) :
    1-1/2^94 ≤ 1-budget p c ∧ Real.exp (budget p c) ≤ 1+1/2^94 := by
  have hq : (2:ℝ)^216≤p := by exact_mod_cast hp
  have hp0 : 0<(p:ℝ) := (by norm_num : (0:ℝ)<2^216).trans_le hq
  have root := Real.sqrt_le_sqrt hq
  rw [show 216=108*2 by rfl,pow_mul,Real.sqrt_sq (by positivity)] at root
  have sr := Real.sq_sqrt hp0.le
  have slope : (2:ℝ)^108*Real.sqrt p≤p := by nlinarith only [mul_le_mul_of_nonneg_right root (Real.sqrt_nonneg (p:ℝ)),sr]
  have ha : (c.1:ℝ)≤2^12 := by exact_mod_cast h.1
  have hb : (c.2:ℝ)≤2^16 := by exact_mod_cast h.2
  have bd : budget p c ≤ 1/2^95 := by
    rw [budget,div_le_iff₀ hp0]
    linarith only [mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg (p:ℝ)),hb,slope,hq]
  have paid : 1-budget p c≤Real.exp (-budget p c) := by linarith only [Real.add_one_le_exp (-budget p c)]
  have gate := mul_le_mul_of_nonneg_left ((sub_le_sub_left bd 1).trans paid) (Real.exp_pos (budget p c)).le
  rw [←Real.exp_add,add_neg_cancel,Real.exp_zero] at gate
  exact ⟨by linarith only [bd],by linarith only [gate]⟩

private theorem half (hp : 2^216≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (s : Bool) : close 94 (halfMass p s) := by
  have b := Insertion.External.half_price h3 w s _ _ (Insertion.External.half_order s)
  have m := prices (c:=Insertion.External.halfCost) hp (by decide)
  exact ⟨m.1.trans b.1,b.2.trans m.2⟩

private theorem ratio {n m : ℕ} {x y : ℝ} (hx : close n x) (hy : close n y)
    (pos : (0:ℝ)<1-1/2^n) (lo : (0:ℝ)≤1-1/2^m)
    (L : (1-1/2^m:ℝ)*(1+1/2^n)≤1-1/2^n) (U : (1+1/2^n:ℝ)≤(1+1/2^m)*(1-1/2^n)) : close m (x/y) := by
  have pz := pos.trans_le hy.1
  exact ⟨(le_div_iff₀ pz).mpr ((mul_le_mul_of_nonneg_left hy.2 lo).trans (L.trans hx.1)),
    (div_le_iff₀ pz).mpr (hx.2.trans (U.trans (mul_le_mul_of_nonneg_left hy.1 (by positivity))))⟩

private theorem invrow {M r : ℝ} (hm : close 94 M) (h : close 94 (M*r)) : close 92 r := by
  have pos : 0<M := lt_of_lt_of_le (by norm_num) hm.1
  have scale : M*r/M=r := by field_simp
  rw [←scale]
  exact ratio h hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem injective_of_feasible {x : I → ZMod p} (hx : x∈injLabellings (ZMod p) (halfGraph s)) : Function.Injective x :=
  fun {i j} eq => ((mem_injLabellings_iff_feasible _ _).mp hx).1 i (mem_univ _) j (mem_univ _) eq

theorem old_row (hp : 2^216≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) (G s)).Nonempty) (x : I → ZMod p) (hx : x∈injLabellings (ZMod p) (halfGraph s)) :
    close 92 (Insertion.row (halfLaw hn) (original s) x false) := by
  have b := Insertion.External.scaled_price h3 w hn (original s) (Insertion.old_edges s).1 x (injective_of_feasible hx)
    _ _ (Insertion.External.old_order s)
  dsimp only at b
  rw [funext (Insertion.External.single_kernel (original s) x)] at b
  have fee := prices (c:=Insertion.External.oldCost) hp (by decide)
  exact invrow (half hp h3 w s) ⟨fee.1.trans b.1,b.2.trans fee.2⟩

theorem component_row (hp : 2^216≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (v : Fin 3) (a : Fin 4)
    (hn : (injLabellings (ZMod p) (G (isRL v))).Nonempty) (x : I → ZMod p)
    (hx : x∈injLabellings (ZMod p) (halfGraph (isRL v))) (flip : Bool) :
    close 92 (Insertion.row (halfLaw hn) (component v a) x flip) := by
  let D := component v a
  have b := Insertion.External.scaled_price h3 w hn (Insertion.oriented flip D)
    (Insertion.External.flip_unit D (Insertion.External.component_unit v a) flip) x (injective_of_feasible hx) _ _ (Insertion.External.single_order v a flip)
  have eq : Insertion.External.kernel (Insertion.oriented flip D) x = fun y => if flip then Insertion.channelH D y x else Insertion.channelH D x y := by
    funext y
    cases flip
    · exact Insertion.External.single_kernel D x y
    · exact Insertion.External.flip_kernel h3 D x y
  dsimp only at b
  rw [eq] at b
  have fee := prices (c:=Insertion.External.singleCost) hp (by decide)
  exact invrow (half hp h3 w (isRL v)) ⟨fee.1.trans b.1,b.2.trans fee.2⟩

theorem old_normalizer (hp : 2^216≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (hn : (injLabellings (ZMod p) (G s)).Nonempty) :
    close 92 (Insertion.normalizer (halfLaw hn) (original s)) :=
  Insertion.normalizer_of_rows hn _ _ (old_row hp h3 w hn)

theorem component_normalizer (hp : 2^216≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (v a)
    (hn : (injLabellings (ZMod p) (G (isRL v))).Nonempty) :
    close 92 (Insertion.normalizer (halfLaw hn) (component v a)) :=
  Insertion.normalizer_of_rows hn _ _ (fun x hx => component_row hp h3 w v a hn x hx false)

theorem normalized_close {r z : ℝ} (h : close 92 r) (k : close 92 z) : close 90 (r/z) :=
  ratio h k (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.High
