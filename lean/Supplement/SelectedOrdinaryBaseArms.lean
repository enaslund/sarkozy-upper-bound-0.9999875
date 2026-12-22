module

public import Supplement.SelectedOrdinaryBaseHighArms

/-! Synthesis of the ordinary twelve-site arm features all the way down to
the first selected prime band. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Base
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.JointRows.StarOps Sarkozy.Labellings
variable {p : ℕ} [Fact p.Prime]

theorem high_energy (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)
    (T : Finset I) (hT : 2<T.card) (h : ZMod p→ℝ) :
    let ν := sites hp W hb
    ip (blockLaw ν) (wOp ν T h) (wOp ν T h)≤c^2*(p:ℝ)⁻¹*ip (FiniteLaw.uniform (ZMod p)) h h := by
  classical
  intro ν
  let G (t v : ZMod p) := ∏k∈T,gam (ν k) t v
  let N (t v : ZMod p) := |G t v|
  have nn (t v) : 0≤N t v := abs_nonneg _
  have row (t : ZMod p) : ∑v,N t v≤c^2 := by
    apply (high_rows hp h3 W hb T hT t).trans
    norm_num only [κ,c]
    linarith only [rate hp]
  have sym (t v : ZMod p) : N t v=N v t := by
    dsimp only [G,N];simp only [gam_comm _ t v]
  have col (v : ZMod p) : ∑t,N t v≤c^2 := (sum_congr rfl (fun t _=>sym t v)).trans_le (row v)
  let z := fun t v=>h t*h v*G t v
  have point (t v : ZMod p) : |z t v|≤N t v * |h t| * |h v| := by
    simp only [z,N,abs_mul];exact le_of_eq (by ring)
  have q := Star.matrix_norms_schur (R:=univ) (C:=univ) z N (fun t=>|h t|) (fun t=>|h t|) nn point
    (sq_nonneg c) (sq_nonneg c) (fun t _=>row t) (fun v _=>col v)
  rw [Real.sqrt_mul_self (sq_nonneg c)] at q
  simp only [Influence.vnorm,sq_abs] at q
  rw [mul_assoc,Real.mul_self_sqrt (sum_nonneg (fun t _=>sq_nonneg (h t)))] at q
  have raw : (∑t,∑v,z t v)≤c^2*(∑t,h t^2) := (le_abs_self _).trans q
  have pp : (0:ℝ)<p := by exact_mod_cast (Fact.out:p.Prime).pos
  have out := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right raw pp.le) pp.le
  rw [wOp_gram]
  simp only [FiniteLaw.expect_uniform,ZMod.card,ip,←pow_two,←Finset.sum_div]
  change (∑t,∑v,z t v)/(p:ℝ)/p≤c^2*(p:ℝ)⁻¹*((∑t,h t^2)/p)
  exact out.trans_eq (by ring)

theorem arm_energy (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b : Flat p}
    (hb : Function.Injective b) (T : Finset I) (hT : T∈J) (g : ZMod p→ℝ) :
    let ν := sites hp W hb
    ip (blockLaw ν) (wOp ν T g) (wOp ν T g) ≤
      (wa T)^2*(p:ℝ)⁻¹*ip (FiniteLaw.uniform (ZMod p)) g g := by
  intro ν
  have h2 : 2≤T.card := mem_sets2.mp hT
  by_cases low : T.card≤2
  · have eq : wa T^2=κ := by simp only [wa,arm,low,↓reduceIte,Int.cast_ofNat,κ];ring
    rw [eq]
    exact wOp_norm_le_odd (by omega) ν T (card_pos.mp (by omega)) (fun i _=>density hp W hb i) g
  simpa only [wa,arm,low,↓reduceIte,Int.cast_one,mul_one] using high_energy hp h3 W hb T (by omega) g

theorem feature_disjoint (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)
    (f : Flat p→ℝ) (i j : I) (ne : ¬overlap i j) (t : ZMod p) :
    let ν := sites hp W hb
    featU ν (ws^2) f i t*featU ν (ws^2) f j t=0 := by
  intro ν
  by_cases h : (ν i).weight t=0
  · rw [feature_zero ν _ _ _ _ h,zero_mul]
  · rw [feature_zero ν _ _ _ _ (disjoint_sites hp h3 W hb i j ne t h),mul_zero]

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Base
