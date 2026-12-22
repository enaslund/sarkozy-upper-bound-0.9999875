module

public import Supplement.SelectedUpperRowOrdinaryLayerWeights
public import Supplement.SelectedUpperRowOrdinaryLayerCharacters
public import Supplement.SelectedUpperRowTwinFoldFeatures

/-! Two-leaf arms use the coordinate density. Arms with three or more leaves
gain an additional power of the off-diagonal quadratic-character covariance.
Singleton features inherit disjointness of the corresponding pin cells. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer
open Finset Sarkozy.FiveType.Blocks Sarkozy.Labellings Sarkozy.JointRows Sarkozy.JointRows.StarOps Sarkozy.FiveType
variable {p : ℕ} [Fact p.Prime]

theorem arm_energy (hp : cutoff≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b : Flat p}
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
  let r := (√(p:ℝ))⁻¹
  have hr : 0≤r := by positivity
  have rs : r≤1/10^30 := rate hp
  have hg : 0≤1000*r := by positivity
  have dec := wOp_decay ν T univ hg (fun i _ t _ v _ n=>cov_decay hp h3 W hb i t v n)
    g (fun t n=>False.elim (n (mem_univ t)))
  have tri : (1000*r)^T.card ≤ (1000*r)^3 := pow_le_pow_of_le_one hg (by linarith only [rs]) (by omega)
  apply dec.trans
  apply mul_le_mul_of_nonneg_right _ (FiniteLaw.expect_nonneg _ fun t=>mul_self_nonneg (g t))
  rw [show (p:ℝ)⁻¹=r^2 by dsimp only [r];rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg p)]]
  simp only [wa,arm,low,↓reduceIte,Int.cast_one,mul_one,c]
  nlinarith only [tri,mul_le_mul_of_nonneg_right rs (sq_nonneg r),sq_nonneg r]

theorem feature_zero (ν : I→FiniteLaw (ZMod p)) (v : ℝ) (f : Flat p→ℝ) (i : I) (t : ZMod p)
    (h : (ν i).weight t=0) : featU ν v f i t=0 := by
  unfold featU uStar FiniteLaw.expect
  rw [sum_eq_zero,mul_zero]
  intro x _
  by_cases q : x i=t
  · have z : (blockLaw ν).weight x=0 := by
      change (∏k,(ν k).weight (x k))=0
      exact prod_eq_zero (mem_univ i) (q ▸ h)
    rw [z,zero_mul]
  · simp [q]

theorem feature_disjoint (hp : cutoff≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)
    (f : Flat p→ℝ) (i j : I) (ne : ¬overlap i j) (t : ZMod p) :
    let ν := sites hp W hb
    featU ν (ws^2) f i t*featU ν (ws^2) f j t=0 := by
  intro ν
  by_cases h : (ν i).weight t=0
  · rw [feature_zero ν _ _ _ _ h,zero_mul]
  · rw [feature_zero ν _ _ _ _ (disjoint_sites hp h3 W hb i j ne t h),mul_zero]

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer
